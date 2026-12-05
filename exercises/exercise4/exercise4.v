Axiom TODO : forall {A}, A. (* <- remove this line once your are done *)
From Stdlib Require Import Utf8.

(* ================================================================ *)
(*                          Getting Stuck                           *)
(* ================================================================ *)

(* Stuck Terms: COPY definitions of exercise sheet 3 here *)

Inductive FCPTerm : Type :=
  (* COPY HERE *).

Inductive Eval_1 : FCPTerm -> FCPTerm -> Prop :=
  (* COPY HERE *).

Notation "ta '→1' tb" := (Eval_1 ta tb) (at level 60).

Inductive Eval_n : FCPTerm -> FCPTerm -> Prop :=
  (* COPY HERE *).

Notation "t1 '→n' t2" := (Eval_n t1 t2) (at level 60).

Definition isNF (t : FCPTerm) : Prop :=
  (* COPY HERE *)TODO.

Definition isVal (t : FCPTerm) : Prop :=
  (* COPY HERE *)TODO.

(* Stuck Terms: define a predicate 'stuck' *)

Definition stuck (t : FCPTerm) : Prop :=
  TODO.

(* Stuck Terms: prove that FCPLang has stuck terms *)
Lemma stuck_exists :
  ∃ t : FCPTerm, stuck t.
Proof.
  (* TODO *)
Admitted.

(* ================================================================ *)
(*                          Moving Forward                          *)
(* ================================================================ *)

(* FCPLang Types *)

Inductive FCPType :=
  (* TODO *).

(* Defining the Typing Relation *)
Inductive HasType : FCPTerm -> FCPType -> Prop :=
  (* TODO *).

Notation "t ':'' τ" := (HasType t τ) (at level 100, τ at level 200).



(* Examples *)
Example test_1 : (boolT true) :' tbool. Admitted.
Example test_2 : (natT 0) :' tnat. Admitted.
Example test_3 : (andT (boolT true) (boolT false)) :' tbool. Admitted.
Example test_4 : ∀ τ t1 t2,
  (t1 :' τ) ->
  (t2 :' τ) ->
  (iteT (boolT true) t1 t2) :' τ. Admitted.
Example test_5 : ¬ (∃ τ, (andT (boolT true) (natT 1)) :' τ). Admitted.


(* ================================================================ *)
(*                     Progress & Preservation                      *)
(* ================================================================ *)

(* Canonical Forms Lemmas *)

Lemma canonical_bool :
  ∀ t, (t :' tbool) -> isVal t -> ∃ b : bool, t = (boolT b).
Proof.
  (* TODO *)
Admitted.

Lemma canonical_nat :
  ∀ t, (t :' tnat) -> isVal t -> ∃ n : nat, t = (natT n).
Proof.
  (* TODO *)
Admitted.

(* Progress *)

(* If you are stuck in this proof:
 *  Sometimes it is easier to prove a logically
 *  equivalent form with less negations first. Try
 *  proving the following two statements:
 *
 *  I)  ∀ τ t, (t :' τ) -> (∃ t', t →1 t') ∨ (isVal t)
 *
 *  II)  ∀ t, (∃ t', t →1 t') ∨ (isVal t) -> ¬ (stuck t)
 *
 *  Then conclude `progress` from these lemmata
 *)
Theorem progress :
  ∀ τ t, (t :' τ) -> ¬ (stuck t).
Proof.
  (* TODO *)
Admitted.



(* Preservation *)

Theorem preservation :
  ∀ τ t1 t2, (t1 :' τ) -> (t1 →1 t2) -> (t2 :' τ).
Proof.
  (* TODO *)
Admitted.

(* More Preservation *)

Theorem preservation_n :
  ∀ τ t1 t2, (t1 :' τ) -> (t1 →n t2) -> (t2 :' τ).
Proof.
  (* TODO *)
Admitted.