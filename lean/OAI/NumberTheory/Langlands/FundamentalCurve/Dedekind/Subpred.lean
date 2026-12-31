module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sections
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Predicates on a site

The standard concrete model of predicates (subobjects, subsheaves) on a sheaf: for
each test a subset of its sections, stable under restriction, membership local. Use
the same definition also for arbitrary presheaves. For P2 rec:internal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind

open Sites CategoryTheory

variable {k : Type} [CommRing k] {D : Display k}

/-- Local predicates (subobjects if `V` is a sheaf). -/
structure Subpred (V : D.Psh) where
  holds : ∀ ⦃X⦄, SAt V X → Prop
  res : ∀ ⦃X Y⦄ (f : Y ⟶ X) ⦃v : SAt V X⦄, holds v → holds (rsec V f v)
  of_locally : ∀ ⦃X⦄ ⦃v : SAt V X⦄, Locally X (fun _ f => holds (rsec V f v)) → holds v

namespace Subpred

variable {V W : D.Psh} {X : D.Test}

theorem ext {P Q : Subpred V} (h : ∀ X (v : SAt V X), P.holds v ↔ Q.holds v) : P = Q := by
  cases P; cases Q
  congr
  exact funext fun X => funext fun v => propext (h X v)

instance : PartialOrder (Subpred V) where
  le P Q := ∀ ⦃X⦄ ⦃v : SAt V X⦄, P.holds v → Q.holds v
  le_refl _ _ _ := id
  le_trans _ _ _ h h' _ _ a := h' (h a)
  le_antisymm _ _ h h' := ext fun _ _ => ⟨fun a => h a, fun b => h' b⟩

instance : SupSet (Subpred V) where
  sSup S :=
    { holds := fun X v => Locally X fun _ f => ∃ P ∈ S, P.holds (rsec V f v)
      res := fun _ _ f _ h =>
        (h.pull f).mono (fun _ g => by rw [rsec_comp]; exact id)
      of_locally := fun _ _ h =>
        h.bind fun _ _ h' => h'.mono (fun _ _ => by rw [rsec_comp]; exact id) }

instance : CompleteLattice (Subpred V) where
  top := ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  le_top _ _ _ _ := trivial
  inf P Q :=
    { holds := fun _ v => P.holds v ∧ Q.holds v
      res := fun _ _ f _ h => ⟨P.res f h.1, Q.res f h.2⟩
      of_locally := fun _ _ h =>
        ⟨P.of_locally (h.mono fun _ _ => And.left), Q.of_locally (h.mono fun _ _ => And.right)⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ a := ⟨h a, h' a⟩
  __ := completeLatticeOfSup (Subpred V) fun _ =>
    ⟨fun P h _ _ a => Locally.all fun _ f => ⟨P, h, P.res f a⟩,
      fun P h _ _ a => P.of_locally (Locally.mono a fun _ _ ⟨_, hQ, b⟩ => h hQ b)⟩

@[simp]
theorem top_holds (v : SAt V X) : (⊤ : Subpred V).holds v := trivial

@[simp]
theorem inf_holds (P Q : Subpred V) (v : SAt V X) :
    (P ⊓ Q).holds v ↔ P.holds v ∧ Q.holds v := .rfl

theorem sSup_holds (S : Set (Subpred V)) (v : SAt V X) :
    (sSup S).holds v ↔ Locally X (fun _ f => ∃ P ∈ S, P.holds (rsec V f v)) := .rfl

instance : Order.Frame (Subpred V) :=
  .ofMinimalAxioms {
    inf_sSup_le_iSup_inf := by
      rintro P S X v ⟨a, b⟩
      apply Subpred.of_locally
      refine ((sSup_holds _ _).mp b).mono ?_
      rintro Y f ⟨Q, h, c⟩
      have hi : P ⊓ Q ≤ ⨆ b ∈ S, P ⊓ b := le_iSup₂_of_le Q h le_rfl
      exact hi ⟨P.res f a, c⟩
  }

theorem sup_holds (P Q : Subpred V) (v : SAt V X) :
    (P ⊔ Q).holds v ↔ Locally X (fun _ f => P.holds (rsec V f v) ∨ Q.holds (rsec V f v)) := by
  rw [← sSup_pair, sSup_holds]
  simp

end Subpred

end OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind
