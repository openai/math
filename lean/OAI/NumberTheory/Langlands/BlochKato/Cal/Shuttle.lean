module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack
public import OAI.Probability.Langlands.CovarianceProducts
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Weaving marker registers

Covariance charts on stacks of any fixed width. Coordinate operations
on arrays of words (word ring arbitrary here), basic symmetries of a chart.
The letter `W` refers to the alphabet of a *single* scalar coordinate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Lab EN Probability.Langlands.Cov

variable (W : Type) [CommRing W] [Finite W]

abbrev Strip (m : Type) [Finite m] : Lab finiteKit :=
  .ofFinite (m → W)

/-- Glue two strips. -/
def Strip.sew (m n : Type) [Finite m] [Finite n] :
    Gate ((Strip W m).prod (Strip W n)) (Strip W (m ⊕ n)) :=
  ⟨(Equiv.sumArrowEquivProdArrow ..).symm, trivial⟩

theorem Strip.sew_apply {m n : Type} [Finite m] [Finite n]
    (a : m → W) (b : n → W) :
    sew W m n (a, b) = Sum.elim a b := rfl

/-- Permute. -/
def Strip.reindex {m n : Type} [Finite m] [Finite n] (e : m ≃ n) :
    Gate (Strip W m) (Strip W n) :=
  ⟨Equiv.arrowCongr e (.refl _), trivial⟩

theorem Strip.reindex_apply {m n : Type} [Finite m] [Finite n] (e : m ≃ n)
    (a : m → W) : reindex W e a = a ∘ e.symm := rfl

/-- Global sign. -/
def Strip.neg (m : Type) [Finite m] : Gate (Strip W m) (Strip W m) :=
  ⟨Equiv.neg (m → W), trivial⟩

theorem Strip.neg_apply {m : Type} [Finite m] (a : m → W) :
    neg W m a = -a := rfl

variable {W}

namespace Strip

open scoped _root_.Matrix

variable {m n : Type} [Fintype m] [Finite n]

/-- Lower shear, on separate strips. -/
def tug (A : Matrix n m W) :
    Gate ((Strip W m).prod (Strip W n)) ((Strip W m).prod (Strip W n)) where
  toEquiv := {
    toFun := fun (x, y) ↦ (x, (y : n → W) + A *ᵥ x)
    invFun := fun (x, y) ↦ (x, (y : n → W) - A *ᵥ x)
    left_inv := fun (_, _) ↦ Prod.ext rfl (add_sub_cancel_right _ _)
    right_inv := fun (_, _) ↦ Prod.ext rfl (sub_add_cancel _ _)
  }
  isMap' := trivial

theorem tug_apply (A : Matrix n m W) (x : m → W) (y : n → W) :
    tug A (x, y) = (x, y + A *ᵥ x) := rfl

/-- Lower shear, on one combined strip. -/
def shear (A : Matrix n m W) :
    Gate (Strip W (m ⊕ n)) (Strip W (m ⊕ n)) :=
  (sew W m n).symm.trans ((tug A).trans (sew W m n))

theorem shear_apply (A : Matrix n m W) (x : (m ⊕ n) → W) :
    shear A x =
      Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr + A *ᵥ (x ∘ Sum.inl)) := rfl

end Strip

/-- Charts on marker stacks. Split, reindexing and sign symmetry are exact;
no limit needed in these three assertions. -/
structure Shuttle {κ : Type} (E : κ → Type) (W : Type) [CommRing W] [Finite W]
    (X : Geo finiteKit) where
  weave {m : Type} [Fintype m] : Stack E m → Point m → State X (Strip W m)
  split {m n : Type} [Fintype m] [Fintype n]
      (S : Stack E m) (T : Stack E n) (Q : Point m) (P : Point n) :
    weave (S.sum T) (Q.prod P) =
      push (Strip.sew W m n) (weave S Q ⊗ₑ weave T P)
  reindex {m n : Type} [Fintype m] [Fintype n]
      (S : Stack E m) (Q : Point m) (e : m ≃ n) :
    weave (S.reindex e) (Q.reindex e) =
      push (Strip.reindex W e) (weave S Q)
  neg {m : Type} [Fintype m] (S : Stack E m) (Q : Point m) :
    push (Strip.neg W m) (weave S Q) = weave S Q

variable {κ : Type} {E : κ → Type} {X : Geo finiteKit}

instance : CoeFun (Shuttle E W X)
    (fun _ => ∀ {m : Type} [Fintype m], Stack E m → Point m → State X (Strip W m)) :=
  ⟨fun C => @Shuttle.weave _ _ _ _ _ _ C⟩

attribute [coe] Shuttle.weave

end OAI.NumberTheory.Langlands.BlochKato.Cal
