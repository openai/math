module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Weights

Weights used with Bose systems: one power series for each label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Weights used with a Bose system with labels `L`, over coefficient ring `R`,
in row variables `X`. -/
abbrev BoseWeight (R L X : Type) [CommRing R] := L → MvPowerSeries X R

namespace BoseWeight

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

/-- Rename row variables. -/
def rename [Finite X] (f : X → Y) : BoseWeight R L X →ₐ[R] BoseWeight R L Y :=
  AlgHom.pi fun l => (MvPowerSeries.rename f).comp (Pi.evalAlgHom R _ l)

theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl

/-- Change the coefficient ring. -/
def map (f : R →+* S) : BoseWeight R L X →+* BoseWeight S L X :=
  RingHom.pi fun l => (MvPowerSeries.map f).comp (Pi.evalRingHom _ l)

theorem map_apply (f : R →+* S) (z : BoseWeight R L X) (l : L) :
    map f z l = MvPowerSeries.map f (z l) := rfl

/-- Pull back on labels. -/
def comap (f : L' → L) : BoseWeight R L X →ₐ[R] BoseWeight R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)

theorem comap_apply (f : L' → L) (z : BoseWeight R L X) (l : L') :
    comap f z l = z (f l) := rfl

@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _

theorem map_rename [Finite X] (f : X → Y) (g : R →+* S) (z : BoseWeight R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => (MvPowerSeries.rename_map _ _ _).symm

theorem comap_rename [Finite X] (f : X → Y) (g : L' → L) (z : BoseWeight R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl

/-- Product weight for systems with independent labels and rows. -/
def prod [Finite X] [Finite Y] (w : BoseWeight R L X) (u : BoseWeight R L' Y) :
    BoseWeight R (L × L') (X ⊕ Y) :=
  comap Prod.fst (rename Sum.inl w) * comap Prod.snd (rename Sum.inr u)

@[simp]
theorem prod_one_one [Finite X] [Finite Y] :
    prod (R := R) (L := L) (L' := L') (X := X) (Y := Y) 1 1 = 1 := by
  simp [prod]

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
