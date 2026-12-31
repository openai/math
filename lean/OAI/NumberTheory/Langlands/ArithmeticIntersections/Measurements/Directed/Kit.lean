module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Dress

/-!
# An abstraction boundary for bath finance

* `Kit`: Size bookkeeping at finite stage.
* `Free` arrows are **bundle** maps regardless of pricing generic/local.
* Caps account for bounds on arrows (generic: effective twist, local: shift).
  This is a coarse control system (the specific cap or pays predicate doesn't
  affect prices). Caps also have a degree-like mass (`cost`); generic pricing
  can simply set it to zero.
* `fits` controls slopes. `good` (bounded slopes) will also serve in the price law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

structure Kit (C : Ac.{0}) [Tensor C] where
  rank : C → ℝ
  fits : C → ℝ → Prop
  Free : ∀ {X Y : C}, Mor X Y → Prop
  Cap : Type
  [mon : AddCommMonoid Cap]
  cost : Cap →+ ℝ
  Pays : Cap → ∀ {X Y : C}, Mor X Y → Prop

  rank_nonneg (X) : 0 ≤ rank X
  rank_zero : rank 0 = 0
  rank_bip (X Y) : rank (bip X Y) = rank X + rank Y
  rank_unit : rank (tUnit C) = 1
  rank_tensor (X Y) : rank (X ⊗ₒ Y) = rank X * rank Y
  zero_of_rank {X} : rank X = 0 → aid X = 0

  fits_mono {X s t} : fits X s → s ≤ t → fits X t
  fits_zero : fits 0 0
  fits_bip {X Y t} : fits X t → fits Y t → fits (bip X Y) t
  fits_unit : fits (tUnit C) 0
  fits_tensor {X Y s t} : fits X s → fits Y t → fits (X ⊗ₒ Y) (s + t)

  free_zero (X Y) : Free (0 : Mor X Y)
  free_add {X Y} {f g : Mor X Y} : Free f → Free g → Free (f + g)
  free_div {X Y} (z : ℤ) (hz : z ≠ 0) (f : Mor X Y) : Free (z • f) → Free f
  free_id (X) : Free (aid X)
  free_seq {X Y Z} {f : Mor X Y} {g : Mor Y Z} : Free f → Free g → Free (f ≫ₐ g)
  free_fst (X Y) : Free (bip.fst : Mor (bip X Y) X)
  free_snd (X Y) : Free (bip.snd : Mor (bip X Y) Y)
  free_inl (X Y) : Free (bip.inl : Mor X (bip X Y))
  free_inr (X Y) : Free (bip.inr : Mor Y (bip X Y))
  free_tensor {X Y Z W} {f : Mor X Z} {g : Mor Y W} :
    Free f → Free g → Free (f ⊗ₐ g)
  free_assoc (X Y Z) : Free (tAssoc X Y Z).hom ∧ Free (tAssoc X Y Z).inv
  free_braid (X Y) : Free (tBraid X Y).hom ∧ Free (tBraid X Y).inv
  free_lunit (X) : Free (tLUnit X).hom ∧ Free (tLUnit X).inv
  free_runit (X) : Free (tRUnit X).hom ∧ Free (tRUnit X).inv

  cost_nonneg (a) : 0 ≤ cost a
  pays_free (a) {X Y} {f : Mor X Y} : Free f → Pays a f
  pays_add {a X Y} {f g : Mor X Y} : Pays a f → Pays a g → Pays a (f + g)
  pays_seq {a b X Y Z} {f : Mor X Y} {g : Mor Y Z} :
    Pays a f → Pays b g → Pays (a + b) (f ≫ₐ g)
  pays_tensor {a b X Y Z W} {f : Mor X Z} {g : Mor Y W} :
    Pays a f → Pays b g → Pays (a + b) (f ⊗ₐ g)
  exists_pays {X Y} (f : Mor X Y) : ∃ a, Pays a f

attribute [instance] Kit.mon

variable {C : Ac.{0}} [Tensor C]

def Kit.good (k : Kit C) (X : C) : Prop := ∃ s, k.fits X s

/-- Valid even for tests on extremely large bath objects
(as long as slopes are bounded at the finite stage). -/
def Dress.Valid (k : Kit C) (d : Dress C) : Prop :=
  d.ind (motive := fun _ => Prop) True (fun X _ => k.good X) (fun _ _ => And)

/-- Vertical score amplitude bound. -/
def Dress.Band (k : Kit C) (d : Dress C) : ℝ → Prop :=
  d.ind (motive := fun _ => ℝ → Prop) (0 ≤ ·)
    (fun X c t => ∃ s, 0 ≤ s ∧ k.fits X s ∧ c * s ≤ t)
    (fun _ _ l r t => ∃ a b, l a ∧ r b ∧ a + b ≤ t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
