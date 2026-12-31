module

public import Mathlib.Data.Finset.Sym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase

/-!
# Index convention for Einstein equations

For the wave analyses we use **packed** components of symmetric tensors;
the wave equation for the metric has field index `IdS`. Thus no need
to preserve symmetry as an extra invariant, nor to prove stability on
a larger space of perturbations than required.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

abbrev IdS := Sym2 (Fin 4)
abbrev Ten (R : Type*) := IdS → R
abbrev Four (R : Type*) := Fin 4 → R
abbrev TenF := X 4 → Ten ℝ

variable {R : Type*}

def unpack (h : Ten R) (i j : Fin 4) : R := h s(i, j)

def tensor (h : TenF) (x : X 4) : Mat 4 := unpack (h x)

lemma unpack_swap (h : Ten R) (i j : Fin 4) : unpack h i j = unpack h j i :=
  congrArg h Sym2.eq_swap

lemma ext_ten {a b : Ten R}
    (h : ∀ i j, unpack a i j = unpack b i j) : a = b := by
  funext p
  exact Sym2.inductionOn p h

variable [CommRing R] [Algebra ℚ R]

def half : R := algebraMap ℚ R (1/2)

lemma half_add_half : (half : R) + half = 1 := by
  rw [half, ← map_add]
  rw [show (1 : ℚ)/2 + 1/2 = 1 by norm_num, map_one]

def pack (a : Four (Four R)) : Ten R :=
  Sym2.lift ⟨fun i j => half * (a i j + a j i), fun _ _ => congrArg _ (add_comm ..)⟩

lemma unpack_pack (a : Four (Four R)) (i j : Fin 4) :
    unpack (pack a) i j = half * (a i j + a j i) := rfl

lemma unpack_pack_eq {a : Four (Four R)} (ha : ∀ i j, a i j = a j i) :
    unpack (pack a) = a := by
  funext i j
  rw [unpack_pack, ha j i, mul_add, ← add_mul, half_add_half, one_mul]

@[simp] lemma pack_unpack (a : Ten R) : pack (unpack a) = a := by
  apply ext_ten
  intros
  rw [unpack_pack_eq (unpack_swap a)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
