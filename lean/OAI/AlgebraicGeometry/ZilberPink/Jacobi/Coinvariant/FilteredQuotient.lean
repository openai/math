module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Specialization
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Filtered quotient recipe
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix

/-- A choice of columns for a quotient. `tests` will control a minor. -/
structure Cut (n m : Type) where
  f : m → n
  tests : n → (n ⊕ m)

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

namespace Cut

variable (k : Cut n m)

abbrev incl := pluck ℂ k.f

/-- Gate `G K + incl L` with `K` and `L` built out of tests. -/
def gate (G : Matrix n n ℂ) :=
  G * (pluck ℂ k.tests).toRows₁ + k.incl * (pluck ℂ k.tests).toRows₂

def proj (G) := (pluck ℂ k.tests).toRows₂ * (k.gate G)⁻¹

abbrev plate (F : Matrix m n ℂ) := F * k.incl

structure Open (g : n → ℤ) (G : Matrix n n ℂ) : Prop where
  unit : IsUnit (k.gate G)
  shift : ShiftGE (g ∘ k.f) g 0 (k.proj G)

section
variable {F : Matrix m n ℂ} {G : Matrix n n ℂ}

lemma project (u : IsUnit (k.gate G)) (z : F * G = 0) :
    k.plate F * k.proj G = F := by
  have e : F * k.gate G = k.plate F * (pluck ℂ k.tests).toRows₂ := by
    rw [gate,Matrix.mul_add,← Matrix.mul_assoc,z,Matrix.zero_mul,zero_add,
      ← Matrix.mul_assoc]
  rw [proj,← Matrix.mul_assoc,← e,Matrix.mul_assoc,mul_nonsing_inv,Matrix.mul_one]
  exact (isUnit_iff_isUnit_det _).mp u

lemma plate_unit (u : IsUnit (k.gate G)) (z : F * G = 0)
    (s : Function.Surjective F.mulVec) : IsUnit (k.plate F) :=
  mulVec_surjective_iff_isUnit.mp (msurj_of_mul (B:=k.proj G) (by
    rw [k.project u z]
    exact s))

omit [DecidableEq n] in
lemma together (ker : F.mulVecLin.ker ≤ G.mulVecLin.range) (A : Matrix n m ℂ)
    (good : IsUnit (F * A)) :
    Function.Surjective (fromCols G A).mulVec := by
  intro v
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr good (F *ᵥ v)
  obtain ⟨y,hy⟩ := ker (show F *ᵥ (v - A *ᵥ x) = 0 by
    rw [mulVec_sub,mulVec_mulVec,hx,sub_self])
  refine ⟨Sum.elim y x,?_⟩
  rw [fromCols_mulVec_sumElim]
  exact eq_sub_iff_add_eq.mp hy
end

/-- Nonempty locus and filtered projections throughout that locus. -/
lemma exist {Y : Type} [Nonempty Y] (g : n → ℤ)
    (F : Y → Matrix m n ℂ) (G : Y → Matrix n n ℂ)
    (surj : ∀ y, Function.Surjective (F y).mulVec)
    (ker : ∀ y, (F y).mulVecLin.ker = (G y).mulVecLin.range) :
    ∃ k : Cut n m, (∃ y, IsUnit (k.gate (G y))) ∧
      ∀ y, IsUnit (k.gate (G y)) → k.Open g (G y) := by
  obtain ⟨f,⟨y,hy⟩,shift⟩ := pivotFamily g F surj
  obtain ⟨tests,h⟩ := picked _ (together (ker y).le _ hy)
  let k : Cut n m := ⟨f,tests⟩
  refine ⟨k,⟨y,?_⟩,fun w u => ⟨u,?_⟩⟩
  · rw [← fromRows_toRows (pluck ℂ tests),fromCols_mul_fromRows] at h
    exact h
  · have z := (mat_range_le_ker ..).mp (ker w).ge
    have eq : k.proj (G w) = (k.plate (F w))⁻¹ * F w := by
      conv_rhs => rhs; rw [← k.project u z]
      rw [← Matrix.mul_assoc,nonsing_inv_mul,Matrix.one_mul]
      exact (isUnit_iff_isUnit_det _).mp (k.plate_unit u z (surj w))
    rw [eq]
    exact shift w

end Cut
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
