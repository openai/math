module

public import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! # Equivalence through depth on frames -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def Mate (d : ℝ) (x y : Fr p ι) : Prop := SubAt d x y ∧ SubAt d y x

def Twin (d : ℝ) (x y : Fr p ι) : Prop :=
  GeneralLinearGroup.map (Ideal.Quotient.mk (ideal p d)) x =
  GeneralLinearGroup.map (Ideal.Quotient.mk (ideal p d)) y

variable {d e : ℝ} {x y z w : Fr p ι}

lemma Mate.refl (x : Fr p ι) : Mate d x x := ⟨.refl _, .refl _⟩

lemma Mate.symm (h : Mate d x y) : Mate d y x := ⟨h.2,h.1⟩

lemma Mate.trans (h : Mate d x y) (h' : Mate d y z) : Mate d x z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma Mate.mono (h : Mate d x y) (he : e ≤ d) : Mate e x y :=
  ⟨h.1.mono he, h.2.mono he⟩

lemma Mate.left (h : Mate d x y) (g) : Mate d (g*x) (g*y) :=
  ⟨h.1.left _, h.2.left _⟩

lemma Mate.unit (h : Mate d x 1) (g) : Mate d (g*x) g := by
  simpa using h.left g

lemma Mate.unit_inv (h : Mate d x 1) : Mate d x⁻¹ 1 := by
  simpa using h.symm.left x⁻¹

lemma mate_one_iff :
    Mate d x 1 ↔ IntM d x.val ∧ IntM d (x⁻¹).val := by
  simp [Mate, SubAt]

lemma Twin.refl (x : Fr p ι) : Twin d x x := rfl
lemma Twin.symm (h : Twin d x y) : Twin d y x := Eq.symm h
lemma Twin.trans (h : Twin d x y) (h' : Twin d y z) : Twin d x z := Eq.trans h h'

lemma Twin.mul (h : Twin d x y) (h' : Twin d z w) : Twin d (x*z) (y*w) := by
  rw [Twin,map_mul,map_mul,h,h']

lemma Twin.inv (h : Twin d x y) : Twin d x⁻¹ y⁻¹ := by
  rw [Twin,map_inv,map_inv,h]

lemma twin_iff :
    Twin d x y ↔ ∀ i j, x.val i j - y.val i j ∈ ideal p d := by
  rw [Twin,Units.ext_iff,← Matrix.ext_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ Ideal.Quotient.eq

lemma Twin.mono (h : Twin d x y) (he : e ≤ d) : Twin e x y :=
  twin_iff.mpr fun i j ↦ ideal_anti he (twin_iff.mp h i j)

lemma Twin.subAt (h : Twin d x y) : SubAt d x y := by
  have he := (Twin.refl y⁻¹).mul h
  rw [inv_mul_cancel] at he
  intro i j
  have := (isInt_of_mem (twin_iff.mp he i j)).add (intM_one i j)
  simpa using this

lemma Twin.mate (h : Twin d x y) : Mate d x y := ⟨h.subAt,h.symm.subAt⟩

end OAI.NumberTheory.Langlands.Fr
