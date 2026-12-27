module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate

/-!
# House estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

lemma Above.exists_of_not_isArch {u : AbsPlace} (hu : ¬u.IsArch) :
    ∃ q, ∃ v : Above q, v.val = u := by
  cases h : u.base with
  | finite q => exact ⟨q, ⟨u,h⟩, rfl⟩
  | infinite i => exact (hu (by simpa [AbsPlace.IsArch, h] using Subsingleton.elim i ratInf)).elim

lemma integral_iff_above {a : Qbar} :
    IsIntegral ℤ a ↔ ∀ q (u : Above q), u.abs a ≤ 1 := by
  refine ⟨fun h _ u => AbsPlace.abs_le_one u.not_isArch h, fun h =>
    isIntegral_of_abs_le_one fun u hu => ?_⟩
  obtain ⟨_,v,rfl⟩ := Above.exists_of_not_isArch hu
  exact h _ v

namespace Seed.House

variable {A B : ℝ} {x y : Qbar}

lemma mono (h : House A x) (le : A ≤ B) : House B x :=
  Pole.Fits.mono h (smul_le_smul_of_nonneg_right le Pole.H_nonneg)

lemma mk (ha : ∀ u : AbsPlace, u.IsArch → u.abs x ≤ Real.exp A)
    (hf : ∀ q (u : Above q), u.abs x ≤ 1) : House A x := by
  intro u
  rw [Pole.smul_apply, Pole.H_inl]
  split
  · simpa using ha u ‹_›
  · rename_i hu
    obtain ⟨_,v,rfl⟩ := Above.exists_of_not_isArch hu
    simpa using hf _ v

lemma arch (h : House A x) {u : AbsPlace} (hu : u.IsArch) :
    u.abs x ≤ Real.exp A := by
  simpa [Pole.H_inl, hu] using h u

lemma above (h : House A x) {q} (u : Above q) : u.abs x ≤ 1 := by
  simpa [Pole.H_inl, u.not_isArch] using h u

lemma integral (h : House A x) : IsIntegral ℤ x :=
  integral_iff_above.mpr fun _ => h.above

lemma exists_of_integral (hx : IsIntegral ℤ x) : ∃ A, House A x := by
  obtain ⟨C,hC⟩ := (AbsPlace.finite_range_abs x).bddAbove
  exact ⟨C, mk (fun u _ => (hC ⟨u,rfl⟩).trans (by linarith [Real.add_one_le_exp C])) (integral_iff_above.mp hx)⟩

lemma zero : House A 0 := Pole.Fits.zero _
lemma one : House 0 1 := by simpa [House] using Pole.Fits.one
lemma neg (h : House A x) : House A (-x) := Pole.Fits.neg h

lemma add (hx : House A x) (hy : House A y) : House (A + Real.log 2) (x + y) := by
  simpa [House, add_smul] using Pole.Fits.add hx hy

lemma sub (hx : House A x) (hy : House A y) : House (A + Real.log 2) (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma mul (hx : House A x) (hy : House B y) : House (A + B) (x * y) := by
  simpa [House, add_smul] using Pole.Fits.mul hx hy

lemma pow (h : House A x) (n : ℕ) : House (n * A) (x ^ n) := by
  simpa only [House, mul_smul, Nat.cast_smul_eq_nsmul] using Pole.Fits.pow h n

lemma natCast (n : ℕ) : House (Real.log n) n := Pole.fits_natCast n
lemma intCast (n : ℤ) : House (Real.log |(n : ℝ)|) n := Pole.fits_intCast n

lemma act (h : House A x) (σ : GQ) : House A (σ x) := by
  intro u
  have hu : σ • σ⁻¹ • u = u := smul_inv_smul _ _
  rw [← hu, AbsPlace.abs_smul_apply]
  apply (h (σ⁻¹ • u)).trans
  simp only [Pole.smul_apply, Pole.H_inl]
  exact le_rfl

variable {ι : Type*} {s : Finset ι} {f : ι → Qbar}

lemma sum (h : ∀ i ∈ s, House A (f i)) :
    House (A + Real.log s.card) (∑ i ∈ s, f i) := by
  simpa [House, add_smul] using Pole.Fits.sum h

lemma prod {a : ι → ℝ} (h : ∀ i ∈ s, House (a i) (f i)) :
    House (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h _ (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Seed.House
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
