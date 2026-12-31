module

public import OAI.NumberTheory.Langlands.Bose.Roots.RootTap
import Mathlib.Data.Nat.Choose.Sum
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Translation at polynomial readout

For truncated prices we impose nilpotence only as seen by the
background; in particular it is convenient to represent the
truncated ring itself with truncated readout on ordinary polynomials.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

open MvPolynomial
namespace Roots

variable {E K ι : Type} [Field K] [Fintype ι] {A : Type} [CommRing A] [Algebra K A]


def shear (y : ι → A) : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
  aeval fun i => X i + C (y i)

omit [Fintype ι] in
@[simp] theorem shear_X (y : ι → A) (i : ι) : shear y (X i) = X i + C (y i) := aeval_X ..
omit [Fintype ι] in
@[simp] theorem shear_C (y : ι → A) (a : A) : shear y (C a) = C a := (shear y).commutes _

open Classical in
private theorem shear_mon (y : ι → A) (m n : ι → ℕ) :
    (shear y (mon X n)).coeff (fin m) =
      if m ≤ n then (∏ i, ((n i).choose (m i) : A)) * mon y (n-m) else 0 := by
  let t i := Finset.range (n i + 1)
  have h : shear y (mon X n) =
      ∑ k ∈ Fintype.piFinset t, monomial (fin k)
        ((∏ i, ((n i).choose (k i) : A)) * mon y (n-k)) := by
    rw [mon, map_prod]
    simp_rw [map_pow, shear_X, add_pow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [monomial_fin, mon, Finset.prod_mul_distrib]
    ring
  rw [h, coeff_sum]
  simp [coeff_monomial, t]; congr 1

def Hidden (q : ℕ) (s : Back E K A) (a : A) : Prop :=
  q ≠ 0 → ∀ g ∈ s.values, ∀ c, g (a^q * c) = 0

private theorem factor (i : ι) (n : ι → ℕ) (q : ℕ) (hn : q ≤ n i) :
    (X i ^ q : MvPolynomial ι A) ∣ mon X n :=
  (pow_dvd_pow _ hn).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem extract_mul_X (m : ι → ℕ) (q : ℕ) (hq : q ≠ 0)
    (i : ι) (f : MvPolynomial ι A) :
    extract q m (X i^q * f) = 0 := by
  classical
  let n (j : ι) := if j = i then q else 0
  have eq : (X i^q : MvPolynomial ι A) = mon X n := by simp [mon, n, apply_ite]
  rw [eq, extract_mon, ite_eq_right]
  rintro ⟨a, e⟩
  exact (a hq i).not_ge (by simpa [n] using e i)

theorem base_hidden (R : Roots E ι) (K : Type) [Field K] (b : ℝ) (i : ι) :
    Hidden R.q (R.base K b) (X i) := by
  intro hq g hg f
  rw [base, Sheet.values_mk] at hg
  obtain ⟨m, rfl⟩ := hg
  exact extract_mul_X _ _ hq _ _


variable {q : ℕ} (hq : CutOK K q)
  (s : Back E K A) (y : ι → A) (hy : ∀ i, Hidden q s (y i))
  (g : A →ₗ[K] K) (hg : g ∈ s.values)

include hq hy hg in
open Classical in
private theorem term (m n : ι → ℕ) (a : A) :
    g (extract q m (shear y (monomial (fin n) a))) =
      if allowed q n ∧ m ≤ n then
        (∏ i, ((n i).choose (m i) : K)) * g (mon y (n-m) * a) else 0 := by
  by_cases hn : allowed q n
  · rw [monomial_fin, map_mul, shear_C, extract_C_mul, extract_apply, shear_mon]
    by_cases h : m ≤ n
    · have hm : allowed q m := fun hp i => (h i).trans_lt (hn hp i)
      rw [ite_eq_left hm, ite_eq_left h, ite_eq_left ⟨hn, h⟩, ← smul_eq_mul _ (g _), ← map_smul,
        Algebra.smul_def, map_prod]
      congr 1
      simp; ring
    · simp [h]
  rw [ite_eq_right (fun H => hn H.1)]
  unfold allowed at hn
  push Not at hn
  obtain ⟨hp, i, hi⟩ := hn
  obtain ⟨f, hf⟩ : (X i^q : MvPolynomial ι A) ∣ monomial (fin n) a := by
    rw [monomial_fin]
    exact dvd_mul_of_dvd_right (factor i n q hi) _
  rw [hf, map_mul, map_pow, shear_X, hq hp, add_mul, ← map_pow, map_add,
    extract_mul_X _ _ hp, zero_add, extract_C_mul]
  exact hy i hp _ hg _

private def pair (m : ι → ℕ) : (ι →₀ ℕ) ↪ (ι → ℕ × ℕ) where
  toFun n i := (n i, n i-m i)
  inj' _ _ h := DFunLike.ext _ _ fun i => congrArg Prod.fst (congrFun h i)

private def mat (m : ℕ) (j : ℕ × ℕ) : K :=
  if m ≤ j.1 ∧ j.2 = j.1-m then j.1.choose m else 0

private def termPair (q : ℕ) (y : ι → A) (g : A →ₗ[K] K)
    (f : MvPolynomial ι A) (m : ι → ℕ) (j : ι → ℕ × ℕ) : K :=
  (∏ i, mat (m i) (j i)) * g (extract q (fun i => (j i).1)
    (mon (fun i => C (y i)) (fun i => (j i).2) * f))

private theorem mon_C (k : ι → ℕ) :
    mon (fun i => C (y i)) k = (C (mon y k) : MvPolynomial ι A) := by simp [mon, map_prod]


set_option backward.isDefEq.respectTransparency.types false in
include hq hy hg in
private theorem shear_entry (m : ι → ℕ) (f : MvPolynomial ι A) :
    (Function.support (termPair q y g f m)).Finite ∧
      g (extract q m (shear y f)) = ∑ᶠ j, termPair q y g f m j := by
  classical
  have sub : Function.support (termPair q y g f m) ⊆ ↑(f.support.map (pair m)) := by
    intro j hj
    simp only [Function.mem_support, termPair, mon_C, extract_C_mul] at hj
    let n i := (j i).1
    refine Finset.mem_map.mpr ⟨fin n, mem_support_iff.mpr ?_, ?_⟩
    · intro h
      have : extract q n f = 0 := by simp [extract_apply, h]
      apply hj
      rw [this, mul_zero, map_zero, mul_zero]
    · ext i : 1
      have h := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hj) i (Finset.mem_univ _)
      rw [mat] at h
      split at h
      · rename_i he; simp [pair, n, ← he.2]
      · contradiction
  refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_map]
  conv_lhs => rw [f.as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  obtain ⟨n, rfl⟩ := fin.surjective n
  rw [term hq s y hy g hg]
  simp [termPair, pair, mat, Finset.prod_ite_zero, mon_C, extract_apply]
  simp only [show m ≤ n ↔ ∀ i, m i ≤ n i from Iff.rfl]
  by_cases h : allowed q n
  · simp only [h, true_and, ↓reduceIte]
    congr 1
  · simp [h]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shear_le (R : Roots E ι) (σ : Stage E K)
    (hok : CutOK K R.q) (hid : ∀ i, Hidden R.q s (y i))
    (x : Sheet E (MvPolynomial ι A)) :
    bill σ.p (R.extend σ.b s) (x.map (shear y)) ≤
      bill σ.p (R.extend σ.b s) (R.taps σ.b (fun i => C (y i)) * x) := by
  rw [bill, bill, alone, both]
  refine σ.ports_le _ _ _ (fun _ => mat) ?_ ?_ _ _ _ ?_
  · intro; intros
    unfold mat; split
    · exact σ.charge_nat _
    · simp
  · intro i m j h
    unfold mat at h
    split at h
    · rename_i he; rw [bothFee, fee, fee, he.2, Nat.cast_sub he.1]; ring
    · contradiction
  · rintro m ⟨f, g⟩ h
    have : g ∈ s.values := by
      unfold Sheet.zip Sheet.zipWith at h
      rw [Sheet.values_mk] at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j.2, congrArg Prod.snd hj⟩
    exact shear_entry hok s y hid g this m f

end Roots
end OAI.NumberTheory.Langlands.Bose
