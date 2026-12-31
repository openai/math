module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToModel
import Mathlib.RingTheory.Valuation.Integral

/-!
# Adapter: gauge families
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open Wide

lemma integral_norm {K L : Type*} [CommRing K] [NormedField L] [IsUltrametricDist L]
    {x : K} (hx : IsIntegral ℤ x) (σ : K →+* L) :
    ‖σ x‖ ≤ 1 := by
  let v : Valuation K NNReal :=
    { toFun := fun x => ‖σ x‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by simp
      map_add_le_max' := fun x y => by
        rw [map_add]; exact IsUltrametricDist.norm_add_le_max .. }
  exact (Valuation.integer.integers v).mem_of_integral (hx.tower_top)

namespace Gauge

open MvPolynomial
variable {I J K : Type} [Field K]
variable (g : Gauge I K) (r : Receiver I J)

def coeff (i : I) (k l : ℕ) :=
  (g.P i).coeff k * (-g.c i)^l * k.choose l

def index (root i : I) (k l : ℕ) : I →₀ ℕ :=
  Finsupp.single i (k-l) + Finsupp.single root l

/-- Multivariate gauges for the wide model. -/
def gauges : Gauges I K where
  Q i := ∑ k ∈ Finset.range (g.n i+1), ∑ l ∈ Finset.range (k+1),
    monomial (index r.root i k l) (g.coeff i k l)
  n := g.n

lemma gauges_eval (σ : K →+* ℂ) (v : I → ℂ) (i : I) :
    MvPolynomial.eval v (((g.gauges r).Q i).map σ) = (g.map σ).eval r.root i v := by
  classical
  rw [eval,map_P,map_c,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
  simp only [gauges,map_sum,map_monomial,eval_monomial]
  apply Finset.sum_congr rfl; intro k _
  rw [sub_eq_add_neg,← neg_mul,add_comm (v i),add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  simp only [coeff,index,map_mul,map_pow,map_neg,map_natCast,mul_pow]
  rw [Finsupp.prod_add_index (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  ring

variable {g r} {i : I} {k l k' l' : ℕ} {E : Finset Nat.Primes} {γ : Nat.Primes → ℝ}

lemma ne_zero (hl : l ≠ 0) (h : g.coeff i k l ≠ 0) : g.c i ≠ 0 := by
  intro hc; exact h (by simp [coeff,hc,hl])

private lemma inj (hg : g.Valid r E γ)
    (hl : l ≤ k) (hl' : l' ≤ k')
    (h : g.coeff i k l ≠ 0) (h' : g.coeff i k' l' ≠ 0)
    (e : index r.root i k l = index r.root i k' l') :
    k = k' ∧ l = l' := by
  classical
  have hi := DFunLike.congr_fun e i
  have hj := DFunLike.congr_fun e r.root
  by_cases ho : i = r.root
  · have hc : g.c i = 0 := ho ▸ hg.root
    have : l = 0 := Classical.byContradiction fun hh => ne_zero hh h hc
    have : l' = 0 := Classical.byContradiction fun hh => ne_zero hh h' hc
    simp [index,ho] at hi
    omega
  · simp [index,ho,Ne.symm ho] at hi hj
    omega

private lemma at_index (hg : g.Valid r E γ) (hk : k ≤ g.n i) (hl : l ≤ k)
    (h : g.coeff i k l ≠ 0) :
    ((g.gauges r).Q i).coeff (index r.root i k l) = g.coeff i k l := by
  classical
  simp only [gauges,coeff_sum,coeff_monomial]
  have hz k' l' (hl' : l' ∈ Finset.range (k'+1)) (hne : ¬ (k' = k ∧ l' = l)) :
      (if index r.root i k' l' = index r.root i k l then g.coeff i k' l' else 0) = 0 := by
    split
    · exact Classical.byContradiction fun h' => hne (inj hg (by simpa [Nat.lt_succ_iff] using hl') hl h' h ‹_›)
    rfl
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
    · simp
    · exact fun _ hh ne => hz _ _ hh (fun he => ne he.2)
  · exact fun _ _ ne => Finset.sum_eq_zero (fun _ hh => hz _ _ hh (fun he => ne he.1))

private lemma extract (hg : g.Valid r E γ)
    {z} (h : ((g.gauges r).Q i).coeff z ≠ 0) :
    ∃ k l, k ≤ g.n i ∧ l ≤ k ∧ g.coeff i k l ≠ 0 ∧ z = index r.root i k l ∧
      ((g.gauges r).Q i).coeff z = g.coeff i k l := by
  classical
  simp only [gauges,coeff_sum,coeff_monomial] at h
  obtain ⟨k,hk,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l,hl,h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finset.mem_range,Nat.lt_succ_iff] at hk hl
  split at h'
  · subst z; exact ⟨_,_,hk,hl,h',rfl,at_index hg hk hl h'⟩
  · contradiction

private lemma norm_coeff (hg : g.Valid r E γ)
    (p : Nat.Primes) (σ : K →+* QpBar p) :
    ‖σ (g.coeff i k l)‖ ≤ ‖σ (g.c i)‖ ^ l := by
  simp only [coeff,map_mul,map_pow,map_neg,norm_mul,norm_pow,norm_neg]
  calc
    _ ≤ 1 * ‖σ (g.c i)‖ ^ l * 1 := by
      gcongr
      · exact integral_norm (hg.integral ..) σ
      · exact integral_norm (isIntegral_natCast _) σ
    _ = _ := by ring

variable [Fintype I]

private lemma diff_index (g : Gauge I K) (r : Receiver I J) (hl : l ≤ k) :
    (g.gauges r).diff r.model.h i (index r.root i k l) =
      (g.n i - k : ℝ) * (-r.h i) + l * (r.h r.root - r.h i) := by
  classical
  simp only [Gauges.diff,index,gauges,Receiver.model,Finsupp.add_apply,Finsupp.single_apply]
  simp [Nat.cast_sub hl,add_mul,Finset.sum_add_distrib]
  ring

private lemma triangular (hr : r.Valid) (hg : g.Valid r E γ)
    {z} (hz : (g.gauges r).Lower i z) :
    0 < (g.gauges r).diff r.model.h i z := by
  obtain ⟨k,l,hk,hl,h,rfl,_⟩ := extract hg hz.2
  rw [diff_index g r hl]
  obtain rfl | hp := Nat.eq_zero_or_pos l
  · have hlt : k < g.n i := lt_of_le_of_ne hk (fun e =>
      hz.1 (by simp [index,e,Gauges.topTerm,gauges]))
    simpa using mul_pos (sub_pos.mpr (Nat.cast_lt (α := ℝ) |>.mpr hlt))
      (neg_pos.mpr (hr.h_neg i))
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (neg_nonneg.mpr (hr.h_neg i).le))
    (mul_pos (by positivity) (sub_pos.mpr (hg.tilt _ (ne_zero hp.ne' h))))

lemma Valid.gauges (hg : g.Valid r E γ) (hr : r.Valid) :
    (g.gauges r).Valid r.model E γ where
  pos := hg.degree
  top i := by
    have h : g.coeff i (g.n i) 0 = 1 := by
      simp [coeff,n,(hg.monic i).coeff_natDegree]
    have ha := (at_index hg le_rfl (Nat.zero_le _) (h.trans_ne one_ne_zero)).trans h
    simpa [Gauges.topTerm,index] using! ha
  triangular _ _ := triangular hr hg
  small p hp σ i z := by
    by_cases h : ((g.gauges r).Q i).coeff z = 0
    · simp [h]
    obtain ⟨k,l,_,_,_,_,e⟩ := extract hg h
    rw [e]
    exact (norm_coeff hg p σ).trans (pow_le_one₀ (norm_nonneg _) (hg.small _ hp _ _))
  strict p hp hγ σ i z hz := by
    obtain ⟨k,l,hk,hl,_,rfl,e⟩ := extract hg hz.2
    rw [e]
    apply (norm_coeff hg p σ).trans_lt
    obtain rfl | h := Nat.eq_zero_or_pos l
    · rw [pow_zero,Real.one_lt_exp_iff]
      exact mul_pos hγ (triangular hr hg hz)
    apply (pow_lt_pow_left₀ (hg.root_margin _ hp hγ σ i) (norm_nonneg _) h.ne').trans_le
    rw [← Real.exp_nat_mul,diff_index g r hl,mul_left_comm _ (γ p)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hγ.le
    exact le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (neg_nonneg.mpr (hr.h_neg i).le))

end Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
