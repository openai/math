module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Disk
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hadamard formula

We use a logarithmic derivative difference version, which avoids canonical products
and undetermined constants. `Had` is a hypothesis designed to
* apply to entire functions of order one with zeros in the open strip (see
  `Had.of_subquadratic`),
* be stable under products and quotients,
* be useful both for a contour formula and for a uniform zero count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Set Filter Topology Complex

/-- Points safely away from the strip. -/
def Far (z : ℂ) : Prop := 2 ≤ z.re ∨ z.re ≤ -1

/-- Kernel of the Hadamard log derivative difference formula. -/
def dk (z w a : ℂ) : ℂ := (z - a)⁻¹ - (w - a)⁻¹

structure Had (f : MFunc) : Prop where
  support {a} : f.ord a ≠ 0 → a.re ∈ Icc 0 1
  summable : Summable fun a => (f.ord a : ℝ) / (1 + |a.im|)^2
  expansion (z w) :
    HasSum (fun a => (f.ord a : ℂ) * dk z w a) (f.reg z - f.reg w)

variable {f g : MFunc} {z w a : ℂ}

theorem Far.notMem (hz : Far z) : z.re ∉ Icc 0 1 := by
  rintro ⟨_, _⟩; rcases hz with h | h <;> linarith

namespace Had

theorem ord_zero (hf : f.Had) (hz : Far z) : f.ord z = 0 :=
  not_not.mp fun h => hz.notMem (hf.support h)

theorem hasSum (hf : f.Had) (hz : Far z) (hw : Far w) :
    HasSum (fun a => (f.ord a : ℂ) * dk z w a) (logDeriv f z - logDeriv f w) := by
  rw [← reg_eq (hf.ord_zero hz), ← reg_eq (hf.ord_zero hw)]
  exact hf.expansion ..

theorem summable_abs (hf : f.Had) :
    Summable fun a => |(f.ord a : ℝ)| / (1 + |a.im|)^2 :=
  hf.summable.abs.congr fun _ => by rw [abs_div, abs_of_pos (by positivity : 0 < (_ : ℝ)^2)]

theorem one : (1 : MFunc).Had where
  support := by simp
  summable := by simp
  expansion := by simp [reg_one]

theorem mul (hf : f.Had) (hg : g.Had) : (f * g).Had where
  support {a} h := by
    by_contra ha
    have h₁ : f.ord a = 0 := not_not.mp (mt hf.support ha)
    have h₂ : g.ord a = 0 := not_not.mp (mt hg.support ha)
    simp [h₁, h₂] at h
  summable := (hf.summable.add hg.summable).congr fun _ => by simp [add_div]
  expansion z w := by
    rw [reg_mul, reg_mul, add_sub_add_comm]
    exact ((hf.expansion z w).add (hg.expansion z w)).congr_fun fun _ => by simp [add_mul]

theorem inv (hf : f.Had) : f⁻¹.Had where
  support := by simpa using @hf.support
  summable := hf.summable.neg.congr fun _ => by simp [neg_div]
  expansion z w := by
    rw [reg_inv, reg_inv, neg_sub_neg, ← neg_sub]
    exact (hf.expansion z w).neg.congr_fun fun _ => by simp

theorem div (hf : f.Had) (hg : g.Had) : (f / g).Had := by
  rw [div_eq_mul_inv]
  exact hf.mul hg.inv

theorem pow (hf : f.Had) (n : ℕ) : (f ^ n).Had := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem zpow (hf : f.Had) (n : ℤ) : (f ^ n).Had := by
  cases n <;> simp [hf.pow, inv]

theorem prod {ι : Type*} (s : Finset ι) (f : ι → MFunc)
    (h : ∀ i ∈ s, (f i).Had) : (∏ i ∈ s, f i).Had := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

theorem of_linear (ha : a.re ∈ Icc 0 1) : (linear a).Had where
  support {b} hb := by
    by_cases h : b = a
    · exact h.symm ▸ ha
    · simp [h] at hb
  summable := (hasSum_single a (fun _ h => by simp [h])).summable
  expansion z w := by
    let u (b) := ((linear a).ord b : ℂ) * dk z w b
    have : (linear a).reg z - (linear a).reg w = u a := by simp [u, dk, reg_linear]
    rw [this]
    exact hasSum_single (f := u) a (fun _ h => by simp [u, h])

end Had

theorem Far.dist (hz : Far z) (ha : a.re ∈ Icc 0 1) : 1 ≤ ‖z - a‖ := by
  obtain ⟨_, _⟩ := ha
  refine le_trans ?_ (abs_re_le_norm (z-a))
  rw [sub_re, le_abs]
  rcases hz with h | h
  · left; linarith
  · right; linarith

theorem Far.sub_ne (hz : Far z) (ha : a.re ∈ Icc 0 1) : z - a ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (hz.dist ha))

private theorem decay (hz : 1 ≤ ‖z-a‖) :
    ‖z - a‖⁻¹ ≤ (2 + |z.im|) / (1 + |a.im|) := by
  rw [← one_div, div_le_div_iff₀ (zero_lt_one.trans_le hz) (by positivity)]
  have h := abs_im_le_norm (z-a)
  rw [sub_im] at h
  nlinarith [abs_sub_abs_le_abs_sub a.im z.im, abs_sub_comm a.im z.im,
    abs_nonneg z.im]

private theorem disk_dk (hz : 1 ≤ ‖z-a‖) (hw : 1 ≤ ‖w-a‖) :
    ‖dk z w a‖ ≤ ‖w-z‖ * (2 + |z.im|) * (2 + |w.im|) / (1 + |a.im|)^2 := by
  rw [dk, inv_sub_inv (norm_pos_iff.mp (zero_lt_one.trans_le hz))
      (norm_pos_iff.mp (zero_lt_one.trans_le hw)), sub_sub_sub_cancel_right, norm_div,
    norm_mul, div_eq_mul_inv, mul_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (decay hz) (decay hw)
    (by positivity) (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [div_mul_div_comm, ← sq, ← mul_div_assoc, mul_assoc]

private theorem dk_lower (ha : a.re ∈ Icc 0 1) :
    1 / (1 + |a.im|)^2 ≤ 4 * (dk 2 (-1) a).re := by
  have hp := normSq_pos.mpr ((show Far 2 by left; simp).sub_ne ha)
  obtain ⟨ha0, ha1⟩ := ha
  rw [dk, sub_re, inv_re, inv_re]

  have hn : ((-1 : ℂ) - a).re / normSq (-1 - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (normSq_nonneg _)
  suffices 1 / (1 + |a.im|)^2 ≤ 4 * ((2 - a).re / normSq (2-a)) from by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
  calc
    _ ≤ 4 * (1 + |a.im|)^2 := by
      rw [normSq_apply]
      norm_num
      nlinarith [abs_nonneg a.im, sq_abs a.im]
    _ ≤ _ := by
      gcongr
      simp; linarith

/-- Log growth less than quadratic (in particular, a consequence of order one). -/
def Subquadratic (F : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ z, ‖z‖ = R → ‖F z‖ ≤ Real.exp (ε * R^2)

private theorem growth_aux {F} (hg : Subquadratic F) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ z, ‖z‖ = 2*R → ‖F z‖ ≤ C * Real.exp (δ * R^2) := by
  have h : Tendsto (fun R : ℝ => 2*R) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h' : Tendsto (fun R : ℝ => δ / 2 * R^2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).const_mul_atTop (by positivity)
  filter_upwards [h.eventually (hg (δ/8) (by positivity)),
    h'.eventually (eventually_ge_atTop (-Real.log C))] with R h₁ h₂ z hz
  refine (h₁ z hz).trans ?_
  rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp]
  linarith

private theorem tendsto_disk (hf : ∀ x, 0 ≤ f.ord x) (h0 : f.ord 0 = 0)
    (hg : Subquadratic f) (z w : ℂ) :
    Tendsto (fun R => ∑ a ∈ f.cuts (isCompact_closedBall 0 R), (f.ord a : ℂ) * dk z w a) atTop
      (𝓝 (f.reg z - f.reg w)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (1 + 64*‖z-w‖)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (4*‖z‖), eventually_gt_atTop (4*‖w‖),
    growth_aux hg (norm_pos_iff.mpr (ord_zero.mp h0)) hδ] with R hR hRz hRw hb
  rw [dist_comm, dist_eq_norm]
  refine (disk_estimate hR ?_ hf h0 hb (by linarith) (by linarith)).trans_lt ?_
  · positivity
  rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have h : δ * (1 + 64*‖z-w‖) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

private theorem cofinite_dist (f : MFunc) (z : ℂ) :
    ∀ᶠ a in cofinite, f.ord a ≠ 0 → 1 ≤ ‖z - a‖ := by
  refine (f.finite_divisor (isCompact_closedBall z 1)).subset ?_
  intro a ha
  simp only [mem_compl_iff, _root_.Set.mem_ofPred, not_forall, not_le, exists_prop] at ha
  exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact ha.2.le, ha.1⟩

theorem Had.of_subquadratic (hf : ∀ x, 0 ≤ f.ord x) (h0 : f.ord 0 = 0)
    (hsp : ∀ a, f.ord a ≠ 0 → a.re ∈ Icc 0 1) (hg : Subquadratic f) : f.Had := by
  have hp (a : ℂ) : 0 ≤ (f.ord a : ℝ) := by exact_mod_cast hf a
  let u (a) := (f.ord a : ℝ) / (1 + |a.im|)^2
  have hu : 0 ≤ u := fun a => div_nonneg (hp a) (by positivity)
  have hev (a) (ha : f.ord a ≠ 0) :
      ∀ᶠ R in atTop, a ∈ f.cuts (isCompact_closedBall 0 R) := by
    simpa [mem_cuts, ha] using eventually_ge_atTop ‖a‖
  have hs : Summable u := by
    have hlim := ((continuous_re.tendsto _).comp (tendsto_disk hf h0 hg 2 (-1))).const_mul 4
    refine summable_of_sum_le hu fun s => ge_of_tendsto hlim ?_
    have he : ∀ᶠ R in atTop, ∀ a ∈ s.filter (fun a => f.ord a ≠ 0),
        a ∈ f.cuts (isCompact_closedBall 0 R) :=
      (Finset.eventually_all _).mpr fun _ ha => hev _ (Finset.mem_filter.mp ha).2
    filter_upwards [he] with R hR
    rw [← Finset.sum_filter_of_ne (p := fun a => f.ord a ≠ 0) (by
      intro a _ ha hz; exact ha (by simp [u, hz]))]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ha => hR _ ha)
      (fun a _ _ => hu a)).trans ?_
    rw [Function.comp_apply, re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have h := dk_lower (hsp _ (mem_cuts.mp ha).2)
    simpa [u, div_eq_mul_inv, mul_re, mul_left_comm] using mul_le_mul_of_nonneg_left h (hp a)
  refine ⟨hsp _, hs, ?_⟩
  intro z w
  have hv : Summable fun a => (f.ord a : ℂ) * dk z w a := by
    apply Summable.of_norm_bounded_eventually
      (hs.mul_right (‖w-z‖ * (2 + |z.im|) * (2 + |w.im|)))
    filter_upwards [cofinite_dist f z, cofinite_dist f w] with a h₁ h₂
    by_cases h : f.ord a = 0
    · simp [u, h]
    rw [norm_mul, norm_intCast, abs_of_nonneg (hp a)]
    refine (mul_le_mul_of_nonneg_left (disk_dk (h₁ h) (h₂ h)) (hp a)).trans_eq ?_
    unfold u; ring
  have e := tendsto_nhds_unique (tendsto_disk hf h0 hg z w)
    (tendsto_parts hv.hasSum (fun a ha => hev a (by intro hx; exact ha (by simp [hx]))))
  rw [e]
  exact hv.hasSum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
