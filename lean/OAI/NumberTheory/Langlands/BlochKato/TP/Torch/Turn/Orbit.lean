module

import Mathlib.Analysis.Complex.AbsMax
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Roam

/-!
# Circle estimates for reading soft tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial Metric

variable {μ : Type} [Fintype μ]

lemma disc {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R B : ℝ} (hR : 0 < R)
    (h : ∀ t : ℂ, ‖t‖ = R → ‖f t‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z‖ ≤ B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 R)
    isBounded_ball hf.diffContOnCl
  · rw [frontier_ball _ hR.ne']
    simpa [mem_sphere] using h
  · rwa [closure_ball _ hR.ne',mem_closedBall,dist_zero_right]

/-- The whole circle about a test point on a ray is in the unit polydisc. -/
def Safe (z₀ : μ → ℂ) (r : ℝ) (z : μ → ℂ) :=
  ‖z₀‖ + Real.exp r * ‖z-z₀‖ ≤ 1

variable {σ : Emb} {f : Poly μ} {x : μ → K} {r a : ℝ}

lemma ray_factored (hr : 0 < r) (h : High x (fun _ => r) a f) (σ : Emb) (v : μ → ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ t : ℂ, roam σ (liftPt σ x + t • v) f = t ^ ⌈a/r⌉₊ * g t := by
  let p := focus x f
  refine ⟨fun t => ∑ e ∈ p.support,
    σ (p.coeff e) * (t ^ (len e - ⌈a/r⌉₊) * phase e v), by fun_prop, fun t => ?_⟩
  rw [← roam_focus,roam_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have k : ⌈a/r⌉₊ ≤ len e := by
    rw [Nat.ceil_le,div_le_iff₀' hr,len,Nat.cast_sum,Finset.mul_sum]
    exact h _ he
  rw [phase_smul, mul_left_comm (t ^ ⌈a/r⌉₊),← mul_assoc (t ^ ⌈a/r⌉₊),
    ← pow_add,Nat.add_sub_of_le k]

lemma ray_bound (hr : 0 < r) (h : High x (fun _ => r) a f)
    {b : ℝ} (hb : mass f σ ≤ Real.exp b) {z : μ → ℂ} (hz : Safe (liftPt σ x) r z) :
    ‖roam σ z f‖ ≤ Real.exp (b-a) := by
  obtain ⟨g,hg,e⟩ := ray_factored hr h σ (z-liftPt σ x)
  have e1 : roam σ z f = g 1 := by simpa using e 1
  rw [e1]
  refine disc hg (Real.exp_pos r) ?_ (by simpa using hr.le)
  intro t ht
  have ok : ‖liftPt σ x + t • (z-liftPt σ x)‖ ≤ 1 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,ht]; exact hz
  have up := (roam_unit σ ok f).trans hb
  rw [e, norm_mul,norm_pow,ht,← Real.exp_nat_mul] at up
  rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos a)]
  refine le_trans ?_ up
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp,← div_le_iff₀ hr]
  exact Nat.le_ceil _

lemma roam_line (σ : Emb) (p v : μ → ℂ) (f : Poly μ) :
    Differentiable ℂ (fun t : ℂ => roam σ (p+t • v) f) := by
  simp_rw [roam_sum,phase,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma roam_some (hf : f ≠ 0) (σ : Emb) : ∃ z, roam σ z f ≠ 0 := by
  by_contra! no
  obtain ⟨e,he⟩ : f.support.Nonempty := by simpa using hf
  have c := roam_coeff (R:=1) zero_le_one
    (fun z _ => show ‖roam σ z f‖ ≤ 0 by simp [no]) he
  simp [mem_support_iff.mp he] at c

/-- A small complex circle avoiding the zeros of a polynomial. -/
lemma orbit (hf : f ≠ 0) (σ : Emb) {p : μ → ℂ} (hp : ‖p‖ < 1) :
    ∃ v : μ → ℂ, ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, ‖t‖ = r →
      ‖p + t • v‖ < 1 ∧ roam σ (p+t • v) f ≠ 0 := by
  obtain ⟨z,hz⟩ := roam_some hf σ
  let v := z-p
  have an : AnalyticOnNhd ℂ (fun t : ℂ => roam σ (p+t • v) f) Set.univ :=
    fun t _ => (roam_line σ p v f).analyticAt t
  rcases (an 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have zero := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) h (Set.mem_univ 1)
    simp [v,hz] at zero
  rw [eventually_nhdsWithin_iff] at h
  have small : ∀ᶠ t : ℂ in 𝓝 0, ‖p+t • v‖ < 1 := by
    exact (show Continuous (fun t : ℂ => ‖p+t • v‖) from by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff.mp (small.and h)
  obtain ⟨s,sp,sr⟩ := exists_between rp
  refine ⟨v,s,sp,?_⟩
  intro t ht
  have nt : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ sp)
  obtain ⟨ok,test⟩ := hr (show dist t 0 < r by simpa [ht])
  exact ⟨ok,test nt⟩

variable {ι : Type*} {U : Ultrafilter ι}

lemma ultra_all {X : Type*} [Nonempty X] {P : ι → X → Prop}
    (h : ∀ z : ι → X, ∀ᶠ i in U, P i (z i)) :
    ∀ᶠ i in U, ∀ x, P i x := by
  classical
  let z := fun i => if h : ∃ x, ¬ P i x then h.choose else Classical.ofNonempty
  filter_upwards [h z] with i hi x
  by_contra hn
  have e : ∃ y, ¬ P i y := ⟨_,hn⟩
  exact e.choose_spec (by simpa [z,e] using hi)

lemma ultra_compact {X : Type*} [TopologicalSpace X] [Nonempty X]
    {s : Set X} (hs : IsCompact s) {P : ι → X → Prop}
    (h : ∀ x ∈ s, ∀ z : ι → X, Tendsto z U (𝓝 x) → ∀ᶠ i in U, P i (z i)) :
    ∀ᶠ i in U, ∀ x ∈ s, P i x := by
  apply ultra_all
  intro z
  by_cases hz : ∀ᶠ i in U, z i ∈ s
  · obtain ⟨x,hx,e⟩ := hs.ultrafilter_le_nhds (U.map z) (le_principal_iff.mpr hz)
    exact (h x hx z e).mono fun _ p _ => p
  · exact (Ultrafilter.eventually_not.mpr hz).mono fun _ hn hm => (hn hm).elim

/-- Extend estimates valid near points regular for a fixed polynomial.
Along an ultrafilter the meaning of "near" can be given by convergence. -/
lemma roam_extend (hf : f ≠ 0) (τ : Emb)
    {σ : ι → Emb} {g : ι → Poly μ} {B : ι → ℝ}
    (h : ∀ (p : μ → ℂ), ‖p‖ < 1 → roam τ p f ≠ 0 →
      ∀ z : ι → μ → ℂ, Tendsto z U (𝓝 p) →
        ∀ᶠ i in U, ‖roam (σ i) (z i) (g i)‖ ≤ B i)
    {R : ℝ} (hR : R < 1) :
    ∀ᶠ i in U, ∀ z : μ → ℂ, ‖z‖ ≤ R → ‖roam (σ i) z (g i)‖ ≤ B i := by
  have k : IsCompact {z : μ → ℂ | ‖z‖ ≤ R} := by
    rw [show {z : μ → ℂ | ‖z‖ ≤ R} = closedBall 0 R by ext z; simp]
    exact isCompact_closedBall ..
  refine ultra_compact k ?_
  intro p hp z hz
  obtain ⟨v,r,rp,ok⟩ := orbit hf τ ((show ‖p‖ ≤ R from hp).trans_lt hR)
  have bound : ∀ᶠ i in U, ∀ t ∈ sphere (0:ℂ) r,
      ‖roam (σ i) (z i+t • v) (g i)‖ ≤ B i := by
    refine ultra_compact (isCompact_sphere ..) ?_
    intro t ht t' ht'
    obtain ⟨small,nz⟩ := ok t (by simpa using ht)
    exact h _ small nz _ (hz.add (ht'.smul tendsto_const_nhds))
  filter_upwards [bound] with i hi
  simpa using disc (roam_line (σ i) (z i) v (g i)) rp
    (fun t ht => hi t (by simpa)) (show ‖(0:ℂ)‖ ≤ r by simpa using rp.le)

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
