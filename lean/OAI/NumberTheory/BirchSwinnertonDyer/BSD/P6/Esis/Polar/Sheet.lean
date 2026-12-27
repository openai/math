module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Growth
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Completion

For a single pair define the product integral ("ribbon"), completed on
both rows (`window`). The integral varies holomorphically off 2.
If finite data have Tracks, the sum of ribbons is therefore `−4 P Λ`:
it suffices to check this on the right, where it follows by unfolding and
the beta integral.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Set
open scoped Real

variable {D n : ℕ}

def fringe (n) (c : Tile D → ℚ) (M : Label D) :=
  mount M (polarize (n+1) c)

lemma fringe_zero {c : Tile D → ℚ} (hc : c 0 = 0) (n M) : fringe n c M 0 = 0 := by
  rw [fringe,mount_zero,polarize_zero _ hc,Rat.cast_zero]

variable [NeZero D]

lemma fringe_sum {c : Tile D → ℚ} (hc : c 0 = 0) (M) :
    ∑ v, fringe 0 c M v = 0 := by
  change ∑ v, mount M (polarize 1 c) v = 0
  rw [mount_sum,(leaf_polarize_one hc).sum,Rat.cast_zero]

variable {K : Label D → ℂ → ℂ} (S : Surf n K) {s z : ℂ}

section
variable (c d : Tile D → ℚ) (w : Label D → ℂ)

def stripe (s : ℂ) (M : Label D) (z : ℂ) :=
  w M * (jiblet n z.im (S.q M z) *
    window (port n) (fringe n c M) s z *
    window (stern n) (fringe n d M) s z)

def ribbon (s : ℂ) := paint (stripe S c d w s)

variable {c d}

lemma hasty_stripe (hc : c 0 = 0) (hd : d 0 = 0) (M) (U : Set ℂ)
    (h : U ⊆ {2}ᶜ) (hU : IsCompact U) :
    Hasty U (fun s => stripe S c d w s M) :=
  (((S.jiblet M U).mul (puffy_window _ (fringe_zero hc n M) hU h)).mul
    (puffy_window _ (fringe_zero hd n M) hU h)).mul_left (Puffy.const _)

lemma diff_ribbon (hc : c 0 = 0) (hd : d 0 = 0) :
    DifferentiableOn ℂ (ribbon S c d w) {2}ᶜ :=
  diff_paint isClosed_singleton.isOpen_compl (hasty_stripe S w hc hd)
    fun _ hs M _ hz => differentiableAt_const _ |>.mul
      ((differentiableAt_const _ |>.mul
        (window_diff _ (Sector.pos hz) (fringe_zero hc n M) hs)).mul
        (window_diff _ (Sector.pos hz) (fringe_zero hd n M) hs))

lemma stripe_hasSum (hl : 2 + (port n).natAbs < s.re)
    (hr : 2 + (stern n).natAbs < s.re) (hz : z ∈ sky) (M) :
    HasSum (fun A : Mat ℤ => lensG n s *
        (w M * fringe n c M (tile D (A 0)) * fringe n d M (tile D (A 1)) *
          pennon n s z (S.q M z) (A 0) (A 1)))
      (stripe S c d w s M z) := by
  have l := (window_hasSum _ (fringe n c M) hz hl).mul_left (jiblet n z.im (S.q M z))
  have r := window_hasSum _ (fringe n d M) hz hr
  have h := (l.mul r (l.summable.norm.mul_norm r.summable.norm).of_norm).mul_left (w M)
  refine (rows.hasSum_iff.mpr h).congr_fun fun A => ?_
  simp only [Function.comp_apply,pennon_eq,← lensG_pair]
  rw [show rows A = (A 0,A 1) from rfl]
  ring

end

variable {ι : Type*} [Fintype ι] {P Q : ι → Tile D → ℚ} {w : ι → Label D → ℂ}
  {Λ : ℂ → ℂ}

private lemma series_sum (hl : 2 + (port n).natAbs < s.re)
    (hr : 2 + (stern n).natAbs < s.re) (M z) (hz : z ∈ sky) :
    HasSum (grain S (gust n P Q w) s M z)
      ((lensG n s)⁻¹ * ∑ i, stripe S (P i) (Q i) (w i) s M z) := by
  have hn := lensG_ne_zero n (s := s) (by linarith)
  refine ((hasSum_sum (s := Finset.univ) (fun i _ =>
    stripe_hasSum S (c := P i) (d := Q i) (w i) hl hr hz M)).mul_left _).congr_fun fun A => ?_
  rw [← Finset.mul_sum,inv_mul_cancel_left₀ hn,← Finset.sum_mul]
  rfl

private lemma from_right {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {2}ᶜ)
    (hg : DifferentiableOn ℂ g {2}ᶜ) (h : ∀ᶠ y : ℝ in atTop, f y = g y) :
    EqOn f g {2}ᶜ := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 2))
  obtain ⟨x,hx⟩ := exists_gt b
  have hx' : (x:ℂ) ≠ 2 := by exact_mod_cast (hb x hx.le).2.ne'
  refine (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected hx' ?_
  have hm : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.continuousWithinAt)
      (Eventually.mono self_mem_nhdsWithin (fun _ he e => he (Complex.ofReal_injective e)))
  intro hn
  obtain ⟨y, hy, hy'⟩ := ((hm.eventually hn).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)))).exists
  exact hy (hb y (le_of_lt hy')).1

lemma Tracks.ribbon_sum (T : Tracks n P Q w K Λ) (hs : s ≠ 2) :
    ∑ i, ribbon S (P i) (Q i) (w i) s = -4 * lensP n s * Λ s := by
  refine from_right (.fun_sum fun i _ => diff_ribbon S (w i) (T.zero_left i) (T.zero_right i))
    (((differentiable_lensP n).const_mul (-4)).mul T.entire).differentiableOn ?_ hs
  obtain ⟨a,ha,hw⟩ := T.wind
  filter_upwards [ha,eventually_gt_atTop 2,
    eventually_gt_atTop (2 + (port n).natAbs : ℝ),
    eventually_gt_atTop (2 + (stern n).natAbs : ℝ)] with r h h₂ hl hr
  have e : (r:ℂ) ≠ 2 := by exact_mod_cast h₂.ne'
  have h₁ : 1 < (r:ℂ).re := lt_trans (by norm_num) h₂
  have hn := lensG_ne_zero n (zero_lt_one.trans h₁)
  have m := (wind_unfold S hw h₂ (series_sum S (s := r) hl hr)).mul_left (lensG n r)
  rw [paint_mul,mul_inv_cancel_left₀ hn,paint_sum] at m
  · refine m.unique ((h.mul_left (-4 * lensP n r)).congr_fun fun d => ?_)
    rw [← mul_div_assoc, ← mul_assoc, mul_left_comm (lensG _ _), rosette, gobo_beta _ h₁]
    ring
  · exact fun i M => (hasty_stripe S _ (T.zero_left i) (T.zero_right i) M {(r:ℂ)}
      (singleton_subset_iff.mpr e) isCompact_singleton).comp _ (fun _ _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
