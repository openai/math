module

public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.StepOn.Approx

/-!
# Physical model, fixed windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.BoundedModel

/-!
A supplement on bounded-window completion to P1 Specifications and T:digits.

We already have completeness in windows (`FiberFacts`, `ShellFacts`) and density
in the sense that every lattice is a limit of fg models in *some* bounded window.
Here is the same-window density statement in any nondegenerate temperature window.
Thus it is immaterial if one takes a directed union of windows before or after
passing to the limits.

Degenerate windows are still defined *in* the completion: one cannot in general
approximate such a point by fg models pinned in the very same window.

Also give a direct lemma for a.e.-continuous families in a bounded window (covers piecewise
continuous, with no condition of continuity at ends of cells).
-/

set_option autoImplicit false

open Set Real MeasureTheory Filter
open scoped Topology

attribute [local instance] api

private lemma sharpen {X : Type} [Lattice X] (g : Geometry X) [g.Laws]
    {a b ε : ℝ} {x : X} (w : g.Window a b x) (hab : a < b) (hε : 0 < ε)
    (model : X → Prop) (bounded : ℝ → ℝ → X → Prop)
    (dense : ∀ η > 0, ∃ y, model y ∧ g.valid y ∧ g.rank y x < η)
    (piece : ∀ c d, c < d → ∃ l, model l ∧ bounded c d l ∧ g.Window c d l)
    (clamp : ∀ y l r c d, model y → model l → model r →
      bounded c b l → bounded a d r → d ≤ b →
      model ((y ⊔ l) ⊓ r) ∧ bounded a b ((y ⊔ l) ⊓ r)) :
    ∃ z, model z ∧ bounded a b z ∧ g.rank z x < ε := by
  obtain ⟨y, my, vy, hy⟩ := dense (ε/2) (half_pos hε)
  obtain ⟨t, ht, ht', small⟩ : ∃ t > (0 : ℝ), t < b-a ∧ t * g.mass < ε/4 := by
    have h : Continuous (fun t : ℝ => t * g.mass) := continuous_id'.mul continuous_const
    have small : ∀ᶠ t in 𝓝 (0 : ℝ), t * g.mass < ε/4 :=
      (h.tendsto 0).eventually (gt_mem_nhds (by simpa using show 0 < ε/4 by positivity))
    exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and (mem_nhdsWithin_of_mem_nhds
      ((eventually_lt_nhds (sub_pos.mpr hab)).and small))).exists
  obtain ⟨l, ml, bl, wl⟩ := piece (b-t) b (sub_lt_self _ ht)
  obtain ⟨r, mr, br, wr⟩ := piece a (a+t) (lt_add_of_pos_right _ ht)
  obtain ⟨mz, bz⟩ := clamp y l r (b-t) (a+t) my ml mr bl br (by linarith only [ht'])
  refine ⟨_, mz, bz, ?_⟩
  have vx := w.valid
  have vl := wl.valid
  have vr := wr.valid
  have v := g.valid_sup vy vl
  calc
    _ ≤ g.rank (y ⊔ l) x + g.gap x r := by
      rw [← g.rank_inf vx vr, g.rank_comm x]
      exact (g.rank_triangle (g.valid_inf v vr) (g.valid_inf vx vr) vx).trans
        (add_le_add (g.rank_inf_le v vx vr) le_rfl)
    _ ≤ (g.rank y x + g.gap l x) + g.gap x r := by
      apply add_le_add _ le_rfl
      rw [← g.rank_sup vl vx, sup_comm l]
      exact (g.rank_triangle v (g.valid_sup vx vl) vx).trans
        (add_le_add (g.rank_sup_le vy vx vl) le_rfl)
    _ ≤ (g.rank y x + t * g.mass) + t * g.mass := by
      have left := wl.gap_le w
      have right := w.gap_le wr
      rw [sub_sub_cancel, max_eq_left ht.le] at left
      rw [add_sub_cancel_left, max_eq_left ht.le] at right
      exact add_le_add (add_le_add le_rfl left) right
    _ < ε := by linarith only [hy, small]

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {a b ε : ℝ}

lemma fiber_window {X : DRaw p D} (w : (fiber p _).Window a b X) (hab : a < b) (hε : 0 < ε) :
    ∃ Y, Y.FG ∧ Between a b Y ∧ (fiber p _).rank Y X < ε := by
  apply sharpen (fiber p _) w hab hε (fun Y => Y.FG) Between
  · intro η hη
    have vx := w.valid
    obtain ⟨r, q, hq, hr⟩ := isLat_iff.mp vx
    obtain ⟨y, hy, hy', fg, small⟩ := FiberFacts.approx_fg vx
      ((isLat_std ..).qshift q) (fg_qshift fg_std _) hq η hη
    exact ⟨y, fg, isLat_iff.mpr ⟨r, q, hy, hy'.trans hr⟩, small⟩
  · intro c d h
    obtain ⟨q, hq, hq'⟩ := exists_depth_between p h
    have bt : Between c d (qshift q (std p (DA p D))) :=
      ⟨shift_le_qshift hq'.le, qshift_le_shift hq.le⟩
    exact ⟨_, fg_qshift fg_std _, bt, bt.window⟩
  · intro y l r c d fy fl fr bl br hd
    exact ⟨fg_inf br.isLat fr (fy.sup fl),
      le_inf (le_sup_of_le_right bl.1) ((shift_anti hd).trans br.1), inf_le_of_right_le br.2⟩

/-- Step sampling, uniformly spatially close. -/
private lemma sample (s t : ℝ) (hε : 0 < ε) :
    ∃ σ : ℝ → ℝ, StepOn σ (Ioc s t) ∧ ∀ u ∈ Ioc s t,
      σ u ∈ Ioc s t ∧ dist u (σ u) < ε := by
  obtain ⟨σ, hσ, h⟩ := (StepOn.const ()).sample (a := s) (b := t)
    (Eventually.of_forall (fun _ => mem_univ _)) univ ε hε
  exact ⟨σ, hσ, fun u hu => ⟨(h u hu).1.1, (h u hu).2.1⟩⟩

private lemma step_depth (p : ℕ) [Fact p.Prime] (s t : ℝ) (hab : a < b) :
    ∃ q : ℝ → ℚ, StepOn q (Ioc s t) ∧ ∀ u ∈ Ioc s t,
      a * exp (-u) < q u * logP p ∧ q u * logP p < b * exp (-u) := by
  obtain ⟨c, hc, hc'⟩ := exists_between hab
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  have ev : ∀ᶠ x in 𝓝 (0 : ℝ), a * exp x < c ∧ d < b * exp x :=
    (((continuous_const.mul continuous_exp).tendsto _).eventually
      (gt_mem_nhds (by simpa using hc))).and
        (((continuous_const.mul continuous_exp).tendsto _).eventually
          (lt_mem_nhds (by simpa using hd')))
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨σ, hσ, h⟩ := sample s t hδ
  choose q lo hi using fun u => exists_depth_between p
    (mul_lt_mul_of_pos_right hd (exp_pos (-u)))
  refine ⟨_, hσ.map q, fun u hu => ?_⟩
  obtain ⟨h₁, h₂⟩ := he (y := σ u - u) (by
    rw [Real.dist_eq, sub_zero, ← Real.dist_eq, dist_comm]
    exact (h u hu).2)
  rw [show -u = (σ u-u) + -(σ u) by ring, exp_add, ← mul_assoc, ← mul_assoc b]
  exact ⟨(mul_lt_mul_of_pos_right h₁ (exp_pos _)).trans (lo _),
    (hi _).trans (mul_lt_mul_of_pos_right h₂ (exp_pos _))⟩

variable {s t : ℝ}

lemma window {X : DShell p D} (w : (shellOn p _ s t).Window a b X)
    (hab : a < b) (hε : 0 < ε) :
    ∃ Y, FGOn Y s t ∧ BetweenOn a b Y s t ∧ (shellOn p _ s t).rank Y X < ε := by
  apply sharpen _ w hab hε (fun Y => FGOn Y s t) (fun h k Y => BetweenOn h k Y s t)
  · intro η hη
    have vx : IsShellOn X s t := w.valid
    obtain ⟨c, d, bd⟩ := bounded_iff_bDepth.mp vx.bounded
    obtain ⟨q, hq⟩ := exists_depth_lt p c
    obtain ⟨r, hr⟩ := exists_lt_depth p (max c d)
    have le : q ≤ r := Rat.cast_le.mp ((mul_le_mul_iff_left₀ (logP_pos p)).mp
      (hq.le.trans ((le_max_left ..).trans hr.le)))
    obtain ⟨Y, fg, _, hy⟩ := ShellFacts.approx_fg vx le
      (bd.mono hq.le ((le_max_right ..).trans hr.le)) η hη
    exact ⟨Y, fg, fg.isShellOn, hy⟩
  · intro c d h
    obtain ⟨q, hq, bd⟩ := step_depth p s t h
    let Y : DShell p D := fun u => qshift (q u) (std p _)
    have by' : BetweenOn c d Y s t := fun u hu =>
      ⟨shift_le_qshift (bd u hu).2.le, qshift_le_shift (bd u hu).1.le⟩
    have fg : FGOn Y s t := ⟨hq.map (fun r => qshift r (std p _)),
      fun _ hu => (by' hu).isLat, fun _ _ => fg_qshift fg_std _⟩
    exact ⟨Y, fg, by', by'.window fg.isShellOn⟩
  · intro y l r c d fy fl fr bl br hd
    exact ⟨(fy.sup fl).inf fr, fun _ hu =>
      ⟨le_inf (le_sup_of_le_right (bl hu).1) ((br.mono le_rfl hd) hu).1,
        inf_le_of_right_le (br hu).2⟩⟩

omit [Finite D] [PPower p D] in
lemma ae_continuous {X : DShell p D} (bX : BetweenOn a b X s t)
    (h : ∀ᵐ u ∂volume.restrict (Ioc s t),
      Tendsto (fun v => (fiber p _).rank (X v) (X u)) (𝓝[Ioc s t] u) (𝓝 0)) :
    IsShellOn X s t := by
  choose σ hσ hs using fun n : ℕ => sample s t (pow_pos (half_pos zero_lt_one) n)
  refine ⟨⟨a, b, bX⟩, fun n u => X (σ n u), fun n => (hσ n).map X,
    fun n u hu => (bX (hs n u hu).1).isLat, ?_⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with u hc hu
  suffices Tendsto (fun n => σ n u) atTop (𝓝[Ioc s t] u) from hc.comp this
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => (hs n u hu).1)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm ..).trans_le (hs n u hu).2.le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end OAI.NumberTheory.Langlands.Digit.BoundedModel
