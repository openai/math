module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Bay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Silk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyHalfCriterion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Overlapping windows

Windows are centered well inside one turn of the cylinder. Estimates will
hold throughout the region `town` of each center (distance O(1/d)), in
particular on the entire galaxy of any mark near the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Action Action.Adapter RM Years Wave.WStable WGeo Micro Ultra Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise
sb_fix_matrix

section
variable [Request] [Design] [Scene]

lemma length_price : Period.len ≐ M ^ (-1.01 : ℝ) := by
  simp only [len_eq, Yperiod, Yradius]
  price [Real.two_le_pi, Real.pi_le_four]

def Sight (s t : Hy ℝ) := t - s ≲ d⁻¹

variable {s t v : Hy ℝ}

lemma Sight.refl : Sight s s := by simp only [Sight, sub_self]; exact Bound.zero

lemma Sight.symm (h : Sight s t) : Sight t s := by
  unfold Sight
  simpa only [neg_sub] using (show t - s ≲ d⁻¹ from h).neg

lemma Sight.trans (h : Sight s t) (g : Sight t v) : Sight s v := by
  unfold Sight
  simpa only [sub_add_sub_cancel] using Bound.add g h

def town (s : Hy ℝ) : District where
  sees := Sight s
  plus h g := h.trans (Bound.trans g (by price []))

lemma pocket (h : Ev (|t - s| ≤ d⁻¹)) : Sight s t := by unfold Sight; price [h]

abbrev Center (s : Hy ℝ) := Ev (Geo.center s)

lemma Sight.switch (h : Sight s t) : town s = town t := by
  unfold town
  congr 1
  exact funext fun _ => propext ⟨h.symm.trans, h.trans⟩

lemma Sight.tight (h : Sight s t) :
    Ev (|t - s| < d ^ (-2.5 : ℝ)) := by unfold Sight at h; price [h]

lemma street_window {p : Hy ESU} (hp : Street (town s) p) :
    Ev (p ∈ Geo.window s) :=
  (hp.1.and (Sight.tight hp.2)).mono fun h =>
    ⟨(show 0 < ESU.z _ from h.1).le, h.2.le⟩

variable [Sparse]

lemma Sight.cheap (h : Sight s t) {r : ℝ} (hr : r < 0) :
    t - s ≲ M ^ r := by unfold Sight at h; price [h, hr]

lemma in_margin (hs : Center s) (ht : Sight s t) : Ev (|t| < Geo.margin) := by
  have h : t ≲ M ^ (-1.002 : ℝ) := by
    unfold Center Geo.center at hs
    simpa only [sub_add_cancel] using
      (ht.cheap (show (-1.002 : ℝ) < 0 by norm_num)).add (show s ≲ _ by price [hs])
  unfold Geo.margin
  price [h]

lemma unfolded (hs : Center s) (ht : Sight s t) : Ev (fold t = t) := by
  have e := in_margin hs ht
  unfold Geo.margin at e
  have n : Ev (0 < Period.len) := .of_forall Period.len_pos
  have j : Ev (|t| < Period.len / 2) := by price [length_price, e, n]
  exact j.mono fun h => fold_self h

lemma sky_sight (hs : Center s) (h : SameSky s t) :
    Sight s (fold t) := by
  have j := h.symm
  unfold SameSky arc at j
  have x : Sight s (fold (t-s) + s) := by
    simp only [Sight, add_sub_cancel_right]
    price [j]
  have e := unfolded hs x
  simp only [fold_fold_add, sub_add_cancel] at e
  exact (Bound.of_ev_eq (e.mono fun e => congrArg (· - s) e)).trans x

lemma mark_sight [PaneAPI] (hs : Center s) {i : HPane} (h : Galaxy (paneAt s) i) :
    Sight s (mark i) := by
  simpa only [fold_mark] using sky_sight (t := mark i) hs (SameSky.paneAt.trans h)

def Active (s : Hy ℝ) := Ev (|(s : ℝ)| ≤ M ^ (-1.0015 : ℝ))

lemma near_center (hs : Active s) (ht : Sight s t) : Center t := by
  have h : t ≲ M ^ (-1.0015 : ℝ) := by
    unfold Active at hs
    simpa only [sub_add_cancel] using
      (ht.cheap (show (-1.0015 : ℝ) < 0 by norm_num)).add (show s ≲ _ by price [hs])
  unfold Center Geo.center
  price [h]

end

/-! ## Cutting a window -/

open Real

def rise (p : ESU) := smoothTransition p.1

def curtain (w s : ℝ) : ESU → ℝ :=
  rise ∘ ESU.shift (-s+w) - rise ∘ ESU.shift (-s-w)

lemma rise_cm : Cm ESU ∞ rise := ESU.cm_fst.postcomp smoothTransition.contDiff

lemma rise_cost (k : ℕ) : ∃ C, ∀ p, eNorm k rise p ≤ C := by
  have h := rise_cm.of_le (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have j := h.continuous_frNorm ESU.isCylFrame.frame
  obtain ⟨C, hC⟩ := ((SlabLaw.compact_slab (I := Icc 0 1) isCompact_Icc).image j).bddAbove
  refine ⟨max 1 C, fun p => ?_⟩
  rcases lt_or_ge p.1 0 with h | h
  · have e : rise =ᶠ[𝓝 p] (fun _ => 0) :=
      (continuousAt_fst.eventually (gt_mem_nhds h)).mono fun _ h => smoothTransition.zero_of_nonpos h.le
    rw [eNorm, frNorm_congr e, frNorm_const]
    exact le_max_of_le_left (by norm_num)
  rcases lt_or_ge 1 p.1 with g | g
  · have e : rise =ᶠ[𝓝 p] (fun _ => 1) :=
      (continuousAt_fst.eventually (lt_mem_nhds g)).mono fun _ h => smoothTransition.one_of_one_le h.le
    rw [eNorm, frNorm_congr e, frNorm_const, norm_one]
    exact le_max_left ..
  exact le_max_of_le_right (hC ⟨p, ⟨h, g⟩, rfl⟩)

lemma curtain_cm (w s) : Cm ESU ∞ (curtain w s) :=
  (rise_cm.comp (ESU.cd_shift _)).sub (rise_cm.comp (ESU.cd_shift _))

lemma curtain_cost (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w s p, eNorm k (curtain w s) p ≤ C := by
  obtain ⟨C, hC⟩ := rise_cost k
  have h (r : ℝ) : Cm ESU k (rise ∘ ESU.shift r) :=
    (rise_cm.comp (ESU.cd_shift r)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h' r p : eNorm k (rise ∘ ESU.shift r) p ≤ C := (eNorm_shift ..).trans_le (hC _)
  refine ⟨max 0 (C+C), le_max_left .., fun _ _ p => le_max_of_le_right ?_⟩
  exact (ESU.isCylFrame.frame.frNorm_sub (h _ p) (h _ p)).trans (add_le_add (h' ..) (h' ..))

variable {p : ESU} {w s : ℝ}

lemma curtain_one (h : |p.1 - s| ≤ w-1) : curtain w s p = 1 := by
  obtain ⟨_, _⟩ := abs_le.mp h
  change smoothTransition (p.1 + _) - smoothTransition (p.1 + _) = 1
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith),
    sub_zero]

lemma curtain_zero (hw : 0 < w) (h : w+1 < |p.1 - s|) : curtain w s p = 0 := by
  change smoothTransition (p.1 + _) - smoothTransition (p.1 + _) = 0
  rcases lt_abs.mp h with h | h
  · rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith),
        sub_self]

section
variable [Period] (w s : ℝ) (u : Thread)

def turn (p : ESU) : ESU := (fold (p.1 - s) + s, p.2)

def windup : Thread := fun p => curtain w s (turn s p) • u (turn s p)

lemma windup_per : Per (windup w s u) := by
  intro p
  change curtain _ _ (fold (p.1 + Period.len - s) + _, _) • u (fold (p.1 + Period.len - s) + _, _) = _
  rw [add_sub_right_comm, fold_periodic (p.1-s)]
  rfl

variable {w s}

lemma arc_turn (p : ESU) : |(turn s p).1 - s| = arc p.1 s := by simp [turn, arc]

lemma turn_step (s : ℝ) (p : ESU) :
    ∃ n : ℤ, turn s p = ESU.shift (n • Period.len) p := by
  obtain ⟨n, e⟩ := exists_fold (p.1 - s)
  refine ⟨n, Prod.ext ?_ rfl⟩
  change fold _ + s = p.1 + _
  rw [e]
  ring

lemma turn_germ (h : arc p.1 s < Period.len/2) :
    ∃ r, turn s =ᶠ[𝓝 p] ESU.shift r := by
  obtain ⟨n, e⟩ := exists_fold (p.1 - s)
  rw [arc, e] at h
  refine ⟨n • Period.len, ?_⟩
  filter_upwards [((continuousAt_fst.sub_const s).add_const (n • Period.len)).abs.eventually
    (gt_mem_nhds h)] with q hq
  refine Prod.ext ?_ rfl
  change fold _ + s = q.1 + _
  rw [← fold_add_zsmul _ n, fold_self hq]
  ring

lemma windup_far (hw : 0 < w) (h : w+1 < arc p.1 s) :
    windup w s u =ᶠ[𝓝 p] 0 := by
  have hp : |p.1 - p.1| + (w+1) < arc p.1 s := by simpa
  filter_upwards [((continuousAt_const.sub continuousAt_fst).abs.add_const _).eventually
    (gt_mem_nhds hp)] with q hq
  rw [windup, curtain_zero hw ?_, zero_smul]
  · rfl
  rw [arc_turn]
  change |p.1 - q.1| + (w+1) < arc p.1 s at hq
  exact lt_of_add_lt_add_left <| hq.trans_le
    ((arc_triangle _ q.1 _).trans (add_le_add_left (arc_le ..) _))

lemma windup_near (h : |p.1 - s| < w-1) (hle : w-1 ≤ Period.len/2) :
    windup w s u =ᶠ[𝓝 p] u := by
  filter_upwards [(continuousAt_fst.sub_const s).abs.eventually (gt_mem_nhds h)] with q hq
  change |q.1-s| < _ at hq
  rw [windup, turn, fold_self (hq.trans_le hle), sub_add_cancel, curtain_one hq.le, one_smul]

end

lemma windup_cost (k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (w s : ℝ), 0 < w → w+1 < Period.len/2 →
      ∀ (u : Thread) (A : ℝ), 0 ≤ A →
      (∀ q ∈ ESU.half, |q.1-s| ≤ w+1 → CmAt ESU ∞ u q ∧ eNorm k u q ≤ A) →
      ∀ q ∈ ESU.half, CmAt ESU ∞ (windup w s u) q ∧ eNorm k (windup w s u) q ≤ C*A := by
  obtain ⟨B, hB, h⟩ := curtain_cost k
  refine ⟨2^k*B, ?_⟩
  intro _ w s hw hle u A hA hu q hq
  rcases lt_or_ge (w+1) (arc q.1 s) with g | g
  · have e := windup_far u hw g
    refine ⟨cmAt_const.congr_of_eventuallyEq e, ?_⟩
    rw [eNorm, frNorm_congr e, frNorm_zero_fun]; positivity
  have ht := hu (turn s q) hq (by rwa [arc_turn])
  obtain ⟨r, er⟩ := turn_germ (g.trans_lt hle)
  rw [er.self_of_nhds] at ht
  let v : Thread := fun p => curtain w s p • u p
  have e : windup w s u =ᶠ[𝓝 q] v ∘ ESU.shift r := er.fun_comp v
  have c := curtain_cm w s (ESU.shift r q)
  refine ⟨((c.smul ht.1).comp q (ESU.cd_shift r q)).congr_of_eventuallyEq e, ?_⟩
  rw [eNorm, frNorm_congr e]
  exact (eNorm_shift ..).trans_le ((ESU.isCylFrame.frame.frNorm_smul
    (c.of_le (WithTop.coe_le_coe.mpr le_top))
    (ht.1.of_le (WithTop.coe_le_coe.mpr le_top))).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (h ..) (by positivity)) ht.2 frNorm_nonneg (by positivity)))

lemma half_L {u : ℂ → Thread}
    (h : ∀ p ∈ ESU.half, IsLinearMap ℝ (fun c => u c p)) :
    IsLinearMap ℝ (halfExt ∘ u) where
  map_add x y := by
    simp only [Function.comp_apply, ← halfExt_linear.map_add]
    exact halfExt_congr fun _ hp => (h _ hp).map_add x y
  map_smul x y := by
    simp only [Function.comp_apply, ← halfExt_linear.map_smul]
    exact halfExt_congr fun _ hp => (h _ hp).map_smul x y

set_option linter.unusedSectionVars false -- allow background classes in the window arguments

section
open Geo

variable [Request] [Design] [Scene] [Yard] [Lumen]

def width [UIdx] := d ^ (-2 : ℝ)

def trim [UIdx] (s : ℝ) (i : Cal) (c : ℂ) : Thread :=
  halfExt (windup width s (column s i c))

structure Wide [UIdx] : Prop where
  pos : 0 < width
  range : width + 1 < Period.len/2
  span : width + 1 ≤ d ^ (-2.5 : ℝ)

variable [SecMetric] [Stage] [Dial] [Rack]

section
open scoped ComplexConjugate
variable [UIdx] {i : Cal}

lemma trim_germ (w : Wide) (hp : p ∈ ESU.phys) (h : |p.1-s| < width - 1) (i c) :
    trim s i c =ᶠ[𝓝 p] column s i c := by
  filter_upwards [windup_near (column s i c) h (by linarith only [w.range]),
    (ESU.cm_z (k := 0)).continuous.continuousAt.eventually (lt_mem_nhds hp)] with _ e g
  exact (halfExt_half (le_of_lt g)).trans e

lemma turn_window (w : Wide) (hp : p ∈ ESU.half) (h : arc p.1 s ≤ width + 1) :
    turn s p ∈ Geo.window s :=
  ⟨hp, (arc_turn _).trans_le (h.trans w.span)⟩

lemma trim_flip (w : Wide) (h : Focus s i) (c) :
    trim s i.flip c = trim s i (conj c) := by
  refine halfExt_congr fun p hp => ?_
  rcases lt_or_ge (width+1) (arc p.1 s) with g | g
  · rw [(windup_far _ w.pos g).self_of_nhds, (windup_far _ w.pos g).self_of_nhds]
  rw [windup, h.flip c _ (turn_window w hp g)]
  rfl

lemma trim_linear (w : Wide) (h : Focus s i) : IsLinearMap ℝ (trim s i) := by
  refine half_L fun p hp => ?_
  rcases lt_or_ge (width+1) (arc p.1 s) with g | g
  · simp only [(windup_far _ w.pos g).self_of_nhds, Pi.zero_apply]
    exact (0 : ℂ →ₗ[ℝ] Phase).isLinear
  exact (curtain width s (turn s p) • (h.linear _ (turn_window w hp g)).mk').isLinear

lemma trim_dawn [StabilizerAPI] [EdgeAPI] (w : Wide) (h : Focus s i)
    (b : Background pump) (hp : p ∈ ESU.half) (c) :
    Dawn p (pump p) (trim s i c p) := by
  rw [trim, halfExt_half hp]
  rcases lt_or_ge (width+1) (arc p.1 s) with g | g
  · rw [(windup_far _ w.pos g).self_of_nhds]
    exact Dawn.zero ..
  obtain ⟨_, u⟩ := h.variation c
  obtain ⟨_, j, -⟩ := u _ (turn_window w hp g)
  have d := dawn_variation j
  obtain ⟨n, e⟩ := turn_step s p
  have q : Function.Periodic (fun t => pump (t, p.2)) Period.len := fun t => b.per (t, p.2)
  have eq : pump (turn s p) = pump p := (congrArg pump e).trans (q.zsmul n p.1)
  rw [eq] at d
  exact (Dawn.move (n • Period.len) (by simpa only [← e] using d)).smul _

end

variable [StabilizerAPI] [EdgeAPI] [HalfTheory]

lemma trim_cost :
    ∃ C : ℝ, ∀ [UIdx] {s i}, Wide → Focus s i → Background pump → ∀ c,
      Day pump (trim s i c) ∧ ∀ p ∈ ESU.phys,
        eNorm 80 (trim s i c) p ≤ C * (M ^ (-0.02 : ℝ) * ‖c‖) := by
  obtain ⟨C, hC⟩ := windup_cost 80
  refine ⟨C, ?_⟩
  intro _ s i w h b c
  have j := hC width s w.pos w.range (column s i c) (M ^ (-0.02 : ℝ) * ‖c‖)
    (mul_nonneg (Real.rpow_nonneg M_pos.le _) (norm_nonneg _))
    (fun p hp hn => ⟨(h.smooth c p ⟨hp, hn.trans w.span⟩).self_of_nhds,
        frNorm_le_iff.mpr (h.bound c p ⟨hp, hn.trans w.span⟩)⟩)
  refine ⟨⟨halfExt_period (fun _ _ => windup_per ..), cm_halfExt (fun _ hp => (j _ hp).1),
    fun _ hp => trim_dawn w h b hp c⟩, fun p hp => ?_⟩
  refine le_trans (frNorm_congr ?_).le (j p (show 0 ≤ ESU.z p from le_of_lt hp)).2
  filter_upwards [(ESU.cm_z (k := 0)).continuous.continuousAt.eventually (lt_mem_nhds hp)] with _ h
  exact halfExt_half (le_of_lt h)

end

variable [Request] [Design] [Scene] [Sparse]

lemma wide : Ev Wide := by
  have h : Ev (0 < width) := .of_forall (Real.rpow_pos_of_pos d_pos _)
  have n : Ev (0 < Period.len) := .of_forall Period.len_pos
  have j : Ev (width + 1 < Period.len/2) := by unfold width; price [length_price, n]
  have k : Ev (width + 1 ≤ d ^ (-2.5 : ℝ)) := by unfold width; price []
  filter_upwards [h, j, k] with _ h j k
  exact ⟨h, j, k⟩

lemma Sight.width {s t : Hy ℝ} (h : Sight s t) : Ev (|t - s| < width - 1) := by
  unfold Sight at h
  have e : Ev (|t - s| + 1 < Jac.width) := by unfold Jac.width; price [h]
  exact e.mono fun e => lt_sub_iff_add_lt.mpr e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
