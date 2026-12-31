module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsErgoHSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainSpring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Symplectic

/-!
# Reading in the long reversal

Sections: Kick, Billow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Carry common hypotheses through this internal argument

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RM.Wprice

/-!
## Kick: Reading with transients

Kick bookkeeping. Suppose the weak approximation holds with forcing f
and there is a transient s, leaving a small odd part in

    f - Π s

with known response in expanding coordinates.

Then we can apply energy to the odd part of the solution with transient
removed. We also apply it without modification for a general improvement.

We then produce kicks with a glider, relating the reading of a short
packet to its net.
-/

section
namespace Ride
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

open Soft.Energy RM.Energy
open scoped Energy.Bank
variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing]
variable [Kit] [Dial] [Rack] [RackOK] [ModeAPI]
variable [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Stage] [KitCost] [KitBasic] [Harness.Path] [GraphAPI]
variable [Angel] [AngelOK] [Front.EnergyAPI] [KitCross]
variable [Span] [GoodSpan]

section

def correction [UIdx] (f s : Wave) : Wave := oddPart (f - opPi s)

def Late [UIdx] (i : Pane) : Prop :=
  foldTime (mark i) ∉ hearth ∨ i = paneAt tT

def Cash [UIdx] (g : Wave) (p : Dial.V) (z : ℝ) : Prop :=
  calories g ≤ cost ^ 20 * z ∧ ‖token g - p‖ ≤ z / cost ^ 80000

structure Kick (f s : Hy Wave) (p : Hy Dial.V) (z : Hy ℝ) : Prop where
  f_score : Score 0.2 f
  s_score : Score 0.3 s
  f_cost : OBall mist 1 f m
  s_cost : OBall mist 1 s m
  g_cost : OBall mist 1 (correction f s) m
  silent (i : HPane) : Ev (Late i) → Moot (pane i s)
  cash : Ev (Cash (correction f s) p z)

section
variable {f s : Hy Wave} {a : ℝ}

theorem seven (hf : Score a f) : OBall coarse (full 7) f 1 := by
  obtain ⟨u, h, b⟩ := hf.bound
  exact ⟨u, h.mono fun g => g.wmono (full.mono (by norm_num)), b⟩

theorem temp_one (hf : Score a f) : OBall coarse (temp 1) f 1 :=
  otemp hf.bound (by norm_num)

theorem odd_cost (r : ℝ) : Ev (MBd (full r) (full r) oddPart (10 ^ |r|)) :=
  .of_forall (mbd_oddPart_full _)

theorem pi_map (r t : ℝ) (h : r+1 ≤ t) :
    OMB .base (full t) (full r) opPi 1 :=
  KitCost.pi.shift.omb h

theorem correction_cost (hf : Score 0.2 f) (hs : Score 0.3 s) :
    OBall coarse (full 7) (correction f s) 1 := by
  unfold correction
  wprice [odd_cost 7, seven hf, pi_map 7 8 (by norm_num), hs.bound]

theorem correction_temp (hf : Score 0.2 f) (hs : Score 0.3 s) :
    OBall coarse (temp 1) (correction f s) 1 :=
  otemp (correction_cost hf hs) (by norm_num)

theorem correction_full (hf : Full f) (hs : Full s) : Full (correction f s) := by
  unfold correction
  intro r
  wprice [odd_cost r, hf r, pi_map r (r+1) le_rfl, hs (r+1)]
end

section
variable [UIdx]

theorem Cash.add (h : spool.Fits) {f g : Wave} {p r : Dial.V} {z w : ℝ}
    (hf : Fits (temp 1) f) (hg : Fits (temp 1) g) (cf : Cash f p z) (cg : Cash g r w) :
    Cash (f + g) (p+r) (z+w) := by
  refine ⟨by rw [mul_add]; exact (calories_add hf hg).trans (add_le_add cf.1 cg.1), ?_⟩
  have e : token (f+g) = token f + token g := by
    unfold token
    rw [← intervalIntegral.integral_add
      ((continuous_token h hf).intervalIntegrable ..)
      ((continuous_token h hg).intervalIntegrable ..)]
    simp only [pipe, map_add, neg_add]
  rw [e, add_sub_add_comm, add_div]
  exact (norm_add_le ..).trans (add_le_add cf.2 cg.2)

private theorem pocket {ι : Type} (h : spool.Fits) {D : Finset ι}
    {g : ι → Wave} {p : ι → Dial.V} {z : ι → ℝ}
    (hf : ∀ j ∈ D, Fits (temp 1) (g j) ∧ Cash (g j) (p j) (z j)) :
    Cash (∑ j ∈ D, g j) (∑ j ∈ D, p j) (∑ j ∈ D, z j) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [Cash, calories_zero, token, pipe]
  | @insert i D hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact Cash.add h hf.1.1 (.sum fun j hj => (hf.2 j hj).1) hf.1.2 (ih hf.2)
end

section
variable {f g s t : Hy Wave} {p r : Hy Dial.V} {z w : Hy ℝ}

theorem Kick.add (h : Kick f s p z) (k : Kick g t r w) :
    Kick (f+g) (s+t) (p+r) (z+w) := by
  have e : Ev (correction (f+g) (s+t) = correction f s + correction g t) :=
    .of_forall (by intro; rw [correction, map_add, add_sub_add_comm, map_add]; rfl)
  refine ⟨h.f_score.add k.f_score, h.s_score.add k.s_score,
    h.f_cost.add k.f_cost, h.s_cost.add k.s_cost,
    (h.g_cost.add k.g_cost).congr (e.mono fun h => h.symm),
    fun i hi => ((h.silent i hi).add (k.silent i hi)).congr (.of_forall (map_add ..).symm), ?_⟩
  filter_upwards [e, RackOK.fits, (correction_temp h.f_score h.s_score).fits,
    (correction_temp k.f_score k.s_score).fits, h.cash, k.cash] with _ e p fg ff x y
  rw [e]
  exact Cash.add p fg ff x y

theorem Kick.replace (h : Kick f s p z) (ef : Ev (f = g)) (ep : Ev (p = r)) : Kick g s r z := by
  refine ⟨h.f_score.congr ef, h.s_score, h.f_cost.congr ef, h.s_cost,
    h.g_cost.congr (ef.mono fun k => by rw [k]), h.silent, ?_⟩
  filter_upwards [ef, ep, h.cash] with _ x y k using by rwa [← x, ← y]
end

section
variable {D : Hy (Finset ℕ)} {f s : Hy (ℕ → Wave)}

private theorem score_sum {a : ℝ} (hc : Nat.cast (Finset.card D) ≲[coarse] 1)
    (hf : ∀ j : Hy ℕ, Ev (j ∈ D) → Score a (f j)) :
    Score a (∑ j ∈ D, f j) := by
  have hm : Ev (∀ j ∈ D, Musical a (f j)) :=
    ev_forall.mpr fun j => ev_imp.mpr fun h => (hf j h).musical
  refine ⟨hm.mono fun h => .sum h, fun r => ?_, RBall.hsum_card hc (fun j h => (hf j h).bound)⟩
  have hb : Ev (∀ j ∈ D, Fits (full r) (f j)) :=
    ev_forall.mpr fun j => ev_imp.mpr fun h => (hf j h).full r
  exact hb.mono fun h => .sum h

theorem Kick.sum {p : Hy (ℕ → Dial.V)} {z : Hy (ℕ → ℝ)}
    (hc : Nat.cast (Finset.card D) ≲[mist] 1)
    (h : ∀ j : Hy ℕ, Ev (j ∈ D) → Kick (f j) (s j) (p j) (z j)) :
    Kick (∑ j ∈ D, f j) (∑ j ∈ D, s j) (∑ j ∈ D, p j) (∑ j ∈ D, z j) := by
  have e : Ev (correction (∑ j ∈ D, f j) (∑ j ∈ D, s j) =
      ∑ j ∈ D, correction (f j) (s j)) :=
    .of_forall (by intro; simp [correction, map_sum, Finset.sum_sub_distrib])
  have hc' : Nat.cast (Finset.card D) ≲[coarse] 1 := by price [hc]
  refine ⟨score_sum hc' (fun j hj => (h j hj).f_score),
    score_sum hc' (fun j hj => (h j hj).s_score),
    RBall.hsum_card hc (fun j hj => (h j hj).f_cost),
    RBall.hsum_card hc (fun j hj => (h j hj).s_cost), ?_, fun i hi => ?_, ?_⟩
  · have g : OBall mist 1 (∑ j ∈ D, correction (f j) (s j)) m :=
      RBall.hsum_card hc (fun j hj => (h j hj).g_cost)
    exact g.congr (e.mono fun h => h.symm)
  · have g : Moot (∑ j ∈ D, pane i (s j)) := RBall.hsum_card hc' (fun j hj => (h j hj).silent i hi)
    exact g.congr (.of_forall (map_sum ..).symm)
  · have g : Ev (∀ j ∈ D, Fits (temp 1) (correction (f j) (s j)) ∧
        Cash (correction (f j) (s j)) (p j) (z j)) :=
      ev_forall.mpr fun j => ev_imp.mpr fun hj =>
        (correction_temp (h j hj).f_score (h j hj).s_score).fits.and (h j hj).cash
    filter_upwards [e, RackOK.fits, g] with _ e r g
    rw [e]
    exact pocket r g
end

/-! ### Parity and weak hypotheses -/

open Front (X)

variable {y f s : Hy Wave} {p : Hy Dial.V} {z : Hy ℝ}

private theorem X_odd (h : Ev (Fits (full 1) y)) :
    X opPath (oddPart y) ≲[Budget.base] X opPath y := by
  have g : Ev (X opPath (oddPart y) ≤ 2⁻¹ *
      (X opPath y + X opPath (reflectWave .inversion y))) := by
    filter_upwards [h] with _ h
    rw [oddPart, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap, X, Front.Xr_smul,
      norm_inv, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (Front.Xr_sub_le _ _ h
      ((mbd_reflectWave_full ..).maps.ap h)) (by norm_num)
  price [g, (steady_reflect .inversion).bound 1 h]

theorem weak_congr (h : Weak y) (e : Ev (y = f)) : Weak f := by
  intro i t ht hb hn hx
  have eq : Ev (‖pair t y‖ = ‖pair t f‖) := e.mono fun k => by rw [k]
  price [h i t ht hb hn hx, eq]

private theorem weak_odd (h : Weak y) (hy : Full y) : Weak (oddPart y) := by
  intro i t ht hb hn hx
  have g := h.test (t := oddPart t) i (fun r => by wprice [odd_cost r, ht r])
    (by wprice [odd_cost 8, hb]) (near_odd hn) (by price [X_odd (ht 1), hx])
  have e : Ev (‖pair (oddPart t) y‖ = ‖pair t (oddPart y)‖) := by
    filter_upwards [ht.l2, hy.l2] with _ ht hy
    rw [mbd_oddPart.maps.law ht (by rwa [inv_one]), dag_oddPart]
  price [g, e]

private theorem mbd : Ev (MBd 1 1 oddPart 1) := .of_forall mbd_oddPart

private theorem wide_fits (hy : Full y) (i : HPane) :
    Ev (Fits (full 1) (Wide i y)) := by
  have b : OMB .base (full 1) (full 1) (Wide i) 1 :=
    (steady_Wide i).shift.omb (show (1:ℝ)+0 ≤ 1 by norm_num)
  wprice [hy 1, b]

private theorem boot_odd (h : Bootstrap y) (hy : Full y) : Bootstrap (oddPart y) where
  bound i := by
    have e : Ev (X opPath (oddPart (Wide i y)) = X opPath (Wide i (oddPart y))) :=
      .of_forall (by intro; rw [narrow_odd (Wide_narrow _)])
    price [h.bound i, X_odd (wide_fits hy i), e]
  tails i hi := by
    have g : Moot (oddPart (wgt i • pane i y)) := by wprice [h.tails i hi, mbd]
    exact g.congr (.of_forall (by
      intro; rw [LinearMap.map_smul_of_tower, narrow_odd (pane_narrow _)]))

private theorem boot_sub (h : Bootstrap y) (g : Bootstrap f) (hy : Full y) (hf : Full f) :
    Bootstrap (y-f) where
  bound i := by
    have e : Ev (X opPath (Wide i (y-f)) ≤ X opPath (Wide i y) + X opPath (Wide i f)) := by
      filter_upwards [wide_fits hy i, wide_fits hf i] with _ a b
      rw [map_sub]
      exact Front.Xr_sub_le _ _ a b
    price [e, h.bound i, g.bound i]
  tails i hi :=
    ((h.tails i hi).sub (g.tails i hi)).congr (.of_forall (by intro; rw [map_sub, smul_sub]))

theorem wgt_le (i : HPane) : Ev (wgt i ≤ 2) := shawl_le (mark i)

namespace Kick
variable (h : Kick f s p z)
include h

private theorem transient_x : X opPath (oddPart s) ≲[mist] m := by
  have n : OBall mist 1 (opPi (oddPart s)) m := by
    have g : OBall mist 1 (oddPart f - correction f s) m := by
      wprice [mbd, h.f_cost, h.g_cost]
    exact g.congr ((pi_odd h.s_score.full).mono fun e => by
      rw [correction, map_sub, e, sub_sub_cancel])
  have hf := h.s_score.odd.full 1
  have k : Ev (X opPi (oddPart s) ≤ wnorm 1 (oddPart s) + wnorm 1 (opPi (oddPart s))) :=
    hf.mono fun g => by simpa [Front.Xgraph, Front.pathMass] using (Front.Xr_le_graph opPi 1 g)
  wprice [X_equiv 1 hf, k, n, mbd, h.s_cost]

private theorem transient : Bootstrap (oddPart s) where
  bound i := by
    price [h.transient_x, (steady_Wide i).bound 1 (h.s_score.odd.full 1), wgt_le i]
  tails i hi := by
    have g : Moot (wgt i • oddPart (pane i s)) := by
      wprice [mbd, wgt_le i, h.silent i (hi.mono fun g => .inl g)]
    exact g.congr (.of_forall (by intro; rw [narrow_odd (pane_narrow _)]))
end Kick

/-! ### Deductions from energy -/

variable [Needle] [Tuned] [BalanceAPI]

structure Sail (y f : Hy Wave) : Prop where
  score : Score 0.2 y
  boot : Bootstrap y
  equation : Weak (opPi y - f)
  endpoint : Ev (tT = 10 * L ∨ dialRead tT y = 0)

private theorem read (h : Sail y f) :
    Ev (dialRead tT y = spool.discount tT (peak tT y)) := by
  filter_upwards [Tuned.reads, h.score.musical] with _ r h
  exact r _ _ (h.cone.mono (by norm_num))

private theorem end_zero (h : Sail y f) :
    Ev (tT = 10 * L ∨ peak tT y = 0) := by
  filter_upwards [read h, h.endpoint] with _ r h
  rw [r] at h
  refine h.imp_right fun e => ?_
  have g := congrArg (spool.discount (-tT)) e
  rwa [map_zero, ← mul_apply_eq_comp, ← discount_add, neg_add_cancel,
    discount_zero, one_apply_eq_self] at g

namespace Kick
variable (k : Kick f s p z)
include k

private theorem base (h : Sail y f) (t : Hy ℝ) :
    shawl t * wnorm 1 (atTime y t) ≲[mist] m := by
  have c : Ev (0 ≤ calories f ∧ calories f ^ 2 ≤ Period.len * wnorm 1 f ^ 2) := by
    filter_upwards [(temp_one k.f_score).fits] with _ g
    refine ⟨calories_nonneg _, ?_⟩
    rw [calories_eq g 0]
    simpa using integral_slice_sq_le g (a := 0) (le_add_of_nonneg_right Period.len_pos.le) le_rfl
  have b : m + calories f ≲[mist] m := by wprice [k.f_cost, c, length_bounds]
  have d : Driven y f (m + calories f) :=
    ⟨h.score.mono (by norm_num), h.boot, k.f_score.full, seven k.f_score,
      k.f_score.musical.mono (fun g => g.cone.mono (by norm_num)), h.equation,
      by price [c, b], by price [],
      (end_zero h).mono fun g => g.imp_right fun e => by
        rw [e, norm_zero, mul_zero]
        exact add_nonneg m_pos.le (calories_nonneg _)⟩
  wprice [b, (BalanceAPI.bound d).mono fun g => g t]

theorem improve (h : Sail y f) (i : HPane) :
    wgt i * wnorm 1 (pane i y) ≲[mist] m := by
  have b := temp_one h.score
  have fp : Ev (Fits (temp 1) (pane i y)) :=
    b.fits.mono fun g => ((pane_narrow _).temp_maps _).ap g
  obtain ⟨t, ht⟩ := ev_exists.mp (fp.mono fun g => wnorm_sq_le_slice g)
  have e : Ev (wnorm 1 (atTime (pane i y) t) = |paneFn i t| * wnorm 1 (atTime y t)) := by
    filter_upwards [b.fits, h.score.full.l2] with _ g og
    rw [shutter_slice (pane_narrow _).toShutter og, wnorm_rsmul (fits_atTime_one g t)]
  suffices g : wgt i * |paneFn i t| * wnorm 1 (atTime y t) ≲[mist] m by
    wprice [length_bounds, ht, e, g]
  by_cases l : Ev (arc t (mark i) ≤ d ^ (-4 : ℝ))
  · have g : Ev (wgt i ≤ 2 * shawl t) := shawl_drift
      (l.mono fun g => by rwa [arc_comm])
    wprice [g, k.base h t, show Ev (|paneFn i t| ≤ 1) from .of_forall ((pane_narrow _).bound _)]
  · have d : FarArc t (mark i) :=
      farArc_of_bound (show (0 : ℝ) < 1 by norm_num) (by price [l])
    have g := paneFn_tail 0 d
    simp only [iteratedDeriv_zero] at g
    price [g, wgt_le i, slice_bound b t]

private theorem tiny : ‖peak tT s‖ ≺[coarse] 1 := by
  have l := (fits (heart_ext term_mem)).mono fun g => g.norm_L
  have b := temp_one k.s_score
  unfold peak
  wprice [l, b.fits.mono fun g => norm_audible_le g tT,
    slice_moot_pane (t := tT) b (k.silent _ (.of_forall (.inr rfl)))]

/-- Terminal reading for a small residual after a kick. -/
theorem readout (h : Sail y f) (hz : Ev (m ≤ z ∧ z ≤ m * M ^ (-2 : ℝ))) :
    Ev (‖dialRead tT y - p‖ ≤ z / cost ^ 70000) := by
  let u : Hy Wave := oddPart y - oddPart s
  have e : Ev (peak tT u = peak tT y - peak tT s) := by
    filter_upwards [fits (heart_ext term_mem)] with _ g
    unfold peak u
    rw [map_sub, map_sub, audible_odd, audible_odd, L_oddTune g, L_oddTune g]
  have hw : Weak (opPi u - correction f s) := by
    have hf : Full (opPi y) := fun r => by
      wprice [pi_map r (r+1) le_rfl, h.score.full (r+1)]
    refine weak_congr (weak_odd h.equation (hf.sub k.f_score.full)) ?_
    filter_upwards [pi_odd h.score.full, pi_odd k.s_score.full] with _ a b
    rw [correction]
    unfold u
    rw [map_sub, map_sub, a, b, map_sub]
    abel
  have hd : Driven u (correction f s) (cost ^ 20 * z) := by
    refine ⟨(h.score.odd.mono (by norm_num)).sub k.s_score.odd,
      boot_sub (boot_odd h.boot h.score.full) k.transient
        h.score.odd.full k.s_score.odd.full,
      correction_full k.f_score.full k.s_score.full,
      correction_cost k.f_score k.s_score, ?_, hw, by price [hz],
      k.cash.mono (fun c => c.1), ?_⟩
    · have g := pi_musical 0.3 0.4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        k.s_score.full k.s_score.musical
      exact (k.f_score.musical.and g).mono fun c =>
        ((c.1.mono (show (0.2 : ℝ) ≤ 0.4 by norm_num)).sub c.2).odd.cone
    · have b : Ev (shawl tT * ‖peak tT s‖ ≤ cost ^ 20 * z) := by
        price [k.tiny, shawl_le tT, hz]
      filter_upwards [b, e, end_zero h] with _ b e h
      exact h.imp_right fun hy => by rwa [e, hy, zero_sub, norm_neg]
  have eq : Ev (‖dialRead tT y - p‖ = ‖(spool.discount tT (peak tT u) - token (correction f s))
      + (token (correction f s) - p) + spool.discount tT (peak tT s)‖) := by
    filter_upwards [read h, e] with _ r e
    rw [r, e, map_sub]
    congr 1
    abel
  wprice [eq, BalanceAPI.reading hd, k.cash.mono fun c => c.2, k.tiny, hz,
    discount_limit (t := tT) (by price [])]

end Kick
end

/-! ### Reading a short packet -/

variable {t a z : Hy ℝ} {i j : HPane} {y : Hy Wave}

/-- A center during the heart and well before terminal time. -/
structure Port (a : Hy ℝ) (i : HPane) : Prop where
  early : Ev (0 ≤ a ∧ a ≤ tT - L)
  close : Ev (arc a (mark i) ≤ 1)

namespace Port
variable (h : Port a i)
include h

theorem mem : Ev (a ∈ heart') := by
  change Ev (_ ≤ a ∧ a ≤ _)
  price [h.early]

private theorem tight (ht : arc t (mark i) ≲ d ^ (-0.5 : ℝ)) :
    Ev (arc t a ≤ halo ∧ |fold t - a| ≤ halo) := by
  have tr : Ev (arc t a ≤ arc t (mark i) + arc a (mark i)) :=
    .of_forall (by intro; rw [arc_comm a]; exact arc_triangle ..)
  have b : Ev (|fold (t-a)| ≤ halo) := by
    change Ev (arc t a ≤ halo)
    price [tr, ht, h.close]
  have l : Ev (|fold (t-a) + a| < Period.len / 2) := by
    price [b, h.early, length_bounds]
  filter_upwards [b, l] with _ b l
  have g := fold_self l
  rw [fold_fold_add, sub_add_cancel] at g
  exact ⟨b, by rwa [g, add_sub_cancel_right]⟩

theorem native (ht : Ev (t ∈ heart')) (g : Galaxy i (paneAt t)) :
    Ev (|t-a| ≤ halo) := by
  have e : Ev (fold t = t) := heart_fold ht
  price [e, (h.tight (galaxy_paneAt_iff.mp g)).mono fun g => g.2]

private theorem waits (ht : Ev (t ∈ Set.Icc tT (anchor + Period.len))) :
    ¬ Galaxy i (paneAt t) := by
  intro g
  change Ev (_ ≤ t ∧ t ≤ _) at ht
  have b : Ev (L ≤ t - a ∧ t - a ≤ Period.len - L) := by price [ht, h.early]
  have l : Ev (L ≤ arc t a) := b.mono fun g => abs_fold_ge g.1 g.2
  price [l, (h.tight (galaxy_paneAt_iff.mp g)).mono fun g => g.1]

theorem silent (hj : Ev (Late j)) : ¬ Galaxy i j := by
  intro g
  rcases ev_or.mp hj with e|e
  · have b := (h.tight (t := mark j) g.symm).mono fun g => g.2
    have r : Ev (fold (mark j) ∈ hearth) := by
      change Ev (_ ≤ fold (mark j) ∧ fold (mark j) ≤ _)
      price [b, h.early, show Ev (halo ≤ L) from by price []]
    exact ev_not.mp e r
  · have l : Ev (tT ∈ Set.Icc tT (anchor + Period.len)) := by
      change Ev (_ ≤ tT ∧ tT ≤ _)
      price [heart_width]
    apply h.waits l
    unfold Galaxy at g ⊢
    have x : Ev (arc (mark i) (mark j) = arc (mark i) (mark (paneAt tT))) :=
      e.mono fun k => by rw [k]
    price [x, g]
end Port

/-- Clocked measurement. -/
def mic [UIdx] (t : ℝ) : Tune →L[ℝ] Dial.V :=
  spool.discount t ∘L spool.L t ∘L (-Tune.J.restrictScalars ℝ)

theorem mic_apply [UIdx] (t : ℝ) (x : Tune) :
    mic t x = spool.discount t (spool.L t (-Tune.J x)) := rfl

theorem micros (ht : Ev (t ∈ heart')) :
    Ev (‖spool.discount t‖ ≤ 2 ∧ ‖spool.L t‖ ≤ cost) :=
  (discount_limit (by price [ht.mono fun g => g.1])).and
    ((fits ht).mono fun g => g.norm_L)

theorem mic_bound (ht : Ev (t ∈ heart')) :
    Ev (‖mic t‖ ≤ 2 * cost) := by
  filter_upwards [micros ht] with _ h
  have c := cost_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [mic_apply, mul_assoc]
  refine ((spool.discount t).le_of_opNorm_le h.1 _).trans ?_
  have g := (spool.L t).le_of_opNorm_le h.2 (-Tune.J x)
  rw [norm_neg, Tune.norm_J] at g
  exact mul_le_mul_of_nonneg_left g zero_le_two

private theorem controls (ht : Ev (t ∈ heart')) (ha : Ev (a ∈ heart')) :
    Ev (‖spool.discount t - spool.discount a‖ ≤ M ^ (0.99 : ℝ) * |t-a| ∧
      ‖spool.L t - spool.L a‖ ≤ M ^ (0.99 : ℝ) * |t-a|) := by
  have d : Ev (∀ s ∈ heart', ‖deriv spool.discount s‖ ≤ M ^ (0.99 : ℝ)) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have e : Ev (‖deriv spool.discount s‖ = ‖(-sigma) • (spool.discount s * spool.A)‖) :=
      .of_forall (by intro; rw [(discount_deriv _).deriv])
    wprice [e, micros hs, RackOK.fits.mono fun h => h.norm_A]
  have e : Ev (∀ s ∈ heart', ‖deriv spool.L s‖ ≤ M ^ (0.99 : ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => (fits h).mono fun g => g.deriv_L
  filter_upwards [d, e, RackOK.fits, ha, ht] with _ d e g ha ht
  have c : Convex ℝ heart' := convex_Icc ..
  exact ⟨c.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (discount_deriv s).differentiableAt) d ha ht,
    c.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => g.smooth_L.differentiable (by simp) s) e ha ht⟩

private theorem mic_steady (ht : Ev (t ∈ heart')) (ha : Ev (a ∈ heart'))
    (l : Ev (|t-a| ≤ halo)) (x : HTune) :
    Ev (‖mic t x - mic a x‖ ≤ M ^ (0.9 : ℝ) * ‖x‖) := by
  have e : Ev (‖mic t x - mic a x‖ =
      ‖(spool.discount t - spool.discount a) (spool.L t (-Tune.J x)) +
        spool.discount a ((spool.L t - spool.L a) (-Tune.J x))‖) :=
    .of_forall (by
      intro; rw [mic_apply, mic_apply, sub_apply, sub_apply, map_sub, sub_add_sub_cancel])
  wprice [e, l, controls ht ha, micros ht, micros ha,
    show Ev (‖Tune.J x‖ = ‖x‖) from .of_forall (Tune.norm_J x)]

section
variable [UIdx] {f : Wave}

theorem audible_per (y : Wave) :
    Function.Periodic (fun t => audible t y) Period.len := by
  intro t
  ext i
  simp only [audible_apply, hear_apply, ← Mode.atTime_note, atTime_per _ t]

theorem net_eq (h : Fits (temp 1) f) :
    net f = ∫ t in anchor..anchor + Period.len, audible t f := by
  rw [Mode.net_integral _ (h.wmono (temp.one_le zero_le_one))]
  exact (time_integral (audible_per _) (memLp_one_iff_integrable.mp
    (memLp_timeVol (continuous_audible h))) _).symm

open intervalIntegral

private theorem freeze_integral (h : Fits (temp 1) f) (r : spool.Fits) (s c b : ℝ)
    (ht : anchor ≤ tT) (hl : tT ≤ anchor + Period.len)
    (h₁ : ∀ t ∈ Set.Icc anchor tT,
      ‖mic t (audible t f) - mic s (audible t f)‖ ≤ c * wnorm 1 (atTime f t) + b)
    (h₂ : ∀ t ∈ Set.Icc tT (anchor + Period.len),
      ‖mic s (audible t f)‖ ≤ c * wnorm 1 (atTime f t) + b) :
    ‖token f - mic s (net f)‖ ≤ c * calories f + Period.len * b := by
  have hs := continuous_audible h
  have hf : Continuous (fun t => mic t (audible t f)) := continuous_token r h
  have hg : Continuous (fun t => mic s (audible t f)) := (mic s).continuous.comp hs
  have hw := (continuous_wnorm_atTime_one h).const_mul c
  have hb := (hw.add (continuous_const (y := b))).intervalIntegrable (μ := volume)
  change ‖(∫ t in anchor..tT, mic t (audible t f)) - _‖ ≤ _
  rw [net_eq h, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hs.intervalIntegrable ..),
    ← integral_add_adjacent_intervals (hg.intervalIntegrable _ tT) (hg.intervalIntegrable ..),
    ← sub_sub,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  apply (norm_sub_le ..).trans
  refine (add_le_add (norm_integral_le_of_norm_le ht ?_ (hb ..))
    (norm_integral_le_of_norm_le hl ?_ (hb ..))).trans ?_
  · exact .of_forall fun t h => h₁ t ⟨h.1.le, h.2⟩
  · exact .of_forall fun t h => h₂ t ⟨h.1.le, h.2⟩
  · rw [integral_add_adjacent_intervals (hb ..) (hb ..)]
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hw.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      add_sub_cancel_left, smul_eq_mul, calories_eq h anchor]
end

private theorem freeze (ha : Port a i) (hy : OBall coarse (temp 1) y 1) (hn : Near y i)
    {b : Hy ℝ} (hb : 1 ≲[coarse] b) :
    Ev (‖token y - mic a (net y)‖ ≤ M ^ (0.9 : ℝ) * calories y + Period.len * |b|) := by
  have h (t : Hy ℝ) : Ev (‖audible t y‖ ≤ wnorm 1 (atTime y t)) :=
    hy.fits.mono fun g => norm_audible_le g _
  have ma := mic_bound ha.mem
  have h₁ : Ev (∀ t ∈ Set.Icc anchor tT, ‖mic t (audible t y) - mic a (audible t y)‖ ≤
      M ^ (0.9 : ℝ) * wnorm 1 (atTime y t) + |b|) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun p => ?_
    have u : Ev (t ∈ heart') :=
      heart_ext ((p.and term_mem).mono fun g => ⟨g.1.1, g.1.2.trans g.2.2⟩)
    by_cases g : Galaxy i (paneAt t)
    · filter_upwards [mic_steady u ha.mem (ha.native u g) (audible t y), h t] with _ d e
      apply d.trans
      exact (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg M_pos.le _)).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · wprice [mic_bound u, ma, h t, (near_iff_slice hy).mp hn t g, hb]
  have h₂ : Ev (∀ t ∈ Set.Icc tT (anchor + Period.len), ‖mic a (audible t y)‖ ≤
      M ^ (0.9 : ℝ) * wnorm 1 (atTime y t) + |b|) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun p => ?_
    wprice [ma, h t, (near_iff_slice hy).mp hn t (ha.waits p), hb]
  filter_upwards [term_mem, show Ev (tT ≤ anchor + Period.len) from by price [heart_width],
    hy.fits, RackOK.fits, h₁, h₂] with _ t l h r h₁ h₂
  exact freeze_integral h r _ _ _ t.1 l h₁ h₂

/-! ### Single-packet kick -/

variable {x : HTune}

private theorem cash (ha : Port a i) (hy : OBall coarse (temp 1) y 1) (hn : Near y i)
    (hz : Ev (m * M ^ 2 ≤ z))
    (hc : Ev (wnorm 1 y ≤ cost ^ 10 * z))
    (hx : Ev (‖net y - x‖ ≤ z / cost ^ 90000)) :
    Ev (Cash y (mic a x) z) := by
  have b : 1 ≲[coarse] z * m := by price [hz]
  have c : Ev (calories y ≤ cost ^ 20 * z) := by
    price [calories_le_near hy hn b, hc, hz]
  have e : Ev (‖token y - mic a x‖ =
      ‖(token y - mic a (net y)) + mic a (net y - x)‖) :=
    .of_forall (by intro; rw [map_sub, sub_add_sub_cancel])
  exact c.and (by
    wprice [freeze ha hy hn b, e, hx, c, hz, length_bounds, mic_bound ha.mem])

private theorem pi_near (hf : Score 0.3 y) (hn : Near y i) : Near (opPi y) i := by
  have b : OMB coarse (full 1) (full 0) opPi 1 := by
    wprice [pi_map 0 1 (by norm_num)]
  have c : OMB coarse (full 1) 1 opPi 1 := by simpa using b
  exact hn.op_high (a := .F) (r := 1) (s := 8) KitCost.pi_deep c hf.bound
    (by norm_num) (by norm_num)

theorem kick {f s : Hy Wave} {ε : Hy ℝ}
    (ha : Port a i) (hy : Score 0.2 y) (yn : Near y i) (yc : OBall mist 1 y m)
    (hf : Score 0.1 f) (hn : Near f i)
    (hz : Ev (m * M ^ 2 ≤ z ∧ z ≤ m * M ^ (-2 : ℝ)))
    (he : ε ≲[puff] z)
    (close : Ev (wnorm 1 (oddPart (y-f)) ≤ z / cost ^ 100000))
    (size : Ev (‖x‖ ≤ cost ^ 5 * z))
    (prize_ok : Ev (‖oddTune (valve (prize f)) - x‖ ≤ z / cost ^ 100000))
    (g : Glider i ε f s) :
    Kick y s (mic a x) z := by
  have bd := correction_temp hy g.score
  have bd' := correction_temp (hf.mono (by norm_num)) g.score
  have dt := temp_one (hy.sub (hf.mono (by norm_num))).odd
  have b : 1 ≲[coarse] z * m := by price [hz]
  have bc : Ev (wnorm 1 (correction f s) ≤ cost ^ 6 * z) := by
    have e : Ev (‖oddTune (valve (prize f))‖ ≤
        ‖oddTune (valve (prize f)) - x‖ + ‖x‖) :=
      .of_forall (norm_le_norm_sub_add ..)
    unfold correction
    price [e, size, prize_ok, g.pulse, he, hz]
  have eq : Ev (correction y s = correction f s + oddPart (y-f)) :=
    .of_forall (by intro; rw [correction, correction, ← map_add]; congr 1; abel)
  have c : Ev (wnorm 1 (correction y s) ≤ cost ^ 10 * z) := by
    have e := eq.mono (fun h => congrArg (wnorm 1) h)
    wprice [e, oone bd', oone dt, close, bc, hz]
  have n : Ev (‖net (correction y s) - x‖ ≤ z / cost ^ 90000) := by
    have e : Ev (‖net (correction y s) - x‖ =
        ‖(net (oddPart (f-opPi s)) - oddTune (valve (prize f))) +
          (oddTune (valve (prize f)) - x) + net (oddPart (y-f))‖) :=
      eq.mono fun h => by rw [h, map_add, correction, sub_add_sub_cancel, add_sub_right_comm]
    wprice [e, g.gain, prize_ok, he, hz, dt.fits.mono fun h => norm_net_le h,
      calories_le_near dt (near_odd (yn.sub hn)) b, close]
  exact ⟨hy, g.score, yc, g.modest, by wprice [oone bd, c, hz],
    fun _ hi => g.near _ (ha.silent hi),
    cash ha bd (near_odd (yn.sub (pi_near g.score g.near))) (hz.mono fun h => h.1) c n⟩

end Ride
end

/-!
## Billow: Soft measurement theorem

Completion of the soft argument for the long reversal.
Apply the single-packet kick to

* the launch source, calibrated by knob perturbations,
* each rainy day, calibrated by optical readings.

Sum and apply energy. This gives all the conclusions of `WindAPI`,
in particular showing how the angular density can probe the
expanding modes.
-/

section
namespace Billow
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

open Soft.Energy RM.Energy
open scoped Energy.Bank
variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing]
variable [Kit] [Dial] [Rack] [RackOK] [ModeAPI]
variable [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Stage] [KitCost] [KitBasic] [Harness.Path] [GraphAPI]
variable [Angel] [AngelOK] [Front.EnergyAPI] [KitCross]
open Ride WGeo
open scoped Real
variable [Needle] [Tuned] [BalanceAPI] [TangentAPI]
variable [Beacons] [Signal] [Aux] [BeaconsOK] [Balanced] [Relay] [Rosy]
variable [Lumen] [Yard] [Rain] [TangentRain] [RainOK] [PaceOK]
variable [Indicator] [Paint] [Key] [IndicatorOK] [PaintOK] [ReadOK] [Keyed] [Years.Fleet]

section
variable [Span] [GoodSpan] [Voyage] [Shot] [GoodShot]
variable {ψ y f : Hy Wave} {ρ : Hy Dens} {δ : Hy ℝ}

/-! ### Prices -/

section
variable [UIdx]

def radius := m / M

def knob := control.2.1

def probe := control.2.2.1

def axle := Launch.amp control

def allowance (δ : ℝ) : ℝ :=
  ‖axle‖ + rainScale * δ

theorem knob_eq : radius • knob = axle.1 := rfl

end

namespace Rates
open scoped Ultra.Auction
attribute [scoped price_def] allowance radius rainScale

@[scoped price_rule probe 0]
theorem probe_norm : Ev (‖probe‖ ≤ 1) := by
  filter_upwards [GoodShot.course] with _ h
  apply (le_max_left _ ‖control.2.2.2‖).trans
  apply (le_max_right ‖control.2.1‖ _).trans
  exact mem_closedBall_zero_iff.mp h.1.2

@[scoped price_rule axle 0]
theorem axle_norm : Ev (‖axle‖ ≤ radius) := by
  filter_upwards [GoodShot.course] with _ h
  rw [axle, Launch.amp, norm_smul, Real.norm_of_nonneg (div_pos m_pos M_pos).le]
  refine mul_le_of_le_one_right (div_pos m_pos M_pos).le ?_
  apply le_trans _ (mem_closedBall_zero_iff.mp h.1.2)
  exact max_le_max le_rfl ((le_max_left _ _).trans (le_max_right ..))

end Rates

open scoped Rates

structure Price (ρ : Hy Dens) (δ : Hy ℝ) : Prop where
  modest : δ ≐[puff] 1
  pos : Ev (0 < δ)
  hue : Ev (∀ n, |hueOdd ρ n| ≤ cost * δ)

theorem rain_cont (h : Spray ρ) : Ev (Continuous ρ) := by
  suffices g : Ev (∀ n, ContinuousAt ρ n) from g.mono fun k => continuous_iff_continuousAt.mpr k
  refine ev_forall.mpr fun n => ?_
  filter_upwards [(h.jets n 0).cd] with _ t
  have e : (ρ ∘ sph.toSph) ∘ Subtype.val = ρ :=
    funext fun n => congrArg ρ (sph.toSph_incl n)
  rw [← e]
  exact t.continuousAt.comp continuous_subtype_val.continuousAt

theorem price_exists (h : Spray ρ) : ∃ d : Hy ℝ, Price ρ d := by
  have b (n : Hy S2) : ρ n ≲[puff] 1 := by
    have r := (h.jets n 0).bound
    simp only [jnorm_zero] at r
    have e : Ev (‖(ρ ∘ sph.toSph) n.1‖ = |ρ n|) :=
      .of_forall (by intro; change ‖ρ (sph.toSph (sph.incl n))‖ = _; rw [sph.toSph_incl]; rfl)
    price [r, e]
  have ex : Ev (∃ n, ∀ s, |hueOdd ρ s| ≤ |hueOdd ρ n|) :=
    (rain_cont h).mono fun h => by
      obtain ⟨n, _, g⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_hueOdd h).abs.continuousOn
      exact ⟨n, fun s => g (Set.mem_univ s)⟩
  obtain ⟨n, g⟩ := ev_exists.mp ex
  refine ⟨1 + |hueOdd ρ n|, ?_, by price [], ev_forall.mpr fun s => ?_⟩
  · unfold hueOdd
    price [b n, b (-n)]
  · price [g.mono fun h => h s]

theorem allowance_bounds (h : Price ρ δ) :
    Ev (m * M ^ (-0.4 : ℝ) ≤ allowance δ ∧ allowance δ ≤ 2 * radius) := by
  have b : Ev (rainScale * δ ≤ radius) := by price [h.modest]
  have e : Ev (allowance δ ≤ 2 * radius) :=
    (Rates.axle_norm.and b).mono fun k => by rw [two_mul]; exact add_le_add k.1 k.2
  refine Ev.and ?_ e
  price [h.pos, h.modest]

/-! ### Launch -/

theorem parcel : Parcel 0 (m + ‖axle‖) (aux axle) 0 := by
  obtain ⟨s, n, b⟩ := Rosy.aux_dyn axle Rates.axle_norm
  have a : OBall puff (full 0.01) (aux axle) ‖axle‖ := by
    obtain ⟨u, h, g⟩ := b
    exact ⟨u, h.mono fun k => k.wmono (full.mono (by norm_num)), g⟩
  refine ⟨?_, by price [Rates.axle_norm], s, n, .zero, .zero, .zero, .zero, .of_forall (map_zero _),
    fun _ => by simp only [map_zero]; exact .zero, by simp only [sub_zero]; wprice [a]⟩
  change Ev (|fold (mark 0)| ≤ _)
  simp only [mark_zero, fold_zero, abs_zero]
  price []

def tuneLaunch [UIdx] := oddTune (Tune.J (aimMode axle))

theorem port_launch : Ride.Port 0 0 :=
  ⟨by price [], .of_forall (by intro; rw [mark_zero, arc_self]; exact zero_le_one)⟩

theorem launch_target : Ev (mic 0 tuneLaunch = radius • knob) := by
  filter_upwards [fits port_launch.mem, Balanced.ultra] with _ g h
  rw [mic_apply, tuneLaunch, J_oddTune, Tune.J_J, map_neg oddTune, neg_neg,
    L_oddTune g, h, discount_zero, one_apply_eq_self, knob_eq]

theorem mode_valve : Ev (valve (Tune.J (aimMode axle)) = Tune.J (aimMode axle)) := by
  have b : Ev (low ≤ mid ^ (0.1 : ℝ)) := by price []
  filter_upwards [BeaconsOK.low, b] with _ h b
  rw [valve, ← Tune.J_cut, ← h axle, Tune.cut_cut, min_eq_right b]

theorem prize_launch (r : Price ρ δ) :
    Ev (‖oddTune (valve (prize (aux axle))) - tuneLaunch‖ ≤ allowance δ / cost ^ 100000) := by
  let x : Hy Wave := aux axle
  let a : HTune := Tune.J (aimMode axle)
  change Ev (‖oddTune (valve (prize x)) - oddTune a‖ ≤ _)
  obtain ⟨g, n, b⟩ := Rosy.aux_dyn axle Rates.axle_norm
  have t : OBall coarse (temp 1) x 1 := temp_one g
  have d : OBall puff 1 x ‖axle‖ := oone (otemp b le_rfl)
  have u := allowance_bounds r
  have p : Ev (‖prize x - net x‖ ≤ M ^ (0.3 : ℝ) * allowance δ) := by
    wprice [d, calories_le_near t n (show 1 ≲[coarse] m from by price []),
      norm_prize_sub_net t.fits, u, r.pos]
  have c : Ev (‖valve (net x - a)‖ ≤ cost ^ (-1000000 : ℝ) * ‖axle‖) := by
    filter_upwards [Relay.calibration, g.musical] with _ h g
    exact h _ (by unfold Tune.real; rw [← net_cbar, g.real])
  have e : Ev (‖oddTune (valve (prize x)) - oddTune a‖ ≤
      ‖prize x - net x‖ + ‖valve (net x - a)‖) := by
    have mv : Ev (valve a = a) := mode_valve
    filter_upwards [mv] with _ h
    rw [← map_sub]
    refine (norm_oddTune_le _).trans ?_
    calc
      _ = ‖valve (prize x - net x) + valve (net x - a)‖ := by
        rw [← map_add, sub_add_sub_cancel, map_sub, h]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (Tune.norm_cut_le ..) le_rfl)
  price [e, c, p, r.pos]

theorem launch (h : SoftWindAux ψ y f ρ) (r : Price ρ δ) :
    ∃ s : Hy Wave, Kick f s (radius • knob) (allowance δ) := by
  obtain ⟨g, hg⟩ := TangentAPI.parcel
  have u := allowance_bounds r
  refine ⟨_, Kick.replace (kick port_launch h.fin_score h.fin_near h.fin_cost
    parcel.score parcel.near (by price [u]) (by price [u, r.pos]) ?_ ?_ (prize_launch r)
    (hg parcel)) (.of_forall rfl) launch_target⟩
  · obtain ⟨q, v, b⟩ := h.fin_odd
    change OBall _ _ (oddPart (f - aux axle)) (m + M ^ q * ‖axle‖) at b
    wprice [v, b, u, r.pos]
  · have e : Ev (‖tuneLaunch‖ ≤ ‖aimMode axle‖) :=
      .of_forall (fun {_} => (norm_oddTune_le _).trans (Tune.norm_J _).le)
    wprice [e, BeaconsOK.price, r.pos]

/-! ### Daily kick -/

section
variable {j : Hy ℕ}

theorem date_bound (hj : Ev (j ∈ days)) :
    Ev (0 ≤ date j ∧ date j < fullT / 2) := by
  filter_upwards [hj, pulseDay_early] with _ hj h
  unfold date
  refine ⟨by positivity, lt_of_le_of_lt ?_ h⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le) (by positivity)

theorem rain_port (wet : Ev (tT = fullT)) (hj : Ev (j ∈ days)) :
    Ride.Port (date j) (paneAt (date j)) :=
  ⟨by price [wet, date_bound hj], .of_forall (arc_paneAt _)⟩

theorem day_fits :
    Ev (∀ j ∈ days, ‖spool.discount (date j)‖ ≤ 1 ∧ ‖spool.L (date j)‖ ≤ cost) := by
  refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
  have h := date_bound hj
  have l := h.mono fun g => g.1
  have d : Ev (‖spool.discount (date j)‖ ≤ 1) := by price [l, discount_pos_bound l]
  have b : Ev (|date j| ≤ m⁻¹) := by
    unfold fullT at h
    price [h]
  exact d.and ((RackOK.fits.and b).mono fun g => (g.1.point g.2).norm_L)

def tuneRain [UIdx] (ρ : Dens) (j : ℕ) :=
  (-2 * m) • sound (hueOdd ρ) j

theorem prize_rain (wet : Ev (tT = fullT)) (hj : RainDay j ρ) (r : Price ρ δ) :
    Ev (‖oddTune (valve (prize (rain j ρ))) - tuneRain ρ j‖ ≤
      sigma * allowance δ / cost ^ 100000) := by
  have b : Ev (m * M ^ (0.66 : ℝ) ≤ sigma * allowance δ / cost ^ 100000) :=
    by price [allowance_bounds r]
  filter_upwards [b, TangentRain.sprung wet hj, listening, hj.mem, rain_cont hj.spray]
    with _ b g h hj c
  have e : sound (hueOdd ρ) j = oddTune (sound ρ j) := by
    rw [h.sound_hueOdd hj c, oddTune_ap]
  rw [tuneRain, e, neg_mul, neg_smul, sub_neg_eq_add, ← oddTune.map_smul_of_tower, ← map_add]
  exact (norm_oddTune_le _).trans (g.trans b)

theorem rain_kick (wet : Ev (tT = fullT)) (hj : RainDay j ρ) (r : Price ρ δ)
    {s : Hy Wave} (hg : Glider (paneAt (date j)) (m * √M) (rain j ρ) s) :
    Kick (rain j ρ) s (mic (date j) (tuneRain ρ j)) (sigma * allowance δ) := by
  have b := RainOK.day hj
  have u := allowance_bounds r
  refine kick (rain_port wet hj.mem) (b.score.mono (by norm_num)) b.near ?_
    b.score b.near (by price [u]) ?_ ?_ ?_ (prize_rain wet hj r) hg
  · have g : OBall puff 1 (rain j ρ) m := by
      obtain ⟨t, c, d⟩ := b.price
      exact ⟨t, c.mono fun g => g.wmono (full.one_le (by norm_num)), d⟩
    wprice [g]
  · obtain ⟨q, b⟩ := PaceOK.speed
    price [b, r.pos, r.modest]
  · simp only [sub_self, map_zero, wnorm_zero]
    price [u]
  · have x : Ev (‖sound (hueOdd ρ) j‖ ≤ cost ^ 2 * √sigma * (cost * δ)) := by
      filter_upwards [listening, hj.mem, r.hue, r.pos] with _ l k g p
      exact l.sound_norm k (mul_pos cost_pos p).le g
    unfold tuneRain
    wprice [x, r.pos]
end

theorem sum_target :
    Ev ((∑ j ∈ days, mic (date j) (tuneRain ρ j)) =
      (-(2 * rainScale)) • bill (hueOdd ρ)) := by
  filter_upwards [sigma_pos] with _ g
  have e : -(2 * rainScale) * √sigma = -2 * m := by
    unfold rainScale
    field_simp
  rw [bill_formula, smul_smul, e, Finset.smul_sum]
  simp only [tuneRain, map_smul]
  rfl

def force [UIdx] (f : Wave) (ρ : Dens) :=
  f + ∑ j ∈ days, rain j ρ

def aim [UIdx] (ρ : Dens) :=
  radius • knob - (2 * rainScale) • bill (hueOdd ρ)

theorem accumulate (h : SoftWindAux ψ y f ρ) (r : Price ρ δ) :
    ∃ (s : Hy Wave) (z : Hy ℝ), Kick (force f ρ) s (aim ρ) z ∧
      Ev (allowance δ ≤ z ∧ z ≤ cost ^ 2 * allowance δ) := by
  obtain ⟨s, g⟩ := launch h r
  have u := allowance_bounds r
  by_cases wet : Ev (tT = fullT)
  · have c : Nat.cast days.card ≲[mist] 1 := by
      price [listening.mono fun l => l.duration]
    obtain ⟨b, hb⟩ := TangentRain.fresh wet
    obtain ⟨v, hv⟩ := TangentAPI.parcel
    let w : Hy (ℕ → Wave) := fun j => v (paneAt (date j)) (rain j ρ) (b j ρ)
    have k (j : Hy ℕ) (hj : Ev (j ∈ days)) :
        Kick (rain j ρ) (w j) (mic (date j) (tuneRain ρ j)) (sigma * allowance δ) :=
      let d : RainDay j ρ := ⟨hj, h.spray, h.dry⟩
      rain_kick wet d r (hv (hb d))
    have t := Kick.sum
      (f := fun j => rain j ρ) (s := w)
      (p := fun j => mic (date j) (tuneRain ρ j)) (z := fun _ => sigma * allowance δ) c k
    refine ⟨_, _, (g.add t).replace (.of_forall rfl)
      ((sum_target (ρ := ρ)).mono fun e => by rw [e, aim, neg_smul, sub_eq_add_neg]), ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul]
    price [u, listening.mono fun l => l.duration]
  · have d := h.dry (ev_not.mpr wet)
    refine ⟨_, _, g.replace ?_ ?_, by price [u]⟩
    · filter_upwards [d, RainOK.zero] with _ d he
      have e (j) : rain j ρ = 0 := by
        have k : pulse j ρ = 0 := by funext t n; simp [d, pulse]
        rw [rain, k, he]
      simp [force, e]
    · filter_upwards [d] with _ d
      have k : hueOdd ρ = 0 := by funext; simp [hueOdd, d]
      rw [aim, k, bill_zero, smul_zero, sub_zero]

/-! ### Reading formula -/

theorem sail (h : SoftWindAux ψ y f ρ) (hz : Ev (tT = 10 * L ∨ dialRead tT ψ = 0)) :
    Ride.Sail y (force f ρ) where
  score := h.y_score
  boot := h.y_boot
  equation := weak_congr h.equation (.of_forall (by intro; rw [sub_sub]; rfl))
  endpoint := (hz.and h.terminal).mono fun g => by rw [← g.2]; exact g.1

theorem formula (h : SoftWindAux ψ y f ρ) (hz : Ev (tT = 10 * L ∨ dialRead tT ψ = 0))
    (r : Price ρ δ) :
    Ev (‖dialRead tT ψ - aim ρ‖ ≤ allowance δ / cost ^ 60000) := by
  obtain ⟨_, z, k, b⟩ := accumulate h r
  have u := allowance_bounds r
  have g := k.readout (sail h hz) (by price [b, u])
  have e : Ev (‖dialRead tT ψ - aim ρ‖ = ‖dialRead tT y - aim ρ‖) :=
    h.terminal.mono fun k => by rw [k]
  price [b, g, e, u]

theorem hue_price (r : Price ρ δ) : Ev (‖bill (hueOdd ρ)‖ ≤ cost ^ 4 * (cost * δ)) := by
  filter_upwards [listening, day_fits, r.pos, r.hue] with _ l g p k
  exact l.bill_norm g (mul_pos cost_pos p).le k

theorem knob_formula (h : SoftWind ψ y) (hz : Ev (tT = 10 * L ∨ dialRead tT ψ = 0)) :
    Ev (‖radius⁻¹ • dialRead tT ψ - knob‖ < 1) := by
  obtain ⟨f, ρ, h⟩ := h
  obtain ⟨δ, r⟩ := price_exists h.spray
  have e : Ev (‖radius⁻¹ • dialRead tT ψ - knob‖ =
      ‖radius⁻¹ • ((dialRead tT ψ - aim ρ) - (2 * rainScale) • bill (hueOdd ρ))‖) :=
    .of_forall (by
      intro
      rw [aim, sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right,
        smul_sub, inv_smul_smul₀ (show radius ≠ 0 from (div_pos m_pos M_pos).ne')])
  wprice [formula h hz r, hue_price r, allowance_bounds r, r.modest, e]

/-! ### Probing conclusion -/

theorem axis (h : Ev (control.2.2.2 = 0)) :
    Ev (‖axle‖ = ‖radius • knob‖) := by
  filter_upwards [h] with _ h
  have e : axle.2 = 0 := by rw [axle, Launch.amp, Prod.smul_snd, h, Prod.fst_zero, smul_zero]
  rw [Prod.norm_def, e, norm_zero, max_eq_left (norm_nonneg _), knob_eq]

/-- In the slice with extra knobs off, a terminal zero implies
smallness of the knob force, and so better accuracy in the reading. -/
theorem close (h : SoftWindAux ψ y f ρ) (hz : Ev (dialRead tT ψ = 0))
    (ha : Ev (control.2.2.2 = 0)) (r : Price ρ δ) :
    Ev (‖aim ρ‖ ≤ rainScale * δ / cost ^ 50000) := by
  have b : Ev (‖aim ρ‖ ≤ allowance δ / cost ^ 60000) := by
    filter_upwards [formula h (hz.mono fun g => .inr g) r, hz] with _ g k
    rwa [k, zero_sub, norm_neg] at g
  have e : Ev (‖axle‖ = ‖aim ρ + (2 * rainScale) • bill (hueOdd ρ)‖) :=
    (axis ha).mono fun h => by rw [aim, sub_add_cancel, h]
  wprice [b, e, hue_price r, r.pos]

private theorem cap (h : SoftWindAux ψ y f ρ) (hz : Ev (dialRead tT ψ = 0))
    (ht : target = flagship)
    (hc : Ev (control.1 = 1 ∧ control.2.2.2 = 0)) :
    Ev (‖probe + aimKey knob‖ < 1) := by
  have g := h.probe ht hc ((c 70 : ℝ) * 10000)
  change Ev (∀ n, |hueOdd ρ n - scaleReading * shade probe n| ≤ _ * _) at g
  have lo := IndicatorOK.lower
  have r : Price ρ (cost * |scaleReading|) := by
    refine ⟨by price [IndicatorOK.upper, lo], by price [lo], ev_forall.mpr fun n => ?_⟩
    have e : Ev (hueOdd ρ n =
        (hueOdd ρ n - scaleReading * shade probe n) + scaleReading * shade probe n) :=
      .of_forall (sub_add_cancel ..).symm
    price [g.mono fun b => b n, listening.mono fun l => l.small probe n, Rates.probe_norm, e]
  have b : Ev (‖bill (hueOdd ρ) - scaleReading • bill (shade probe)‖ ≤
      cost ^ 4 * (d ^ ((c 70 : ℝ) * 10000) * |scaleReading|)) := by
    filter_upwards [listening, g, rain_cont h.spray, day_fits] with _ l g c q
    rw [← bill_smul, ← l.bill_sub (continuous_hueOdd c) ((l.continuous probe).const_smul _)]
    exact l.bill_norm q (mul_nonneg (Real.rpow_nonneg d_pos.le _) (abs_nonneg _)) g
  have e : Ev (|(2 * rainScale) * scaleReading| * ‖bill (shade (probe + aimKey knob))‖ =
      ‖aim ρ + (2 * rainScale) • (bill (hueOdd ρ) - scaleReading • bill (shade probe))‖) := by
    filter_upwards [Keyed.keys, listening] with _ k l
    have x := l.bill_sub (l.continuous (probe + aimKey knob)) (l.continuous (aimKey knob))
    rw [← shade_sub, add_sub_cancel_right, eq_sub_iff_add_eq] at x
    rw [← x, ← Real.norm_eq_abs, ← norm_smul, smul_add, k, neg_smul, aim, smul_sub, smul_smul,
      sub_add_sub_cancel, sub_eq_add_neg]
    exact norm_sub_rev ..
  wprice [e, b, lo, close h hz (hc.mono fun k => k.2) r,
    listening.mono fun l => l.detect (probe + aimKey knob)]

private theorem start (h : Ev (control.1 = 0)) : Ev (tT = 10 * L) := by
  filter_upwards [GoodShot.course, h] with _ c h
  rw [c.2, duration, h, mul_zero, min_eq_right zero_le_one, zero_mul, add_zero]
end

theorem provide : WindAPI where
  improve h hz i := by
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, r⟩ := price_exists h.spray
    obtain ⟨_, _, k, _⟩ := accumulate h r
    exact k.improve (sail h (hz.mono fun g => .inr g)) i
  short h hc := knob_formula h ((start hc).mono fun g => .inl g)
  knob h hz := by
    filter_upwards [hz, knob_formula h (hz.mono fun g => .inr g)] with _ z g
    rwa [z, smul_zero, zero_sub, norm_neg] at g
  cap h hz ht hc := by
    obtain ⟨_, _, h⟩ := h
    exact cap h hz ht hc

end Billow
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Billow.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
