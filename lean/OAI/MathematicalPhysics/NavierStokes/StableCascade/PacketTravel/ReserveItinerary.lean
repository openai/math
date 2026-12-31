module

public import OAI.Analysis.AsymptoticField.Trajectory.Stability
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ManeuversOfGapAndReserveReturns
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixCD


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketTravel

open Analysis.AsymptoticField StableCascade Guard Guard.Keel Set Metric
open scoped FastCol


section

open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] [Params] [Guard.Keel]

/-- A sharp forward multiplier, with some finite stability on
subintervals in either time direction. -/
structure Gain (x : CCurve AsymptoticVector3) (a b : 𝓡) (g : ℝ) : Prop where
  time : a ≤ b
  nonneg : 0 ≤ g
  stable : ∃ M, 1 ≤ M ∧ x.Calm (uIcc a b) (Guard.micro 290) v M
  factor : x.Factor a b (Guard.micro 290) v g

section

variable {a b : 𝓡} {g : ℝ}

theorem Gain.append {x c g'} (h : Gain x a b g) (k : Gain x b c g') :
    Gain x a c (g * g') where
  time := h.time.trans k.time
  nonneg := mul_nonneg h.nonneg k.nonneg
  stable := by
    obtain ⟨M, m, hM⟩ := h.stable
    obtain ⟨N, n, hN⟩ := k.stable
    exact ⟨_, one_le_mul_of_one_le_of_one_le m n, hM.append hN m n⟩
  factor := h.factor.trans k.factor (mem_uIcc_of_le h.time k.time) k.nonneg

/-- Convert a sharp forward multiplier to an amount bill. -/
theorem Gain.bill {p : CTrail} (h : Gain p.x a b g)
    (P : p.Along (Icc a b) (Guard.micro 290) v) {cost : 𝓡}
    (pos : 0 < cost) (room : g < ‖cost‖) :
    p.amount b - p.amount a ≤ clog cost := by
  obtain ⟨_, _, calm⟩ := h.stable
  rw [← uIcc_of_le h.time] at P
  exact P.cost calm h.factor pos room

end

/-- With a given end of the track, shadow backward, and also get
a forward multiplier. -/
def Shuttle (a b : 𝓡) (p q : AsymptoticVector3) (g : ℝ) : Prop :=
  ∀ ⦃x : CCurve AsymptoticVector3⦄, x.Tracks (Icc a b) (Guard.micro 290) v →
    ∀ ⦃ε δ⦄, Guard.micro 290 ≤ ε → ε ≤ Guard.micro 286 →
      Guard.large 282 * ε ≤ δ →
      ‖x b - q‖ ≤ ε → ‖x a - p‖ ≤ δ ∧ Gain x a b g

private abbrev budget := Guard.large 282

variable [FarApart]

private theorem shuttle_of_guide
    {a b : 𝓡} {u : Guard.Wind} {z : 𝓡 → AsymptoticVector3} {g : ℝ}
    (high : 1 ≤ g) (time : a ≤ b) (span : ‖b - a‖ ≤ 1)
    (veh : CVehicle (Icc a b) v (Guard.large 275))
    (guide : CTraj u z (Icc a b))
    (close : ∀ t ∈ Icc a b, VGap v u (Guard.micro 290) t (z t))
    (fwd : LinStable (clin u z) a b budget)
    (rev : LinStable (clin u z) b a budget)
    (sharp : ∀ y, ‖cflow (clin u z) a b y‖ ≤ g * ‖y‖) :
    Shuttle a b (z a) (z b) g := by
  intro x hx ε δ lo hi pay meet
  rw [← uIcc_of_le time] at veh guide close hx
  have big : 1 ≤ budget := by tfast
  have small : Guard.large 275 * budget ^ 2 * ε < 1 :=
    (mul_le_mul_of_nonneg_left hi (by tfast)).trans_lt (by tfast)
  have fee : Guard.large 275 * budget ^ 3 * ε ≤ g := by
    apply le_trans _ high
    exact (mul_le_mul_of_nonneg_left hi (by tfast)).trans (by tfast)
  have s := veh.shadow guide fwd rev (fun _ ht => (close _ ht).symm.weaken lo)
    span (by tfast) big small .rfl (hx.weaken lo) right_mem_uIcc meet
  have factor := s.factor left_mem_uIcc right_mem_uIcc fee sharp
  exact ⟨(s.near _ left_mem_uIcc).trans pay, time, zero_le_one.trans high,
    ⟨_, big, s.calm.weaken lo le_rfl⟩, factor.weaken lo le_rfl⟩

open Filter Return
open scoped Topology

section
omit [Guard.Keel] [Params] [FarApart]

private theorem jac_lip {f : AsymptoticVector3 → AsymptoticVector3} {x k} (hk : 0 ≤ k)
    (bound : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ k * ‖y - x‖) :
    ‖jacobianWithin univ f x‖ ≤ k := by
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  rw [jacobianWithin_mulVec, dirDerivWithin_univ]
  apply (ContinuousLinearMap.le_opNorm ..).trans
  rw [norm_asymptoticUnitVec, mul_one]
  exact norm_fderiv_le_of_lip' 𝓡 hk bound

end

/-- To compare backward on a chart with sharp gain, check only:
the rate is affordable, Lucid applies on that actual path,
with label interior and two endpoint formulas/bounds. -/
private theorem shuttle [Guard.Seaworthy]
    {a b L A u F} (ride : Rides (Icc a b) L A u F)
    (early : 0 ≤ a) (time : a ≤ b) (late : b ≤ 1)
    (pos : 0 < A) (more : A ^ 7 ≤ budget)
    (openL : IsOpen L) {x} (hx : x ∈ L)
    (close : ∀ t ∈ Icc a b, VGap v u (Guard.micro 290) t (F t x))
    (k : ℝ) (hk : 0 ≤ k)
    (start : ∀ y ∈ L, ‖F a y - F a x‖ ≤ k * ‖y - x‖)
    (z : AsymptoticVector3) (r : 𝓡)
    (finish : ∀ y ∈ L, F b y = z + r • y)
    (det : A⁻¹ ≤ ‖r‖ ^ 3)
    {g : ℝ} (high : 1 ≤ g) (fee : ‖r‖ * ((‖r‖ ^ 3)⁻¹ * k ^ 2) ≤ g) :
    Shuttle a b (F a x) (F b x) g := by
  have ha := left_mem_Icc.mpr time
  have hb := right_mem_Icc.mpr time
  let J t := jacobianWithin univ (F t) x
  have near := openL.mem_nhds hx
  have op : ‖J a‖ ≤ k := jac_lip hk (mem_of_superset near start)
  have e : F b =ᶠ[𝓝 x] (fun y => z + r • y) := mem_of_superset near finish
  have volume (t) (ht : t ∈ Icc a b) : ‖r‖ ^ 3 ≤ ‖(J t).det‖ := by
    unfold J
    rw [ride.preserved pos openL x hx t ht, jacobianWithin_congr e,
      det_jacobianWithin_shift_scale, norm_pow]
  have stable {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      LinStable (clin u (fun t => F t x)) s t budget :=
    (ride.stable pos ordConnected_Icc openL hx hs ht (det.trans (volume _ hs))).weaken more
  refine shuttle_of_guide (z := fun t => F t x)
    high time ?_ (Seaworthy.vehicle.mono ?_) (ride.traj _ hx) close
    (stable ha hb) (stable hb ha) (fun y => ?_)
  · exact (norm_mono (sub_nonneg.mpr time) ((sub_le_self b early).trans late)).trans_eq norm_one
  · exact Icc_subset_Icc ((neg_nonpos.mpr zero_le_one).trans early)
      (late.trans Slot.one_lt_last.le)
  · -- Sharp estimate between endpoints via chart Jacobian.
    have nd := (inv_pos.mpr pos).trans_le det
    have unit := (norm_pos_iff.mp (nd.trans_le (volume a ha))).isUnit
    have path (w) : CTraj (clin u fun t => F t x) (fun t => J t *ᵥ w) (uIcc a b) := by
      simp only [J, jacobianWithin_mulVec, dirDerivWithin_univ, uIcc_of_le time]
      obtain ⟨_, hy, -, chart⟩ := ride.chart pos near
      exact chart.jacobian ordConnected_Icc hy w
    have eq := (stable ha hb).cflow_eq (path ((J a)⁻¹ *ᵥ y))
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec] at eq
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right fee (norm_nonneg _))
    have final : ‖J b‖ ≤ ‖r‖ := by
      unfold J
      rw [jacobianWithin_congr e, jacobianWithin_shift_scale, norm_smul, norm_one, mul_one]
    rw [mul_assoc]
    exact norm_mulVec_le_of_le final
      (norm_mulVec_le_of_le (norm_inv_matrix_bound nd (volume _ ha) op) le_rfl)

end

/-!
## Protected charts through the CW motions

Exact endpoint ledger on each piece;
all other errors are paid by `shuttle`. In particular on through-year
itineraries, the gain (over the coarse exponent 2) is taken entirely
on the diagnostic after Plus.
-/

open TwoRegionControl Transfer Return Return.Baseline

section
variable [Scale] [Params] [Guard.Keel]

abbrev fare := scalePowerNorm (2 - 2 * Ex.ap)

class Stations [Capacity] [Nominal] [Guard.Patch] [Baseline] [Slot.Stress] [Event] : Prop where
  child {x} : x ∈ coveBall →
    Shuttle 0 tEnter (rSide • x) (rSide • x) 1
  arrive {x} : x ∈ reserve →
    Shuttle tEnter tGap (rSide • x) (rSide • x) 1
  dock {x} : x ∈ dockHigh →
    Shuttle tGap Guard.sStart x x 1
  sail {x} : x ∈ sailHigh →
    Shuttle Guard.sEnd tLoad x (pSide - recipient + x) 1
  send {x} : x ∈ Nominal.shore.target →
    Shuttle tLoad tBack (ofSide (Nominal.shore.fromSub x)) (ofSide x) 1
  strip {x : CCurve AsymptoticVector3} : x.Tracks (Icc tLoad tBack) (Guard.micro 290) v →
    Patch.allowed (x tBack) → retained (toSide (x tLoad))
  parent {x} : x ∈ coveBall →
    Shuttle tBack 1 (ofSide (chart.inverse x)) ((Nscl⁻¹ * rSide) • x) fare
  berth {x} : x ∈ coveBall → chart.parent 1 x = (Nscl⁻¹ * rSide) • x
  clear : ∀ t ∈ parentTimes, ∀ x ∈ coveBall, VGap v (combo + regular)
    (Guard.micro 290) t (chart.parent t x)

end

namespace Way

open NominalLaunch

section
variable [Scale] [Params] [FarApart]

omit [FarApart] in
private theorem backs : tLoad ≤ tBack := (watch.load_turn.trans turn_lt_back).le

private theorem wane : Guard.micro 291 ≤ Guard.micro 290 := by tfast

private theorem side_post : ‖rSide‖ ≤ Guard.postRad := by tfast

private theorem side_lit : Guard.loomRad < ‖rSide‖ := by tfast

private theorem unit_fee : ‖rSide‖ * ((‖rSide‖ ^ 3)⁻¹ * ‖rSide‖ ^ 2) ≤ 1 := by tfast

private theorem altitude {x} (hx : ‖toSide x‖ ≤ wi 0.005) : ‖x‖ = ‖rSide‖ := by
  rw [← Assembly.of_to x]
  exact Assembly.norm_of_disk (hx.trans_lt (by tfast))

variable [Capacity] [Nominal] [Slot.Stress] [Event] [Commission]

private abbrev wave := Commission.rule.respond Event.wind Event.anchor
private abbrev exterior := source + regular

section
omit [FarApart]

private theorem pre [Proper] [NominalLaunch.Early] [RegularLink] {t} (ht : t ∈ preTime) :
    exterior t = command wave t := by
  funext x
  rw [exterior, Pi.add_apply, Pi.add_apply, source, Proper.fade_early
    (ht.2.trans Proper.launch.1.le), zero_smul, zero_add,
    RegularLink.command _ (ht.2.trans turn_lt_back.le)]

private theorem protects [NominalLaunch.Early] [Routes]
    [Playback] [Foundation] [Baseline] [BaselineLaw] :
    Protect wave Nominal.shore Event.wind := by
  have p := Playback.plays.protects Foundation.breeze BaselineLaw.diagnoses.cove
  rwa [BaselineLaw.recode] at p
end

private theorem sw [NominalLaunch.Early] [RegularLink] [Foundation] {t x} (ht : t ∈ swTime)
    (hx : ‖x‖ = ‖rSide‖) :
    exterior t x = blown wave Event.wind t x := by
  have d : toSide x ∈ deck := show ‖ofSide (toSide x)‖ = _ by rwa [Assembly.of_to]
  rw [exterior, Pi.add_apply, Pi.add_apply, blown, Foundation.observation _ ht _ d,
    smul_inv_smul₀ (by tfast), Assembly.of_to, RegularLink.command _ ht.2, add_comm]

variable [Guard.Keel] [BufferedCylinder.Day] [Guard.Shell]

omit [Commission] in
private theorem first {t x} (ht : t ∈ Icc 0 tLoad) (hx : ‖x‖ ≤ Guard.postRad) :
    VGap v regular (Guard.micro 290) t x :=
  (Shell.first ⟨ht.1, ht.2.trans Guard.load_lt_dStart.le⟩ hx).weaken wane

omit [Commission] in
private theorem lucid {t x} (ht : t ∈ Icc tLoad tBack) (hx : ‖toSide x‖ ≤ wi 0.005) :
    VGap v exterior (Guard.micro 290) t x :=
  (Shell.lucid ⟨watch.load_pos.le.trans ht.1, ht.2.trans watch.back_one.le⟩
    ((altitude hx).trans_le side_post)
    (Or.inr (Or.inr (by rw [altitude hx]; exact side_lit)))).weaken wane

section
variable [Guard.Seaworthy] [NominalLaunch.Early] [RegularLink]

private theorem ferry {a b U d w F} (h : FerriesOne a b U d w F)
    (ha : 0 ≤ a) (time : a ≤ b) (hb : b ≤ tLoad)
    (eq : ∀ t ∈ Icc a b, command wave t = VJet.ceval (w t))
    {x} (hx : x ∈ U) : Shuttle a b x (d + x) 1 := by
  suffices Shuttle a b (F a x) (F b x) 1 by rwa [h.start hx, h.finish hx] at this
  have ride := h.toRides.switch (w := regular) (by tfast) fun t ht x _ =>
    congrFun ((RegularLink.command _ (ht.2.trans (hb.trans backs))).trans (eq t ht)) x
  refine shuttle ride ha time (hb.trans (backs.trans watch.back_one.le)) (by tfast) (by tfast)
    h.openU hx (fun t ht => ?_) 1 zero_le_one (fun y hy => ?_) d 1 (fun y hy => ?_)
    (by tfast) le_rfl (by simp)
  · exact first ⟨ha.trans ht.1, ht.2.trans hb⟩ ((h.loc ht hx).trans (by tfast))
  · rw [h.start hx, h.start hy, one_mul]
  · rw [h.finish hy, one_smul]

omit [Commission] [NominalLaunch.Early] [RegularLink] in
private theorem still {a b L A F} (ride : Rides (Icc a b) L A regular F)
    (pos : 0 < A) (rate : A ^ 7 ≤ budget) (vol : A⁻¹ ≤ ‖rSide‖ ^ 3)
    (ha : 0 ≤ a) (time : a ≤ b) (hb : b ≤ tLoad)
    (loc : ∀ t ∈ Icc a b, ∀ x ∈ L, ‖F t x‖ ≤ ‖rSide‖)
    (ends : ∀ x ∈ L, F a x = rSide • x ∧ F b x = rSide • x)
    (op : IsOpen L) {x} (hx : x ∈ L) :
    Shuttle a b (rSide • x) (rSide • x) 1 := by
  suffices Shuttle a b (F a x) (F b x) 1 by rwa [(ends x hx).1, (ends x hx).2] at this
  refine shuttle ride ha time (hb.trans (backs.trans watch.back_one.le)) pos rate op hx
    (fun t ht => first ⟨ha.trans ht.1, ht.2.trans hb⟩ ((loc t ht x hx).trans side_post))
    _ (norm_nonneg _) (fun y hy => ?_) 0 rSide (fun y hy => ?_) vol le_rfl unit_fee
  · rw [(ends x hx).1, (ends y hy).1, ← smul_sub, norm_smul]
  · rw [(ends y hy).2, zero_add]

private theorem arriving (p : Protect wave Nominal.shore Event.wind) {x} (hx : x ∈ reserve) :
    Shuttle tEnter tGap (rSide • x) (rSide • x) 1 := by
  obtain ⟨F, h, ends⟩ := p.arrival
  have time := Guard.gap_lt_sStart.le.trans (Guard.sStart_lt_sEnd.le.trans Guard.sEnd_lt_load.le)
  exact still (h.toRides.switch (by tfast) fun t ht y _ =>
    congrFun (RegularLink.command _ (ht.2.trans (time.trans backs))) _)
    (by tfast) (by tfast) (by tfast) enter_pos.le watch.enter_gap.le time
    h.loc ends isOpen_reserve hx

variable [Proper] [Foundation]

private theorem sending (p : Protect wave Nominal.shore Event.wind)
    {x} (hx : x ∈ Nominal.shore.target) :
    Shuttle tLoad tBack (ofSide (Nominal.shore.fromSub x)) (ofSide x) 1 := by
  obtain ⟨F, h, ends⟩ := p.send
  have loc t ht y hy : ‖toSide (F t y)‖ ≤ wi 0.005 :=
    (h.loc t ht y hy).trans (by tfast)
  have pos : 0 < fee 280 := by tfast
  have ride : Rides (Icc tLoad tBack) Nominal.shore.target (fee 280) exterior F := by
    refine (h.pre.switch pos (fun _ ht _ _ => congrFun (pre ht) _)).join
      (h.sw.switch pos (fun t ht z hz => sw ht ?_))
    obtain ⟨y, hy, d⟩ := hz
    have e := altitude (loc t ⟨watch.load_turn.le.trans ht.1, ht.2⟩ y hy)
    exact um_eq e ((mem_closedBall_iff_norm.mp d).trans_lt (by tfast))
  rw [← (ends x hx).1, ← (ends x hx).2]
  refine shuttle ride watch.load_pos.le backs watch.back_one.le pos (by tfast)
    Proper.shore.isOpen_target hx
    (fun t ht => lucid ht (loc t ht x hx))
    _ (norm_nonneg _) (fun y hy => ?_) pSide rSide (fun y hy => (ends y hy).2)
    (by tfast) le_rfl unit_fee
  rw [(ends y hy).1, (ends x hx).1, Assembly.dist_of, Proper.shore.fromSub_norm_sub]

end

variable [Proper]

private theorem strip [NominalLaunch.Early] [RegularLink] [Foundation] [Guard.Patch] [Guard.Shoreline]
    (p : Protect wave Nominal.shore Event.wind)
    {x : CCurve AsymptoticVector3} (hx : x.Tracks (Icc tLoad tBack) (Guard.micro 290) v)
    (k : Patch.allowed (x tBack)) : retained (toSide (x tLoad)) := by
  have follows : followsNear x (Icc tLoad tBack) exterior := by
    intro t ht loc
    exact (um_trans (hx.err t ht) (lucid ht loc).1).trans (by tfast)
  have a : preTime ⊆ Icc tLoad tBack := Icc_subset_Icc_right turn_lt_back.le
  have b : swTime ⊆ Icc tLoad tBack := Icc_subset_Icc_left watch.load_turn.le
  refine p.strip_pre x (hx.toReg.mono a) (fun t ht loc => ?_)
    (p.strip_sw x (hx.toReg.mono b) (fun t ht loc => ?_) ?_)
  · rw [← pre ht]; exact follows _ (a ht) loc
  · rw [← sw ht (altitude loc)]; exact follows _ (b ht) loc
  · obtain ⟨m, n⟩ := Shoreline.thin k
    refine ⟨((norm_plane_le _).trans m).trans (by tfast), ?_⟩
    rw [Shore.flat_last]
    exact n.trans (by tfast)

variable [Baseline] [BaselineLaw] [BufferedCylinder.Dates]

private theorem clear (t) (ht : t ∈ parentTimes) (x) (hx : x ∈ coveBall) :
    VGap v (combo + regular) (Guard.micro 290) t (chart.parent t x) := by
  have lit : Guard.Lit t (chart.parent t x) := by
    refine Or.inr (or_iff_not_imp_left.mpr fun h => ?_)
    rw [BaselineLaw.far t ht ((le_of_not_ge h).trans (BufferedCylinder.Dates.park_lt.le.trans
      Slot.flip_gap.1.le)) x hx]
    exact side_lit
  have c := (Shell.lucid ⟨(watch.load_pos.le.trans backs).trans ht.1, ht.2⟩
    ((BaselineLaw.diagnoses.parent_loc t ht x hx).trans side_post) lit).weaken wane

  have e : source t = combo t := funext fun x => by
    rw [source, Proper.fade_late ht.1, one_smul]
  simpa only [VGap, Pi.add_apply, e] using c

private theorem parent [Guard.Seaworthy]
    (berth : ∀ x ∈ coveBall, chart.parent 1 x = (Nscl⁻¹ * rSide) • x)
    {x} (hx : x ∈ coveBall) :
    Shuttle tBack 1 (ofSide (chart.inverse x)) ((Nscl⁻¹ * rSide) • x) fare := by
  have start (y) : ofSide (chart.inverse y) = chart.parent tBack y := Assembly.of_to _
  rw [start, ← berth x hx]
  refine shuttle BaselineLaw.diagnoses.parent (watch.load_pos.le.trans backs) watch.back_one.le
    le_rfl (by tfast)
    (by tfast) isOpen_coveBall hx (fun t ht => clear t ht x hx)
    (‖rSide‖ * ‖Rc‖⁻¹) (by tfast) (fun y hy => ?_) 0 (Nscl⁻¹ * rSide)
    (fun y hy => by rw [berth y hy, zero_add])
    (by tfast) (by tfast) (by tfast)
  rw [← start, ← start, Assembly.dist_of,
    mul_assoc, ← Proper.shore.norm_s]
  exact mul_le_mul_of_nonneg_left (BaselineLaw.diagnoses.cove.lip hy hx) (norm_nonneg _)

end

theorem step [HarmCol] :
    WStep (FarApart BufferedCylinder.Dates Guard.Seaworthy Guard.Shell Guard.Shoreline Proper
      BaselineLaw Foundation RegularLink Playback PassageWorks GoodPassage) (: Stations) := by
  filter_upwards
  intros

  have d := BaselineLaw.diagnoses
  have active := Playback.plays.adm.active Foundation.breeze Foundation.actuated
  have a := watch.enter_load.le
  have issue (x) (hx : x ∈ coveBall) : chart.child 0 x = rSide • x := by
    have trip := d.child.traj x hx
    rw [childTimes, ← uIcc_of_le enter_pos.le] at trip
    rw [← d.arrival x hx]
    refine (trip.ni.eq_of_deriv_zero (fun t ht => ?_)).symm
    have h := trip.deriv t ht
    rw [uIcc_of_le enter_pos.le] at ht
    rwa [RegularLink.command t ((ht.2.trans a).trans backs), command,
      active.before ht.2, VJet.ceval_zero] at h
  have berth (x) (hx : x ∈ coveBall) : chart.parent 1 x = (Nscl⁻¹ * rSide) • x := by
    rw [d.issue x hx, issue x hx, mul_smul]
  refine {
    child := still d.child (by tfast) (by tfast) (by tfast) le_rfl enter_pos.le a d.child_loc
      (fun y hy => ⟨issue y hy, d.arrival y hy⟩) isOpen_coveBall
    arrive := arriving protects
    dock := ?_
    sail := ferry GoodPassage.sail.high (Guard.sStart_pos.trans Guard.sStart_lt_sEnd).le
      Guard.sEnd_lt_load.le le_rfl (PassageWorks.sail Foundation.breeze Foundation.actuated)
    send := sending protects
    strip := strip protects
    parent := parent berth
    berth := berth _
    clear := clear }
  intro x hx
  simpa only [zero_add] using ferry GoodPassage.dock.high (enter_pos.le.trans watch.enter_gap.le)
    Guard.gap_lt_sStart.le (Guard.sStart_lt_sEnd.le.trans Guard.sEnd_lt_load.le)
    (PassageWorks.dock Foundation.breeze Foundation.actuated) hx

end Way

/-! ## Completing the itineraries -/

open Way

section
variable [Scale]

private theorem cost {x : AsymptoticVector3} {r} (h : clen x ≤ r) : ‖x‖ ≤ ‖r‖ := by
  rw [← norm_clen]
  exact norm_mono (clen_nonneg _) h

private theorem tiny {x : AsymptoticVector3} {r : 𝓡} (h : ‖x‖ < ‖r‖) (pos : 0 ≤ r) :
    clen x ≤ r := by
  rw [← norm_clen] at h
  exact (col_lt pos h).le

variable [Params] [FarApart]

private theorem width_bound {x} (hx : retained x) :
    clen x ≤ (106 / 100) * width 0.82 := by
  obtain ⟨z, hz, d⟩ := hx.second
  have short : ‖x - Pi.single 1 z‖ ≤ wi 0.85 := by
    apply norm_le_triplet
    · simpa using hx.first
    · simpa using d
    · simpa using hx.last.trans (show _ ≤ wi 0.85 by tfast)
  have axis : clen (Pi.single (1 : Fin 3) z) ≤ |z| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [sq_clen, sq_abs, single_dotProduct, Pi.single_eq_same, sq]
  calc
    _ ≤ (2 / 100) * width 0.82 + 1.04 * width 0.82 := by
      rw [← sub_add_cancel x (Pi.single 1 z)]
      exact (clen_add_le ..).trans (add_le_add
        (tiny (short.trans_lt (show _ < ‖(2 / 100) * width 0.82‖ by tfast)) (by tfast))
        (axis.trans hz))
    _ = _ := by ring

private theorem load {x} (small : ‖x‖ ≤ wi 0.82) (thin : ‖x 2‖ ≤ wi 0.92) :
    recipient + rSide • x ∈ sailHigh := by
  constructor
  · rw [add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left small (norm_nonneg _)).trans (by tfast)
  · rw [Pi.add_apply, recipient, Pi.single_eq_of_ne (by decide), zero_add, Pi.smul_apply,
      norm_smul]
    exact (mul_le_mul_of_nonneg_left thin (norm_nonneg _)).trans (by tfast)

private theorem label {y} (h : ‖y - recipient‖ ≤ ‖spanW 0.805‖) :
    ∃ x ∈ reserve, y = rSide • x := by
  have ne : rSide ≠ 0 := by tfast
  refine ⟨rSide⁻¹ • y, mem_closedBall_iff_norm.mpr ?_, by rw [smul_inv_smul₀ ne]⟩
  have e : (Pi.single 0 (width 0.80)) = rSide⁻¹ • recipient := by
    rw [recipient, ← Pi.single_smul', smul_eq_mul, spanW, inv_mul_cancel_left₀ ne]
  rw [e, ← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by tfast)

variable [Guard.Keel]

private theorem hop {a b p q g} (h : Shuttle a b p q g) {x : CCurve AsymptoticVector3}
    (hx : x.Tracks (Icc a b) (Guard.micro 290) v) (e : x b = q) :
    ‖x a - p‖ ≤ Guard.micro 289 ∧ Gain x a b g :=
  h hx le_rfl (by tfast) (by tfast) (by rw [e, sub_self, norm_zero]; tfast)

private theorem three {a b c d p q r s g} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (f : Shuttle a b p q 1) (h : Shuttle b c q r 1) (k : Shuttle c d r s g)
    {x : CCurve AsymptoticVector3} (hx : x.Tracks (Icc a d) (Guard.micro 290) v) (e : x d = s) :
    ‖x a - p‖ ≤ Guard.micro 287 ∧ Gain x a d g := by
  obtain ⟨endpt, k₁⟩ := hop k (hx.mono (Icc_subset_Icc (ab.trans bc) le_rfl)) e
  obtain ⟨mid, k₂⟩ := h (δ := Guard.micro 288) (hx.mono (Icc_subset_Icc ab cd))
    (by tfast) (by tfast) (by tfast) endpt
  obtain ⟨start, k₃⟩ := f (δ := Guard.micro 287) (hx.mono (Icc_subset_Icc le_rfl (bc.trans cd)))
    (by tfast) (by tfast) (by tfast) mid
  exact ⟨start, by simpa only [one_mul] using k₃.append (k₂.append k₁)⟩

variable [Capacity] [Nominal] [Guard.Patch] [Baseline] [Slot.Stress] [Event] [Stations]

private theorem arrival {x : CCurve AsymptoticVector3}
    (hx : x.Tracks (Icc 0 Guard.sStart) (Guard.micro 290) v) (aim : arriveAim (x Guard.sStart)) :
    clen (x 0 - recipient) ≤ spanW 0.815 ∧ Gain x 0 Guard.sStart 1 := by
  have m := aim.trans (mul_le_mul_of_nonneg_right (show _ ≤ (1 : 𝓡) by norm_num) (by tfast))

  have high : x Guard.sStart ∈ dockHigh := aim.trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) (by tfast))
  obtain ⟨y, hy, e⟩ := label ((cost m).trans (by tfast))
  rw [e] at high m
  obtain ⟨pos, g⟩ := three enter_pos.le watch.enter_gap.le Guard.gap_lt_sStart.le
    (Stations.child (reserve_coveBall hy)) (Stations.arrive hy) (Stations.dock high) hx e
  refine ⟨tiny ?_ (by tfast), g⟩
  exact (um_trans (pos.trans (by tfast)) (cost m)).trans_lt (by tfast)

private theorem sailing {x} (small : ‖x‖ ≤ wi 0.82) (thin : ‖x 2‖ ≤ wi 0.92) :
    Shuttle Guard.sEnd tLoad (recipient + rSide • x) (ofSide x) 1 := by
  have h := Stations.sail (load small thin)
  rwa [← add_assoc, sub_add_cancel] at h

private theorem strip {x : CCurve AsymptoticVector3}
    (hx : x.Tracks (Icc Guard.sEnd tBack) (Guard.micro 290) v) (k : Patch.allowed (x tBack)) :
    clen (x Guard.sEnd - recipient) ≤ 0.139 * gift := by
  let y := toSide (x tLoad)
  have hy : retained y := Stations.strip (hx.mono (Icc_subset_Icc Guard.sEnd_lt_load.le le_rfl)) k
  have w := width_bound hy
  have hop₁ := sailing hy.retained_norm hy.last
  have error := (hop hop₁ (hx.mono (Icc_subset_Icc le_rfl backs)) (Assembly.of_to _).symm).1
  rw [← sub_sub] at error
  have add := clen_add_le (x Guard.sEnd - recipient - rSide • y) (rSide • y)
  rw [sub_add_cancel, clen_smul, abs_of_pos (show 0 < rSide by tfast)] at add

  have e := tiny (r := (52 / 1000) * spanW 0.82) (error.trans_lt (by tfast)) (by tfast)
  exact (add.trans (add_le_add e (mul_le_mul_of_nonneg_left w (by tfast)))).trans_eq
    (by unfold gift spanW; ring)

variable [Commission] [BaselineLaw] [Proper]

private theorem year {x : CCurve AsymptoticVector3}
    (hx : x.Tracks (Icc Guard.sEnd 1) (Guard.micro 290) v) (aim : yearAim (x 1)) :
    clen (x Guard.sEnd - subreserve) ≤ spanW 0.84 ∧ Gain x Guard.sEnd 1 fare := by
  obtain ⟨y, hy, e⟩ := label (cost aim)
  have endpt : x 1 = (Nscl⁻¹ * rSide) • y := by
    rw [mul_smul, ← e, inv_smul_smul₀ (by tfast)]
  let z := Nominal.shore.fromSub (chart.inverse y)
  have sh := Proper.shore
  have t := BaselineLaw.diagnoses.cove.mapsTo_target sh hy
  have thin : ‖z 2‖ ≤ wi 0.92 := by
    simp only [z, Shore.fromSub, Pi.add_apply, toSub, Pi.single_eq_of_ne (by decide :
      (2 : Fin 3) ≠ 1), add_zero]
    exact t.2.trans (by tfast)
  obtain ⟨pos, g⟩ := three Guard.sEnd_lt_load.le backs watch.back_one.le
    (sailing (sh.fromSub_norm t).le thin)
    (Stations.send t) (Stations.parent (reserve_coveBall hy)) hx endpt

  have seat : subreserve = recipient + rSide • toSub := by
    rw [toSub, ← Pi.single_smul', smul_eq_mul]
    rfl
  have near : ‖recipient + rSide • z - subreserve‖ ≤ ‖rSide‖ * wi 0.9 := by
    rw [seat, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (sh.fromSub_close t) (norm_nonneg _)
  exact ⟨tiny ((um_trans (pos.trans (by tfast)) near).trans_lt (by tfast)) (by tfast), g⟩

end

theorem itinerary :
    WStep (FarApart Proper Stations BaselineLaw) (: ReserveReturn) := by
  filter_upwards
  intros
  exact {
    arrive := fun hx h => (arrival hx h).1
    arrive_bill := fun hp h => (arrival hp.track h).2.bill hp (by tfast) (by tfast)
    strip := strip
    year := fun hx h => (year hx h).1
    year_bill := fun hp h => (year hp.track h).2.bill hp (by tfast) (by tfast)
  }

end StableCascade.PacketTravel

end

end OAI.MathematicalPhysics.NavierStokes
