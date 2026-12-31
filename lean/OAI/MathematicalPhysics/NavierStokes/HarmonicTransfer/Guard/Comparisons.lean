module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Hull
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.MeasuringInverseReturn
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands

/-!
# Comparing the shell and constituent fields

These estimates underlie the trajectory analysis on enclosures,
and comparison between neighboring enclosures. Constants are in
sharp norm.

Also the comparison and inverse-ellipsoid stability needed for the pocket.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Transfer Slot Set Metric Filter BufferedCylinder.Day Keel
open scoped FastCol Topology

/-! ## Shell comparisons -/

section Lemmas
variable [Scale]

section Small

/-- Bounds for error terms: value `A`, spatial derivative `B`. -/
private structure Small (x : AsymptoticVector3)
    (f : AsymptoticVector3 → AsymptoticVector3) (A B : ℝ) : Prop where
  val : ‖f x‖ ≤ A
  diff : DifferentiableAt 𝓡 f x
  der (h) : ‖dirDerivWithin univ h f x‖ ≤ B * ‖h‖

variable {x : AsymptoticVector3} {f g : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ}

private theorem Small.jet {r C} (h : JetBound (closedBall 0 r) f x C)
    (hr : 0 < r) (ha : C ≤ A) (hb : C / r ≤ B) : Small x f A B :=
  ⟨h.norm.trans ha, h.reg.diff, fun _ => (h.dirDerivWithin_ball hr _).norm.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

private theorem Small.unit {C} (h : JetBound (closedBall 0 1) f x C)
    (ha : C ≤ A) : Small x f A A :=
  .jet h zero_lt_one ha (by rwa [div_one])

private theorem Small.mono (h : Small x f A B) {C D} (ha : A ≤ C) (hb : B ≤ D) :
    Small x f C D :=
  ⟨h.val.trans ha, h.diff, fun _ => (h.der _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

private theorem Small.add (h : Small x f A B) (k : Small x g A B) :
    Small x (f + g) A B :=
  ⟨um_add h.val k.val, h.diff.add k.diff,
    fun d => by
      rw [dirDerivWithin_univ, fderiv_add h.diff k.diff,
        add_apply, ← dirDerivWithin_univ, ← dirDerivWithin_univ]
      exact um_add (h.der d) (k.der d)⟩

private theorem Small.congr (h : Small x f A B) (e : g =ᶠ[𝓝 x] f) :
    Small x g A B :=
  ⟨by rw [e.self_of_nhds]; exact h.val, h.diff.congr_of_eventuallyEq e, fun d => by
    rw [dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ]; exact h.der d⟩

end Small

variable [Params] {s : 𝓡} {x : AsymptoticVector3}

variable [Capacity] [Nominal] [Stress] [Event]

section

variable [BufferedCylinder.Day] [Keel] [Fabric]

private theorem gap {w : Wind} {B} (hs : s ∈ life)
    (h : Small x (v s - w s) B B) : VGap v w B s x := by
  have d := (Fabric.jet _ hs x).reg.diff.sub h.diff
  rw [sub_sub_cancel] at d
  exact VGap.of_split (sub_add_cancel (v s) (w s)).symm h.diff d h.val h.der

/-- For a gap with the shell velocity, just price the local formula
minus the comparison field. -/
private theorem by_sum {w : Wind} {B} (hs : s ∈ life) (hx : ‖x‖ < plenty)
    (hl : Lit s x) (hu : Unoccluded s x)
    (h : Small x (plate s + source s + singular s - w s) B B) :
    VGap v w B s x :=
  gap hs (h.congr ((Fabric.formula _ hs _ hx hl hu).sub .rfl))

end

variable [FarApart]

private theorem plate_small [Panoramic] (hs : s ∈ Icc 0 last) (hx : ‖x‖ ≤ postRad) :
    Small x (plate s - regular s) (micro 291) (micro 291) :=
  .jet (Panoramic.plate_jet _ hs _ (by trop [hx])) (by tfast) (by tfast) (by tfast)

variable [BufferedCylinder.Day] [Backing]

private theorem err_small (hs : s ∈ Icc park last) (x) :
    Small x (source s - baseBody s) (micro 291) (micro 291) :=
  .jet (Backing.error _ hs x) (by tfast) (by tfast) (by tfast)

private theorem remote_small (hs : s ∈ life) (hx : loomRad < ‖x‖) :
    Small x (source s) (Real.exp (-8)) (Real.exp (-8)) :=
  .unit (Backing.exterior _ hs _ (by trop [hx])) (by tfast)

variable [Keel] [Fabric]

/-- Within `postRad` and after parking, compare with layer model
(leading term plus ambient). Error: plate minus regular port, plus
source minus leading body. -/
private theorem riding [Parking] [Panoramic] (hs : s ∈ Icc park last)
    (hx : ‖x‖ ≤ postRad) (hu : Unoccluded s x) :
    VGap v (baseBody + Event.ambient) (micro 291) s x := by
  refine by_sum (parked_life hs) (by trop [hx]) (.inr (.inl hs.1)) hu ?_
  refine ((plate_small (parked_positive hs) hx).add (err_small hs x)).congr ?_
  have hr : ‖x‖ < ‖Rc‖ := by trop [hx]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hr), hu.eventually]
    with y hy hl
  simp only [Pi.add_apply, Pi.sub_apply, Backing.ambient s hs y hy hl]
  abel

variable [Commission] [HarmCol] [Echo]

/-- Until `dStart`, or in the remote region, source and pole are zero
or at least small. Compare with plate. -/
private theorem bare (hs : s ∈ life) (hx : x ∈ arena)
    (hl : s ≤ dStart ∨ loomRad < ‖x‖) :
    VGap v plate (Real.exp (-8)) s x := by
  rcases hl with hl | hl
  · have h₁ := hl.trans (show dStart ≤ (1 : 𝓡) by norm_num [dStart])
    refine by_sum hs (arena_plenty hx) (.inl hl) (.inl h₁) ?_
    rw [Backing.early _ hl, singular_early Echo.negative h₁, add_zero, add_zero, sub_self]
    exact Small.unit (JetBound.zero (le_refl 0)) (by tfast)
  · have hr : 1 < ‖x‖ := by trop [hl]
    have hu := unoccluded_remote hs hr
    obtain ⟨_, p⟩ := Backing.extension
    refine by_sum hs (arena_plenty hx) (.inr (.inr hl)) hu ?_
    rw [add_assoc, add_sub_cancel_left]
    exact (remote_small hs hl).add
      ((Small.unit (p.remote _ hs x hr) (by tfast)).congr
        (hu.eventually.mono fun y hy => (p.agrees _ hs y hy).symm))

/-- After parking (excluding the pole neighborhood after issue),
compare with leading body. Outside `postRad` too. Plate controlled
by `Light`, pole by `Backing.extension`. Better derivative error
up to issue. -/
private theorem tail [Parking] [Light] (hs : s ∈ Icc park last)
    (hx : x ∈ arena) (hu : Unoccluded s x) :
    ‖v s x - baseBody s x‖ ≤ scalePowerNorm 0.8 ∧ VGap v baseBody (scalePowerNorm 1.8) s x ∧
      (s ≤ 1 → VGap v baseBody (scalePowerNorm 0.8) s x) := by
  have h := parked_life hs
  have hl : Lit s x := Or.inr (.inl hs.1)
  have p : Small x (plate s + source s - baseBody s) (scalePowerNorm 0.8) (scalePowerNorm 0.8) := by
    rw [add_sub_assoc]
    exact (Small.jet (Light.jet _ h _ hx) (by tfast) (by tfast) (by tfast)).add
      ((err_small hs x).mono (by tfast) (by tfast))
  have g : Small x (v s - baseBody s) (scalePowerNorm 0.8) (scalePowerNorm 1.8) := by
    have pole : Small x (singular s) (scalePowerNorm 0.8) (scalePowerNorm 1.8) := by
      obtain ⟨_, pu⟩ := Backing.extension
      exact (Small.jet (pu.jet _ h x) (by tfast) (by tfast) (by tfast)).congr
        (hu.eventually.mono fun y hu => (pu.agrees s h y hu).symm)
    refine ((p.mono le_rfl (by tfast)).add pole).congr ?_
    rw [sub_add_eq_add_sub]
    exact (Fabric.formula _ h _ (arena_plenty hx) hl hu).sub .rfl
  refine ⟨g.val, gap h (g.mono (by tfast) le_rfl), fun h₁ =>
    by_sum h (arena_plenty hx) hl hu ?_⟩
  rw [singular_early Echo.negative h₁, add_zero]
  exact p

end Lemmas

theorem shell_step [HarmCol] :
    WStep (FarApart Parking Backing Light Echo Panoramic Fabric)
      (Shell : Horizon) := by
  filter_upwards
  intros
  have lucid {s x} (hs : s ∈ Icc 0 1) (hx : ‖x‖ ≤ postRad) (hl : Lit s x) :
      VGap v (source + regular) (micro 291) s x := by
    have hp : s ∈ Icc 0 last := ⟨hs.1, hs.2.trans one_lt_last.le⟩
    refine by_sum (positive_life hp) (by trop [hx]) hl (.inl hs.2) ?_
    rw [singular_early Echo.negative hs.2, add_zero, Pi.add_apply,
      add_comm, add_sub_add_left_eq_sub]
    exact plate_small hp hx
  refine ⟨
    { formula := fun hs hx => Fabric.formula _ hs _ (arena_plenty hx)
      source_regular := fun hs => Backing.reg.holdLeft hs
      lucid := lucid
      first := ?_
      riding := riding
      bare := bare
      vacuum := ?_
      tail := tail }, ⟨?_⟩⟩
  · intro s x hs hx
    have h := hs.2.trans (show dStart ≤ (1 : 𝓡) by norm_num [dStart])
    have g := lucid ⟨hs.1, h⟩ hx (.inl hs.2)
    rwa [VGap, Pi.add_apply, Backing.early _ hs.2, zero_add] at g
  · intro s x hs hx
    have hp : s ∈ Icc park last := ⟨hs.1, hs.2.trans one_lt_last.le⟩
    refine by_sum (parked_life hp) (arena_plenty hx) (.inr (.inl hs.1)) (.inl hs.2) ?_
    rw [singular_early Echo.negative hs.2, add_zero, Pi.add_apply, add_sub_add_left_eq_sub]
    exact err_small hp x
  · intro s x hs hl hx
    have hp : s ∈ Icc 0 last := ⟨hs.1, hs.2.trans one_lt_last.le⟩
    refine by_sum (positive_life hp) (by trop [hx]) (.inr (.inr hl)) (.inl hs.2) ?_
    rw [singular_early Echo.negative hs.2, add_zero, ← sub_add_eq_add_sub]
    exact ((plate_small hp hx).mono (by tfast) (by tfast)).add
      (remote_small (positive_life hp) hl)

/-! ### The neighboring-slot formula -/

section Overlap

variable [Scale] [Params] [FarApart] [BufferedCylinder.Day] {s : 𝓡} {x : AsymptoticVector3}

private def pull (w : Wind) (s : 𝓡) (x : AsymptoticVector3) :=
  Nscl⁻¹ • w (phi s) (outside (phi s) x)

-- Plate error in pulled-back coordinates, also used for the cargo upgrade.
private theorem pull_small [Parking] {w : Wind} {r : ℝ} (hs : s ∈ life) (hx : x ∈ arena) (hr : 1 ≤ r)
    (h : ∀ t ∈ Icc 0 last, ∀ y, ‖y‖ ≤ r →
      JetBound (closedBall 0 r) (w t) y liftError) :
    JetBound (closedBall 0 1) (pull w s) x liftError := by
  have gy := outside_small hs (arena_plenty hx).le
  have j := h _ (parked_positive (phi_parked _ hs)) _ (gy.le.trans hr)
  have k := (j.mono_set (closedBall_subset_closedBall hr)).comp (outside_map zero_le_one _ x)
  exact ((JetBound.const _).smul k).mono (by tfast)

variable [Capacity] [Nominal] [Stress] [Event] [Panoramic]

private theorem pull_plate [Parking] (hs : s ∈ life) (hx : x ∈ arena) :
    JetBound (closedBall 0 1) (pull (plate - regular) s) x liftError :=
  pull_small hs hx (by tfast) Panoramic.plate_jet

variable [Backing] [Commission]

/-- Compare using higher-degree port fields. Write even the formula
for the shell itself with source and regular port in `inbound`; so
just compare the two regular ports at that location via their
common approximation to plate. -/
private theorem cargo_gap [Parking] [Lift] [Keel] [Fabric] (hs : s ∈ life)
    (hx : x ∈ arena) (hl : Lit s x) (hu : Unoccluded s x) :
    VGap v cargo (micro 999) s x := by
  have h : JetBound (closedBall 0 1) (pull (plate - highRegular) s) x liftError :=
    pull_small hs hx (by tfast) Lift.approx
  refine by_sum hs (arena_plenty hx) hl hu ?_
  rw [show plate s + source s + singular s - cargo s =
    pull (plate - highRegular) s - pull (plate - regular) s by
      unfold cargo
      rw [Pi.add_apply, Pi.add_apply,
        show highSingular s = singular s from Lift.singular _ (life_collar hs),
        add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, plate_eq hs]
      funext x
      simp only [pull, inbound, Pi.add_apply, Pi.sub_apply, ← smul_sub]
      rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, sub_sub_sub_cancel_left]]
  exact Small.unit (h.sub (pull_plate hs hx)) (by tfast)

variable [HarmCol] [Echo]

/-- Local error in how this slot is represented by the previous slot's singular input. -/
private theorem emission_error (hs : s ∈ life)
    (hl : s ≤ 0 ∨ ‖rf * Rc‖ < ‖x‖) :
    JetBound (closedBall 0 1) (source s + singular s - VJet.couter (Event.J s)) x liftError := by
  rcases le_or_gt s 0 with h | h
  · rw [Backing.early _ (h.trans dStart_pos.le), singular_early Echo.negative (h.trans zero_le_one),
      Echo.negative _ h,
      show VJet.couter (d := degree) 0 = 0 from funext (VJet.couter_zero degree),
      add_zero, sub_zero]
    exact JetBound.zero (by tfast)
  · exact Panoramic.emission _ ⟨h.le, hs.2⟩ x (by trop [hl.resolve_left h.not_ge])

/-- Compare with the previous slot by pulling back its local
formula; it is available too when we stay out of the bore.
Here `inbound v` includes the Galilean boost. -/
private theorem overlap [Parking] [Keel] [Fabric] (hs : s ∈ life) (hx : x ∈ arena)
    (hl : s ≤ 0 ∨ ‖rf * Rc‖ < ‖x‖) :
    VGap v (inbound v) toll s x := by
  have hp := phi_parked _ hs
  have hlit : Lit s x := hl.imp (fun h => h.trans dStart_pos.le)
    (fun h => Or.inr (by trop [h]))
  have hu : Unoccluded s x := hl.elim (fun h => Or.inl (h.trans zero_le_one))
    (fun h => unoccluded_remote hs (by trop [h]))
  have hpu : Unoccluded (phi s) (outside (phi s) x) := by
    rcases hl with hl | hl
    · exact Or.inl ((phi_mono hl).trans_eq phi_zero)
    · right
      rw [outside, add_sub_cancel_left]
      trop [hl]
  have gy := outside_small hs (arena_plenty hx).le
  have fp := Fabric.formula _ (parked_life hp) _ (gy.trans (by tfast))
    (.inr (.inl hp.1)) hpu
  have c : ContinuousAt (outside (phi s)) x := by unfold outside; fun_prop
  refine by_sum hs (arena_plenty hx) hlit hu ?_
  -- Cancellation of matching fields leaves the plate and emission errors.
  refine (Small.unit ((emission_error hs hl).sub (pull_plate hs hx)) (by tfast)).congr ?_
  rw [plate_eq hs]
  filter_upwards [c.eventually fp] with y hy
  have SI : singular (phi s) (outside (phi s) y) = Nscl • VJet.couter (Event.J s) y := by
    rw [singular, singField, psi_phi, outside, add_sub_cancel_left,
      smul_inv_smul₀ Nscl_pos.ne']
  simp only [Pi.sub_apply, Pi.add_apply, inbound, pull, hy, SI, smul_add, smul_sub,
    inv_smul_smul₀ Nscl_pos.ne']
  abel

end Overlap

theorem neighbors_step [HarmCol] :
    WStep (FarApart Parking Backing Echo Panoramic Fabric Lift)
      (Neighbors : Cargo) := by
  filter_upwards
  intros
  exact ⟨⟨overlap⟩, ⟨cargo_gap⟩⟩

/-! ### Return on the pocket -/

open TwoRegionControl Return
section Pocket

variable [Scale] [Params] [FarApart]

theorem oval_mem {x : AsymptoticVector3} (h : 0 < oval x) : x ∈ ovalLabels := by
  obtain ⟨a, b⟩ := oval_support h
  rw [norm_area_eq] at a
  constructor
  · rw [norm_asymptoticVector3_max]; exact max_le (by trop [a]) (by trop [b])
  · rw [norm_asymptoticVector3_max, plane_last]
    simp only [plane, Pi.sub_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), sub_zero]
    trop [a]

/-- Stability on the pocket leg. Propagate the endpoint determinant cost. -/
private theorem stable_landfall {l v F x} (p : Landfall l v F)
    (hx : x ∈ ovalLabels) {s t} (hs : s ∈ pocketTimes) (ht : t ∈ pocketTimes) :
    LinStable (clin v (fun u => F u x)) s t (large 270) := by
  have ho : IsOpen ovalLabels := Collect.Trip.labels_open .pocket
  have e : F switchTime =ᶠ[𝓝 x] (fun y => center switchTime + rStar • y) :=
    (ho.eventually_mem hx).mono p.endpt
  refine (p.rides.stable (Real.exp_pos _) ordConnected_Icc ho hx hs ht ?_).weaken
    (by tfast)
  rw [p.rides.preserved (Real.exp_pos _) ho x hx _ hs,
    jacobianWithin_congr e, det_jacobianWithin_shift_scale]
  tfast

private theorem same_graph {l : Shore} (hl : l.Good) {x y}
    (h : OnGraph l x) (hy : ‖y - x‖ ≤ micro 281) :
    OnGraph l y := by
  have d : ‖toSide y - toSide x‖ ≤ (e 193)⁻¹ := by
    rw [toSide, toSide, ← smul_sub, sub_sub_sub_cancel_right]
    trop [hy]
  have v := (norm_le_pi_norm _ 2).trans d
  exact ⟨um_transfer h.1 d (by tfast), um_trans v (um_trans' h.2 ((hl.lip _ _).trans d))⟩

variable [JoinedLayer.Tick] [BufferedCylinder.Day] [BufferedCylinder.Dates]
variable [Capacity] [Nominal] [Stress] [Event] [Proper] [Keel] [Shell]

/-- Those trajectories give stable guides for the shell: here always
lit by the distance or the late time; before issue, so `lucid`
applies. -/
private theorem guide_pocket {l F x} (p : Landfall l (combo + regular) F)
    (hx : x ∈ ovalLabels) :
    Guide v tBack switchTime (combo + regular) (fun s => F s x) := by
  have fb := JoinedLayer.Tick.rt.le.trans JoinedLayer.Tick.tip.le
  have tb := fb.trans (JoinedLayer.Tick.fold.le.trans entry_le_switchTime)
  have pf : park ≤ Slot.flip := BufferedCylinder.Dates.park_lt.le.trans JoinedLayer.Tick.tip.le
  refine ⟨p.rides.traj x hx, stable_landfall p hx ⟨le_rfl, tb⟩ ⟨tb, le_rfl⟩,
    stable_landfall p hx ⟨tb, le_rfl⟩ ⟨le_rfl, tb⟩, fun s hs => ?_⟩
  have lit : Lit s (F s x) := by
    right
    rcases le_total park s with h | h
    · exact Or.inl h
    · right
      rw [p.loc.far s ⟨hs.1, h.trans pf⟩ x hx]
      tfast
  have t : s ∈ Icc 0 1 :=
    ⟨(JoinedLayer.Tick.turn.le.trans JoinedLayer.Tick.back.le).trans hs.1,
      hs.2.trans switchTime_lt_one.le⟩
  have g := (Shell.lucid t ((p.loc.size s hs x hx).trans (by tfast)) lit).symm
  have e : source s = combo s := by
    funext y
    rw [source, Proper.fade_late hs.1, one_smul]
  refine VGap.weaken (ε := micro 291) ?_ (by tfast)
  rw [VGap, Pi.add_apply, e] at g
  exact g

end Pocket

theorem elliptic_step :
    WStep (FarApart JoinedLayer.Tick BufferedCylinder.Dates Proper Shell Reaches)
      (Patch Elliptic : Shoreline) := by
  filter_upwards
  intros
  obtain ⟨F, p⟩ := Reaches.pocket
  let : Patch := ⟨OnGraph Nominal.shore⟩
  refine ⟨inferInstance, ⟨?_⟩, ⟨fun h => h⟩⟩
  intro y hy
  let x := Rc⁻¹ • inside switchTime y
  have hx : x ∈ ovalLabels := oval_mem hy
  refine ⟨_, (fun s => F s x), guide_pocket p hx, ?_,
    (fun s hs => (p.loc.size s hs x hx).trans (by tfast)), fun z hz =>
    ⟨same_graph Proper.shore (p.near x hx) hz, ?_⟩⟩
  · change F switchTime x = _
    rw [p.endpt x hx]
    unfold x inside
    rw [← mul_smul, ← mul_smul, rStar, div_eq_mul_inv, mul_right_comm Rc,
      mul_inv_cancel₀ Rc_pos.ne', one_mul, inv_mul_cancel₀ Nscl_pos.ne', one_smul,
      add_sub_cancel]
  · have h := JoinedLayer.Tick.rt.le.trans JoinedLayer.Tick.tip.le
    have n := p.loc.far _ ⟨le_rfl, h⟩ x hx
    trop [n, hz]

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
