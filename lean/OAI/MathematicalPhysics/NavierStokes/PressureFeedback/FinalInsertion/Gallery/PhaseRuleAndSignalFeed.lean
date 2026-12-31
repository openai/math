module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Leader
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set NonlinearStack Cadence
open Real (exp)
open scoped FastCol

open VR (bill scope)
open Leader (dirs)

variable [Scale] [p : Params]

section

open VR (angular cap lab angular_pos)
open Tracery Filter Topology

section
wvariable Issued Master.Law

lemma axial_jet {z} (size : ‖mk3 0 z‖ ≤ exp (p.B 800)) :
    JetBound {d | ‖d‖ ≤ exp (-p.B 810.2)} (fun y => Stage.reed.phase (mk3 0 y))
      z (exp (p.B 836)) := by
  let W : Set 𝓡 := {d | ‖d‖ ≤ exp (-p.B 810.2)}
  have m : PositiveOrderJetBound W (mk3 0) z Master.window := by
    let L := pair3.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝓡 AsymptoticVector2 𝓡)
    refine PositiveOrderJetBound.of_clm L ?_ ?_
    · simp [Master.window, (Real.exp_pos _).le]
    · intro d hd
      change mk3 0 d ∈ _
      exact ⟨by simp, hd⟩
  exact ((Master.Law.works _ Issued.ready).jet size).comp m
end

section
wvariable Zoned Drawn WindingPlacement.ArcOK Issued LongitudeLaw

lemma lanes_axis {x} (hx : x ∈ lanes) : ∀ᶠ y : AsymptoticVector3 in 𝓝 x,
    Stage.reed.axis (y 2) = screen.axis (screen.lane (x 2)) := by
  obtain ⟨i, h⟩ := mem_iUnion.mp (Zoned.lanes_inner hx).2
  have marker := Drawn.halo (yard_mono (by norm_num) hx.1)
    (WindingPlacement.ArcOK.halo_left _ h)
  filter_upwards [(WindingPlacement.ArcOK.lane_open _).isOpen.mem_nhds h] with y hy
  rw [Issued.reed, marker.2, Drawn.axis]
  exact LongitudeLaw.axis (WindingPlacement.ArcOK.halo_left _ hy)

/-- The actual phase increment along a whole horizontal plane. -/
theorem horizontal {x} (hx : x ∈ lanes) (d : AsymptoticVector3) (hd : d 2 = 0) :
    Stage.reed.phase (x + d) = Stage.reed.phase x + screen.phase x d := by
  funext i
  simp only [Master.Reed.phase, Pi.add_apply, VR.Screen.phase]
  rw [Drawn.freq, hd, add_zero, (lanes_axis hx).self_of_nhds, map_add,
    dotProduct_add, mul_add]
  exact add_right_comm ..
end

section

wvariable HarmonicTransfer.FarApart Issued Drawn Master.Law

/-- Axial part of the phase, even through vertical changes. -/
private theorem axle {x} (hx : x ∈ angle) (i) :
    CJetOffset {d | ‖d‖ ≤ (bill 875)⁻¹} (fun z : 𝓡 => Stage.reed.phase (mk3 0 z) i)
      (x 2) (angular i)⁻¹ := by
  by_cases hi : i = VR.probe
  · subst i
    have f (z : 𝓡) : Stage.reed.phase (mk3 0 z) VR.probe = 0 := by
      have s : Stage.reed.slope VR.probe = fun _ => 0 := rfl
      simp [Master.Reed.phase, s, intervalIntegral_const]
    simp_rw [f]
    exact (CJetOffset.const _).mono (inv_pos.mpr (angular_pos _)).le
  have size : ‖mk3 0 (x 2)‖ ≤ exp (p.B 800) := by
    rw [norm_mk3, norm_zero, max_eq_right (norm_nonneg _)]
    exact (norm_le_pi_norm x 2).trans
      ((Drawn.patch.screen.a_mark.cut _ ((Drawn.angle hx).trans (by norm_num)).ne).trans
        (by tfast))
  refine ((axial_jet size).apply i).toOffset.narrow (by tfast) (by tfast) ?_
  rw [angular, ite_eq_right hi]
  split <;> tfast
end

private abbrev wedge : Set Ang := {v | ∀ i, ‖v i‖ ≤ (angular i)⁻¹}

section
variable [Tracery] {b z : ℝ}

private lemma triple {x : Pt} (hz : 0 < z) {f : Pt → Ang}
    (m : PositiveOrderJetBound (cap screen b z x.2.1) f x wedge) :
    PositiveOrderJetBound (cap screen b z x.2.1) (fun y => (y.1, y.2.1, f y)) x (dirs b z) := by
  let U := cap screen b z x.2.1
  have j : PositiveOrderJetBound U id x U := .id (VR.cap_zero _ _ hz.le) Subset.rfl
  have t : PositiveOrderJetBound U Prod.fst x {v | ‖v‖ ≤ exp (-b)} := j.fst_set fun _ h => h.1
  have y : PositiveOrderJetBound U lab x (WindingPlacement.window (VR.κ 0.981)⁻¹ z⁻¹) :=
    j.clm lab fun _ h => ⟨h.2.1, h.2.2.1⟩
  exact (t.prod (y.prod m)).mono fun _ h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩
end

section

/-- Insert the carrier: offset to phase coordinates. -/
abbrev photo [Stage] : Pt → Pt := watch id

wvariable HarmonicTransfer.FarApart Issued LongitudeLaw Drawn Zoned Master.Law WindingPlacement.ArcOK

open ContinuousLinearMap in
private theorem dial_jet {b} {x : Pt} (hx : x.2.1 ∈ angle) :
    PositiveOrderJetBound (cap screen b (bill 875) x.2.1) photo x (dirs b (bill 875)) := by
  let U := cap screen b (bill 875) x.2.1
  let R (i) := {z : 𝓡 | ‖z‖ ≤ (angular i)⁻¹}
  refine triple (Real.exp_pos _) (PositiveOrderJetBound.pi (R := R) ?_)
  intro i
  have z : PositiveOrderJetBound U (fun y => y.2.1 2) x {d | ‖d‖ ≤ (bill 875)⁻¹} :=
    PositiveOrderJetBound.of_clm ((proj 2).comp lab)
      (norm_zero.trans_le (by tfast)) (fun _ h => h.2.2.1)
  have h : PositiveOrderJetBound U (fun y => y.2.2 i + screen.phase x.2.1 y.2.1 i) x (R i) := by
    let a : Pt →L[𝓡] Ang := (snd ..).comp (snd ..)
    let d := VR.tone screen (screen.lane (x.2.1 2))
    exact PositiveOrderJetBound.of_clm ((proj i).comp (a + d.comp lab))
      (norm_zero.trans_le (inv_pos.mpr (angular_pos _)).le) (fun _ h => h.2.2.2 i)
  -- Horizontal increment absorbed into the angle direction. What remains
  -- is axial and cheap by shrinking (free for Probe).
  refine (h.add ((axle hx i).comp (f := fun y : Pt => y.2.1 2) z).toMap
    (fun _ e _ f => um_add e f)).congr ?_
  have c : Tendsto (fun y : Pt => y.2.1) (𝓝 x) (𝓝 x.2.1) := lab.continuous.continuousAt
  filter_upwards [c.eventually (lanes_axis (Zoned.inset hx))] with y e
  simp only [VR.Screen.phase, Pi.add_apply, Master.Reed.phase, Drawn.freq, e, mk3_two,
    hor_mk3, dotProduct_zero, mul_zero, zero_add]
  rw [add_comm, ← add_assoc]
end

/-! ## From phase fields to signals -/

section
variable [Stage]

lemma photo_slide (x : Pt) (v : Ang) :
    photo (x + (0, 0, v)) = photo x + (0, 0, v) := by
  simp [photo, watch, add_assoc]

lemma photo_cycle (x : Pt) (z) :
    photo (VR.cycle x z) = VR.cycle (photo x) z := by
  simp [photo, watch, VR.cycle, add_assoc]

lemma photo_mem {I Ω} {x} (hx : x ∈ scope I Ω) :
    photo x ∈ scope I Ω := ⟨hx.1, hx.2.1, trivial⟩

wvariable Issued Master.Law

lemma photo_regular : Regular photo :=
  RegularOn.id.fst.prod (RegularOn.id.snd.fst.prod
    (((Master.Law.works _ Issued.ready).reg.comp RegularOn.id.snd.fst (fun _ _ => trivial)).add
     RegularOn.id.snd.snd))
end

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

wvariable LaunchLabels.Address HarmonicTransfer.BufferedCylinder.Day
  Act HarmonicTransfer.Material.Farm Marker

/-- Phase field licensed at vertical inverse width `v`.
In offset coordinates this will give sharp costs overall and extra costs at
the same `v` in the passive gap. -/
structure Feed (I : Set 𝓡) (Ω : Set AsymptoticVector3) (v : ℝ) (f : Pt → E) : Prop where
  vertical : v ∈ Ioc 0 (bill 875)
  op : IsOpen (scope I Ω)
  reg : RegularOn f (scope I Ω)
  period : ∀ x ∈ scope I Ω, ∀ i, f (x + (0, 0, Pi.single i 1)) = f x
  jet : ∃ b A, ∀ x ∈ scope I Ω, JetBound (dirs b v) f x A
  quiet : ∀ t ∈ I, ∀ x ∈ Ω \ angle, ∀ θ η, f (t, x, θ) = f (t, x, η)

namespace Feed
variable {I : Set 𝓡} {Ω : Set AsymptoticVector3} {v : ℝ} {f : Pt → E} (h : Feed I Ω v f)
include h

wvariable Zoned Stage Tracery
variable [ModelVectorSpace E E₀]

private lemma still {b w A} (hw : 0 < w)
    {x} (hx : x ∈ scope I Ω) (off : x.2.1 ∉ angle)
    (j : JetBound (dirs b w) f (photo x) A) :
    JetBound (cap screen b w x.2.1) (watch f) x A := by
  let θ := (photo x).2.2
  have a : 0 ∈ wedge := fun i => norm_zero.trans_le (inv_pos.mpr (angular_pos i)).le
  refine (j.comp (f := fun y : Pt => (y.1, y.2.1, θ)) (triple hw (.const θ a))).congr ?_
  have op := (margin_closed Zoned.angle).isOpen_compl.preimage lab.continuous
  filter_upwards [h.op.mem_nhds hx, op.mem_nhds off] with y hy k
  exact h.quiet _ hy.1 _ ⟨hy.2.1, k⟩ _ _

lemma passive : VR.Rates screen I (Ω \ WindingPlacement.active) v (watch f) := by
  obtain ⟨b, A, j⟩ := h.jet
  refine ⟨b, A, fun x hx => ?_⟩
  have m : x ∈ scope I Ω := ⟨hx.1, hx.2.1.1, trivial⟩
  exact h.still h.vertical.1 m
    (fun a => hx.2.1.2 (.inl (Zoned.a_inner a.2).2)) (j _ (photo_mem m))

wvariable HarmonicTransfer.FarApart Issued LongitudeLaw Drawn Master.Law WindingPlacement.ArcOK

lemma rates : VR.Rates screen I Ω (bill 875) (watch f) := by
  obtain ⟨b, A, j⟩ := h.jet
  refine ⟨b, A, fun x hx => ?_⟩
  have bound := inv_anti₀ h.vertical.1 h.vertical.2
  have m : JetBound (dirs b (bill 875)) f (photo x) A :=
    (j _ (photo_mem hx)).mono_set fun _ k => ⟨k.1, k.2.1, k.2.2.1.trans bound, k.2.2.2⟩
  by_cases a : x.2.1 ∈ angle
  · exact m.comp (dial_jet a)
  · exact h.still (Real.exp_pos _) hx a m

lemma tight : VR.Rates screen I {x | x ∈ Ω ∧ VR.tight screen x} (bill 875) (watch f) :=
  let ⟨b, A, j⟩ := h.rates
  ⟨b, A, fun x hx => j x ⟨hx.1, hx.2.1.1, trivial⟩⟩

lemma signal : VR.Signal screen I Ω (watch f) where
  reg := h.reg.comp (photo_regular.mono (subset_univ _)) (fun _ => photo_mem)
  rates := by
    obtain ⟨b, A, j⟩ := h.rates
    exact ⟨b, A, fun x hx => (j x hx).mono_set fun _ k =>
      ⟨k.1, k.2.1, k.2.2.1.trans (by tfast), k.2.2.2⟩⟩
  quiet _ _ ht hx k _ _ := h.quiet _ ht _ ⟨hx, fun a => (Drawn.angle a).not_ge k.le⟩ _ _
  period x hx i := (congrArg f (photo_slide ..)).trans (h.period _ (photo_mem hx) i)

end Feed

end

/-!
## Width claims

Enough for mint directions. The same label-width
comparison and angular cap apply to station players.
-/

section
open PortEnvironment

lemma labels_cap {z} (hz : width ≤ z)
    {v} (h : v ∈ WindingPlacement.window width⁻¹ z⁻¹) : ‖labels z * v‖ ≤ 1 :=
  (StressInverse.cap_le width_pos hz).mpr
    ⟨(norm_asymptoticVector3 _).trans_le (max_le h.1 (h.2.trans (inv_anti₀ width_pos hz))), h.2⟩

wvariable Location

lemma da_cap {a : Ang} (h : ∀ k, ‖a k‖ ≤ ‖Room.world.da k‖⁻¹) :
    ‖Room.world.da * a‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  have hp := norm_pos_iff.mpr (Location.da_pos k).ne'
  rw [Pi.mul_apply, norm_mul, ← le_div_iff₀' hp, one_div]
  exact h k

variable [Separated p]

lemma dirs_cap {b z x} (h : x ∈ dirs b z) : ‖Room.world.da * x.2.2‖ ≤ 1 := by
  refine da_cap (fun i => (h.2.2.2 i).trans ?_)
  rw [Location.norm_da]
  unfold VR.angular
  by_cases e : i = VR.last
  · subst i
    rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left le_rfl]; tfast
  rw [ite_eq_right e]
  split <;> split <;> tfast

wvariable GridOK

lemma dirs_floor : dirs Room.world.bt (VR.flashRate (R₂ nodeV)) ⊆ Room.world.dirs := by
  intro x h
  have lo : width ≤ Era.small :=
    width_wind.trans Era.vertical.2.1
  refine ⟨h.1, ?_⟩
  change ‖(Room.world.dx * x.2.1, Room.world.da * x.2.2)‖ ≤ 1
  rw [Location.dx, Prod.norm_def]
  exact max_le (labels_cap lo
    ⟨h.2.1.trans (by tfast), h.2.2.1⟩) (dirs_cap h)

wvariable Stage Gates

lemma flag_cap {q : XA} (h : q.1 ∈ WindingPlacement.window width⁻¹ (VR.bill 813)⁻¹)
    (k : ‖Room.world.da * q.2‖ ≤ 1) : q ∈ (flag false).dirs := by
  change ‖(Room.dxStatic * q.1, Room.world.da * q.2)‖ ≤ 1
  rw [Location.dxStatic, Prod.norm_def]
  have wz := Era.vertical.2.1.trans Era.vertical.2.2
  exact max_le (labels_cap width_wind ⟨h.1, h.2.trans (by trop [width_wind, width_pos, wz])⟩) k

lemma dirs_flag {b x} (h : x ∈ dirs b (bill 875)) :
    x.2 ∈ (flag false).dirs :=
  flag_cap ⟨h.2.1.trans (by tfast), h.2.2.1.trans (by tfast)⟩ (dirs_cap h)
end

open VR (flashRate)
open Tracery

/-! Basic depth tags. -/
section

wvariable GridOK Depth₂

lemma launch_lo {i} (hi : i ≤ nodeV) : bill 811 ≤ R₂ i :=
  GridOK.v.lo.trans (Depth₂.gear.anti hi)

wvariable HarmonicTransfer.FarApart

lemma launch_hi {i} (hi : nodeF ≤ i) : R₂ i ≤ bill 871 :=
  (Depth₂.gear.anti hi).trans (GridOK.f.hi.trans (by tfast))

lemma depth_fare {i} (hl : nodeF ≤ i) (hi : i ≤ nodeV) (t) :
    d₂ true i t ∈ Icc 1 (bill 871) :=
  let m := hi.trans GridOK.v.lt.le
  ⟨(Depth₂.line true).one_le m t, ((Depth₂.line true).ceiling m t).trans (launch_hi hl)⟩

lemma flash_ok {i} (hi : nodeF ≤ i) : flashRate (R₂ i) ∈ Ioc 0 (bill 875) := by
  have lo := Depth₂.gear.one_le i
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le lo) _, ?_⟩
  unfold flashRate
  trop [lo, launch_hi hi]

open LayerMatching

wvariable Ready Location

lemma dirs_extra {i} (hi : i ≤ nodeV) :
    dirs (extra i).bt (flashRate (R₂ i)) ⊆ ((extra i).stage (flag false)).dirs := by
  intro x h
  refine ⟨h.1, ?_⟩
  change ‖((extra i).dx * x.2.1, Room.world.da * x.2.2)‖ ≤ 1
  rw [Prod.norm_def]
  refine max_le ?_ (dirs_cap h)
  change x.2.1 ∈ (extra i).xdirs
  rw [(Ready.blue hi).xdirs]
  refine ⟨h.2.1.trans (by tfast), h.2.2.1.trans ?_⟩
  change _ ≤ (Studio.ordinary (R₂ i))⁻¹
  unfold flashRate
  trop [launch_lo hi]
end

/-! ## Two placement applications -/

wvariable Depth₂ GridOK HarmonicTransfer.FarApart Drawn
wvariable Location

lemma stationFeed (op : IsOpen span) {Y : Pt → AsymptoticVector3}
    (n : floor.Nice Y) (q : Quietly span Y) :
    Feed span arena (flashRate (R₂ nodeV)) Y := by
  obtain ⟨A, j⟩ := n.jet
  exact ⟨flash_ok GridOK.fv.le, op.prod (Drawn.patch.isOpen.prod isOpen_univ),
    n.reg, fun x hx k => n.loops k x hx,
    ⟨_, A, fun x hx => (j x hx).mono_set dirs_floor⟩, q⟩

wvariable Ready ReferenceMotion.Plate.OnScreen

lemma extraFeed {i} (hl : nodeF ≤ i) (hi : i ≤ nodeV) {Y : Pt → AsymptoticVector3}
    (n : (troupe i).Nice Y) (q : Quietly (stint i) Y) :
    Feed (stint i) arena (flashRate (R₂ i)) Y := by
  obtain ⟨A, j⟩ := n.jet
  exact ⟨flash_ok hl, (Ready.blue hi).ok.open_U.isOpen.prod (Drawn.patch.isOpen.prod isOpen_univ),
    n.reg.mono arena_troupe, fun x hx k => n.loops k x (arena_troupe hx),
    ⟨_, A, fun x hx => (j x (arena_troupe hx)).mono_set (dirs_extra hi)⟩, q⟩

end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
