module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates

/-!
# Constructing the shell field

Cutoffs to preserve global spatial costs. Our shell field for the slot
(Paper II §A18) should be the sum of plate, source and singular fields,
at least on a large ball as soon as we are outside certain exceptions

* a deep region before parking;
* points near the child center after issue.

To use standard spatial and time estimates it is convenient to extend
to a field on all space with controlled jets. The source costs can be
much too high deep inside during launch: fade there before parking, using
a little room beforehand with good estimates already. For the singular
part, there already is a good global extension. And plate samples the
parent only after parking; just cut off outside a large ball.

`Comparisons` then gives the key comparisons and neighbor-slot matching.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters AsymptoticField.Trajectory
open Harmonic.SolidHarmonic
open scoped AsymptoticField.Hyperfinite NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Guard

open AsymptoticField Set Filter Metric Function
open scoped FastCol Topology

/-! ## Spatial-extension tools -/

section Costs

variable [Scale]

private structure Within (I : Set 𝓡) (v : Wind) (r A : ℝ) : Prop where
  reg : RegularOn (uncurry v) (I ×ˢ univ)
  jet {t} : t ∈ I → ∀ x, JetBound (closedBall 0 r) (v t) x A

variable {I : Set 𝓡} {v : Wind} {r A : ℝ}

private theorem Within.add {w} (hv : Within I v r A) (hw : Within I w r A) :
    Within I (v + w) r A :=
  ⟨hv.reg.add hw.reg, fun h x => ((hv.jet h x).add (hw.jet h x)).mono (max_self _).le⟩

/-- Extend a regular wind from a region with good spatial costs, using a
cheap spatial cutoff. -/
private theorem fade (hA : 0 ≤ A)
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (χ : 𝓡 → AsymptoticVector3 → 𝓡) (hχ : Regular (uncurry χ))
    (hjet : ∀ t ∈ I, ∀ x, JetBound (closedBall 0 r) (χ t) x 1)
    (h : ∀ t ∈ I, ∀ x, JetBound (closedBall 0 r) (v t) x A ∨ χ t =ᶠ[𝓝 x] 0) :
    ∃ w, Within I w r A ∧
      ∀ t x, χ t x = 1 ∨ v t x = 0 → w t x = v t x := by
  refine ⟨(fun t x => χ t x • v t x), ⟨(hχ.mono (subset_univ _)).smul hv, ?_⟩, ?_⟩
  · intro t ht x
    rcases h t ht x with h | h
    · exact ((hjet t ht x).smul h).mono (one_mul _).le
    · refine (JetBound.zero hA).congr ?_
      filter_upwards [h] with y hy
      simp [hy]
  · rintro t x (h | h) <;> simp [h]

/-- Extend from a ball. -/
private theorem fade_outer (hA : 0 ≤ A) {R : ℝ} (hR : 0 < R) (hrR : r ≤ R)
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (h : ∀ t ∈ I, ∀ x, ‖x‖ ≤ R → JetBound (closedBall 0 r) (v t) x A) :
    ∃ w, Within I w r A ∧ ∀ t x, ‖x‖ < R → w t x = v t x := by
  obtain ⟨χ, Hχ⟩ := exists_ballMask (0 : AsymptoticVector3) hR
  have hχ := Hχ.reg
  have j x := ((Hχ.jetNorm x).mono_ball hrR).to_closedBall
  obtain ⟨w, hw, g⟩ := fade hA hv (fun _ => χ) (hχ.after RegularOn.id.snd)
    (fun _ _ => j) (fun t ht x => (le_or_gt ..).imp (h t ht x) fun hx =>
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ => Hχ.vanishes)
  exact ⟨w, hw, fun t x hx => g _ _ (.inl (Hχ.one hx))⟩

/-- Extend from the late part union the exterior of a ball, without
changing zeros (needed on an early region). -/
private theorem fade_inner (hA : 0 ≤ A) {R : ℝ} (hR : 0 < R) (hrR : r ≤ R)
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    {p q : 𝓡} (hpq : p < q)
    (h : ∀ t ∈ I, ∀ x, p ≤ t ∨ R ≤ ‖x‖ → JetBound (closedBall 0 r) (v t) x A) :
    ∃ w, Within I w r A ∧
      ∀ t x, (q ≤ t ∨ R < ‖x‖) ∨ v t x = 0 → w t x = v t x := by
  obtain ⟨χ, Hχ⟩ := exists_ballMask (0 : AsymptoticVector3) hR
  have hχ := Hχ.reg
  have j x := ((Hχ.jetNorm x).mono_ball hrR).to_closedBall
  have hpq0 := sub_pos.mpr hpq
  -- χ localizes to the interior; also localize to times before q.
  let m (t : 𝓡) := cramp (-q) (q - p) (-t)
  refine Exists.imp ?_ (fade (r := r) hA hv (fun t x => 1 - m t * χ x)
    ((RegularOn.const _).sub
      (((cramp.reg _ _).after RegularOn.id.fst.neg).mul (hχ.after RegularOn.id.snd))) ?_ ?_)
  · rintro w ⟨hw, g⟩
    refine ⟨hw, fun t x H => g _ _ (H.imp_left ?_)⟩
    rintro (h | h)
    · have : m t = 0 := cramp.left hpq0 (neg_le_neg h)
      simp [this]
    · simp [Hχ.vanishes h]
  · intro t _ x
    refine ((JetBound.const _).sub ((JetBound.const _).mul (j x))).mono ?_
    rw [mul_one, norm_one]
    exact max_le le_rfl (cjet_cstep _).norm
  · intro t ht x
    by_cases H : p ≤ t ∨ R ≤ ‖x‖
    · exact Or.inl (h _ ht _ H)
    · push Not at H
      right
      have : m t = 1 := cramp.right hpq0
        (by rw [← add_sub_assoc, neg_add_cancel, zero_sub]; exact neg_le_neg H.1.le)
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds H.2)] with y hy
      simp [this, Hχ.one hy]

/-- Spatial costs suffice — time regularity is only qualitative. -/
private theorem Within.vehicle [Params] [FarApart] (hv : Within I v (micro 272) (large 272)) :
    CVehicle I v (large 275) where
  ni := hv.reg.ni
  ni_d := (RegOn.toNIDiff hv.reg isOpen_univ).ni_deriv
  value ht x := (hv.jet ht x).norm.trans (by tfast)
  d ht x h := by
    rw [← dirDerivWithin_univ]
    exact ((hv.jet ht x).dirDerivWithin_ball (Real.exp_pos _) h).norm.trans (by trop)
  quad ht x y := by
    rw [← dirDerivWithin_univ, show v _ y = v _ (x + (y - x)) by rw [add_sub_cancel]]
    apply (hv.reg.holdLeft ht).quadratic_one isOpen_univ (fun _ _ => trivial)
    intro _ _
    exact (((hv.jet ht _).dirDerivWithin_ball (Real.exp_pos _)
      (y - x)).dirDerivWithin_ball (Real.exp_pos _) _).norm.trans
      (by trop)
  d_lip ht x y h := by
    rw [← dirDerivWithin_univ, ← dirDerivWithin_univ]
    exact (((hv.reg.holdLeft ht).cd uniqueDiffOn_univ h).lip_of_cjet isOpen_univ
      (fun _ _ => trivial) (Real.exp_pos _)
      (fun z _ => (hv.jet ht z).dirDerivWithin_ball (Real.exp_pos _) h)).trans (by trop)

end Costs

/-! ## Building blocks for the shell field -/

open Transfer Slot BufferedCylinder.Day

theorem entry_le_switchTime [Scale] : ChargingGeometry.entry ≤ switchTime := by
  rw [switchTime, phi, neg_div, ← sub_eq_add_neg, le_sub_comm,
    show 1 - ChargingGeometry.entry = 3 / 5 by norm_num [ChargingGeometry.entry]]
  exact (col_lt (by norm_num) (by tfast)).le

theorem life_collar [Scale] [Params] : life ⊆ collar := fun _ h => le_mem_collar h.2

section

open Keel

variable [Scale] [Params] [Capacity] [Nominal] [Stress] [Event] [BufferedCylinder.Day]

/-- Extension across the pole. -/
structure Pole (u : Wind) : Prop where
  reg : RegularOn (Function.uncurry u) (life ×ˢ univ)
  agrees : ∀ s ∈ life, ∀ x, Unoccluded s x → u s x = singular s x
  jet : ∀ s ∈ life, ∀ x,
    JetBound (closedBall 0 (scalePowerNorm (-1.1))) (u s) x (scalePowerNorm 0.5)
  remote : ∀ s ∈ life, ∀ x, 1 < ‖x‖ →
    JetBound (closedBall 0 1) (u s) x (Real.exp (-10))

/-- Synthesize what we need about the layer and packing schedule. -/
class Backing : Prop where
  extension : ∃ u, Pole u
  early : ∀ s, s ≤ dStart → source s = 0
  late : ∀ s, park ≤ s → combo s = source s
  ambient : ∀ s ∈ Icc park last, ∀ x, ‖x‖ < ‖Rc‖ → Unoccluded s x →
    Event.ambient s x = regular s x + singular s x
  reg : RegularOn (Function.uncurry source) (life ×ˢ univ)
  exterior : ∀ s ∈ life, ∀ x, 1 < ‖x‖ →
    JetBound (closedBall 0 1) (source s) x (Real.exp (-10))
  interior : ∃ p < park, ∀ s ∈ Icc p last, ∀ x,
    JetBound (closedBall 0 (micro 272)) (source s) x (large 272)
  error : ∀ s ∈ Icc park last, ∀ x,
    JetBound (closedBall 0 (micro 272)) (source s - baseBody s) x (micro 297)

/-- Plate estimates to this radius: plenty to cut off without touching the arena. -/
abbrev plenty := scalePowerNorm 0.01

/-- Extension across all exceptions. We use global jet control when
verifying that `v` is a `CVehicle`, then locally use the formula. -/
class Fabric [Keel] : Prop where
  jet : ∀ s ∈ life, ∀ x, JetBound (closedBall 0 (micro 272)) (v s) x (large 272)
  formula : ∀ s ∈ life, ∀ x, ‖x‖ < plenty → Lit s x → Unoccluded s x →
    v s =ᶠ[𝓝 x] (plate s + source s + singular s)

end

section

open Match Incident
open scoped Matrix Matrix.Norms.Elementwise

private theorem distant [Scale] [Params] [FarApart] {s : 𝓡} {x : AsymptoticVector3}
    (hs : s ∈ life) (hx : 1 < ‖x‖) (h : 1 ≤ s) : 1 ≤ ‖x - center s‖ := by
  have hc := center_small (life_collar hs) (onset_lt_one.le.trans h)
  trop [hx, hc]

theorem unoccluded_remote [Scale] [Params] [FarApart] {s : 𝓡} {x : AsymptoticVector3}
    (hs : s ∈ life) (hx : 1 < ‖x‖) : Unoccluded s x := by
  rcases le_total s 1 with h | h
  · exact Or.inl h
  · right; trop [distant hs hx h]

/-- Use a port profile with zero regular input. Its velocity has good
jets even near the child center. -/
private theorem extension [HarmCol] [HarmColAlgebra] [Scale] [Params] [FarApart] [Capacity]
    [Nominal] [Commission] [Stress] [Event] [AlgebraLaw] : ∃ u, Pole u := by
  obtain ⟨y, _, hy, -, e, -⟩ := AlgebraLaw.matched
  have w := admissible_whole hy.ok
  let m : Profile degree := ⟨fun _ => 0, (whole y).k⟩
  have zero {s} (hs : s ≤ 1) : m.k (term s) = 0 := w.zero_k (by simpa)
  have jet {s x} {r : ℝ} (hr : 0 < r) (hb : r ≤ 1) (hs : s ∈ collar)
      (hx : 1 ≤ s → r ≤ max ‖Nscl‖⁻¹ ‖x - center s‖) :
      JetBound (Metric.closedBall 0 r) (slotVel m.φ s) x (‖vStar * rStar‖ * emitAmp / r) := by
    refine (m.jet_slot hr hb (norm_zero.trans_le (Real.exp_pos _).le) ?_).mono_set
      (fun _ h => mem_closedBall_zero_iff.mp h)
    rcases le_total s 1 with h | h
    · exact .inl (zero h)
    · exact .inr ⟨w.bound_k (by simpa), hx h⟩
  refine ⟨slotVel m.φ, ?_, ?_, ?_, ?_⟩
  · apply RegularOn.mono _ (prod_mono life_collar (Subset.refl _))
    exact regularOn_slotVel (Profile.regularOn_φ (.const _) w.reg_k)
  · intro s _ x h
    have k : m.k (term s) = Event.J (psi s) := by
      rw [e, Trial.sing_psi]
      simp only [m, whole, Pi.add_apply, slow, gust, slot_term]
    have g := m.pair (.inl rfl) (Or.imp zero id h)
    rw [k, show m.j (term s) = 0 from rfl, regField, VJet.ceval_zero, zero_add] at g
    exact g
  · intro s hs x
    exact (jet (by tfast) (by tfast) (life_collar hs)
      (fun _ => le_max_of_le_left (by tfast))).mono (by tfast)
  · intro s hs x hx
    refine (jet zero_lt_one le_rfl (life_collar hs) ?_).mono (by tfast)
    exact fun h => le_max_of_le_right (distant hs hx h)

end

open JoinedLayer in
theorem backing_step [HarmCol] [HarmColAlgebra] :
    WStep
      (FarApart Parking Gentle Proper BufferedCylinder.SignalOK JoinedLayer.Tock
        JoinedLayer.Recorded JoinedLayer.Story JoinedLayer.Verbatim Transfer.AlgebraLaw)
      (: Backing) := by
  filter_upwards
  intros
  -- Span of the good budget starts strictly before parking; use the
  -- late write-up's jet bills for the leading velocity and response.
  obtain ⟨p₀, hp, sub⟩ := Story.cirrus
  have coil (s : 𝓡) (hs : s ∈ Icc p₀ Slot.last) (x : AsymptoticVector3) :=
    have book := Story.late.write s (sub hs)
    have rate : 0 < lateRate ^ 30 := pow_pos (Real.exp_pos _) _
    And.intro ((book.b x).freeze rate (spanWidth_pos s).le)
      ((book.b1 x).freeze rate (spanWidth_pos s).le)
  have dl : dStart ≤ Page.launch := by
    rw [Tock.launch]
    exact le_trans (by norm_num [dStart]) BufferedCylinder.SignalOK.lt_launch.le
  have lp : Page.launch ≤ park := Tock.future.le.trans Parking.time.1
  have late : ∀ s, park ≤ s → combo s = source s :=
    fun s hs => funext fun _ => by rw [source, Proper.fade_late (Parking.time.1.trans hs), one_smul]
  refine
    { extension := extension
      early := ?_
      late := late
      ambient := ?_
      reg := Verbatim.reg.mono (prod_mono life_collar .rfl)
      exterior := fun _ h x hx => (Verbatim.exterior _ (life_collar h) x hx).mono_set
        (closedBall_subset_closedBall hx.le)
      interior := ?_
      error := ?_ }
  · intro s hs
    funext x
    rw [Recorded.launch] at dl
    rw [source, Proper.fade_early (hs.trans dl), zero_smul]
    rfl
  · intro s hs x hx hu
    rw [Recorded.ambient]
    exact Verbatim.afterBack s (Tock.interval ⟨lp.trans hs.1, hs.2⟩)
      (Parking.time.1.trans hs.1) x ⟨hx, hu⟩
  · refine ⟨p₀, hp, fun s hs x => ?_⟩
    have fade := AsymptoticField.norm_mono (Proper.fade_range s).1 (Proper.fade_range s).2
    obtain ⟨h, h'⟩ := coil s hs x
    unfold source combo
    rw [Recorded.body, Recorded.b1]
    refine (((JetBound.const _).smul (h.add ((JetBound.const _).smul h'))).mono
      (by trop [fade, Gentle.bound])).mono_set (closedBall_subset_closedBall (by tfast))
  · intro s hs x
    rw [← late _ hs.1]
    rw [show combo s - baseBody s = (fun x => tau • Event.b1 s x) from
      funext fun _ => add_sub_cancel_left .., Recorded.b1]
    refine (((JetBound.const _).smul (coil s ⟨hp.le.trans hs.1, hs.2⟩ x).2).mono
      (by trop [Gentle.bound])).mono_set (closedBall_subset_closedBall (by tfast))

/-! ## Regions -/

section Geometry

variable [Scale] {s : 𝓡}

theorem positive_life : Icc 0 last ⊆ life :=
  Icc_subset_Icc (by norm_num) le_rfl

variable [Params] {x : AsymptoticVector3}

theorem Unoccluded.eventually (h : Unoccluded s x) : ∀ᶠ y in 𝓝 x, Unoccluded s y := by
  rcases h with h | h
  · exact Eventually.of_forall fun _ => Or.inl h
  · exact (((continuousAt_id.sub continuousAt_const).norm).eventually (lt_mem_nhds h)).mono
      fun _ hy => Or.inr hy

theorem Lit.eventually [BufferedCylinder.Day] (h : Lit s x) : ∀ᶠ y in 𝓝 x, Lit s y := by
  rcases h with h | h | h
  · exact Eventually.of_forall fun _ => Or.inl h
  · exact Eventually.of_forall fun _ => Or.inr (.inl h)
  · exact (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ hy => Or.inr (.inr hy)

theorem outside_map {r : ℝ} (hr : 0 ≤ r) (s x) :
    PositiveOrderJetBound (closedBall 0 r) (outside s) x (closedBall 0 r) :=
  ((PositiveOrderJetBound.id (mem_closedBall_self hr) (.refl _)).const_smul _ fun _ ha =>
    mem_closedBall_zero_iff.mpr (by trop [mem_closedBall_zero_iff.mp ha])).const_add _

theorem outside_small [FarApart] (hs : s ∈ life) (hx : ‖x‖ ≤ plenty) :
    ‖outside (phi s) x‖ < 1 := by
  have c : ‖center (phi s)‖ < 1 := by
    rw [norm_center, phi, add_sub_cancel_left]
    trop [norm_time_le_one hs]
  unfold outside
  trop [c, hx]

theorem arena_plenty [FarApart] (h : x ∈ arena) : ‖x‖ < plenty := by
  let y := Rc⁻¹ • x
  have a : area y ≤ 1 / 2 := h.1.trans (sub_le_self _ (by positivity))
  have n := AsymptoticField.norm_mono (area_nonneg _) a
  have b : ‖y‖ ≤ ‖J‖ ^ 3 := by
    rw [norm_area_eq] at n
    rw [norm_asymptoticVector3_max]; exact max_le (by trop [n]) h.2
  unfold y at b
  trop [b]

theorem singular_early [Capacity] [Nominal] [Stress] [Event]
    [HarmCol] (causal : ∀ s, s ≤ 0 → Event.J s = 0) (hs : s ≤ 1) :
    singular s = 0 := by
  unfold singular
  rw [singularPort_psi_eq_zero causal hs]
  funext x
  simp [singField]

variable [BufferedCylinder.Day] [Parking]

/-- Plate always samples a post-parking time in the previous slot. -/
theorem phi_parked (s) (h : s ∈ life) : phi s ∈ Icc park last :=
  ⟨Parking.time.2.trans (entry_le_switchTime.trans (phi_mono h.1)),
    (phi_mono h.2).trans_eq phi_last⟩

theorem parked_positive : Icc park last ⊆ Icc 0 last :=
  Icc_subset_Icc ((dStart_pos.le.trans dStart_lt_back.le).trans Parking.time.1) le_rfl

theorem parked_life : Icc park last ⊆ life := parked_positive.trans positive_life

end Geometry

/-! ## Extending and constructing a global wind -/

section Backing

variable [Scale] [Params] [Capacity] [Nominal] [Stress] [Event] [BufferedCylinder.Day] [Backing]
variable {s : 𝓡} {x : AsymptoticVector3}

theorem plate_eq [Parking] (hs : s ∈ life) : plate s = inbound (source + regular) s := by
  unfold plate; rw [Backing.late _ (phi_parked _ hs).1]; rfl

variable [FarApart]

private theorem cut_source :
    ∃ w, Within life w (micro 272) (large 272) ∧ ∀ s x, Lit s x → w s x = source s x := by
  obtain ⟨p₀, hp, h⟩ := Backing.interior
  refine Exists.imp ?_ (fade_inner (r := micro 272) (A := large 272) (R := loomRad)
    (by tfast) (by tfast) (by tfast) Backing.reg hp ?_)
  · rintro w ⟨hw, g⟩
    refine ⟨hw, fun s x h => g _ _ ?_⟩
    rcases h with h | h
    · rw [Backing.early _ h]; exact Or.inr rfl
    · exact Or.inl h
  · rintro s hs x (hc | hc)
    · exact h s ⟨hc, hs.2⟩ x
    · exact ((Backing.exterior _ hs _ (by trop [hc])).mono (by tfast)).mono_set
        (closedBall_subset_closedBall (by tfast))

variable [Parking] [Commission] [Echo] [HarmCol]

omit [FarApart] in
private theorem reg_plate : RegularOn (uncurry plate) (life ×ˢ univ) := by
  let S := life ×ˢ (univ : Set AsymptoticVector3)
  have t : RegularOn (fun p => phi p.1) S := regular_phi.after RegularOn.id.fst
  have y : RegularOn (fun p => outside (phi p.1) p.2) S :=
    (((RegularOn.const _).sub t).smul (.const _)).add ((RegularOn.const _).smul (.snd .id))
  have hs : ∀ p ∈ S, phi p.1 ∈ life := fun _ h => parked_life (phi_parked _ h.1)
  have b := Backing.reg.comp (t.prod y) (fun p h => ⟨hs p h, trivial⟩)
  have j := Echo.reg.comp t (fun p h => life_collar (hs p h))
  have r := reg_spread Rc j y
  have p : RegularOn (uncurry (inbound (source + regular))) S :=
    (RegularOn.const _).smul ((b.add r).add (.const _))
  exact p.congr (fun q h => congrFun (plate_eq h.1) _)

private theorem jet_plate (hs : s ∈ life) (hx : ‖x‖ ≤ plenty) :
    JetBound (closedBall 0 (micro 272)) (plate s) x (large 272) := by
  rw [plate_eq hs]
  let t := phi s
  let y := outside t x
  have ht : t ∈ Icc park last := phi_parked _ hs
  have hy : ‖y‖ < 1 := outside_small hs hx
  have c : JetBound (closedBall 0 (micro 272)) (regular t) y (large 272) := by
    have k := (Echo.jet _ (life_collar (parked_life ht))).norm
    exact (jet_spread_ball (Event.H t) (by trop [hy]) (by tfast)).mono (by trop [k])
  obtain ⟨_, hp, j⟩ := Backing.interior
  have b := ((j t ⟨hp.le.trans ht.1, ht.2⟩ y).add c).comp (outside_map (by tfast) t x)
  refine ((JetBound.const _).smul (b.add (JetBound.const boost))).mono ?_
  trop [norm_boost]

end Backing

theorem keel_step [HarmCol] :
    WStep (FarApart Parking Backing Echo)
      (Keel Fabric : Seaworthy) := by
  filter_upwards
  intros
  obtain ⟨u, hu⟩ := Backing.extension
  obtain ⟨b, hb, b_eq⟩ := cut_source
  obtain ⟨p, hp, p_eq⟩ := fade_outer (by tfast) (by tfast) (by tfast) reg_plate
    (fun _ hs _ hx => jet_plate hs hx)
  have h : Within life u (micro 272) (large 272) := ⟨hu.reg, fun hs x =>
    ((hu.jet _ hs x).mono (by tfast)).mono_set (closedBall_subset_closedBall (by tfast))⟩
  have v := (hp.add hb).add h
  let : Keel := ⟨p + b + u⟩
  refine ⟨inferInstance, ⟨fun _ => v.jet, ?_⟩, ⟨v.vehicle⟩⟩
  intro s hs x hx hl ht
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx), hl.eventually,
    ht.eventually] with y hy hl ht
  change p s y + b s y + u s y = _
  rw [p_eq _ _ hy, b_eq _ _ hl, hu.agrees _ hs _ ht]
  rfl

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
