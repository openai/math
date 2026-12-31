module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Cal.Comparison
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Cal.PanelTest
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CastSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ChamberPersistenceFilm
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Mercury.PersistenceOfPressureResponse
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.VecDescent


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl.Cal

open Analysis.AsymptoticField ChamberPackets PressureFeedback Set
open scoped FastCol FastVector ContDiff

/-!
## Times and boxes across Cal
-/

section Region

section
wvariable Geometry

lemma times_iff {T} :
    Times T ↔ Ev i, T i ∈ (Scenery.f i).period := by
  constructor <;> intro h <;>
    filter_upwards [h, Geometry.layout] with i hi hg
  · exact hg.period ▸ hi
  · exact hg.period.symm ▸ hi

lemma samples_iff {T t} :
    Samples T t ↔ Cargo.Within Scenery.f T t := by
  rw [Samples, Cargo.Within, times_iff, and_comm]

lemma Samples.mem {T t} (h : Samples T t) : t ∈ era :=
  Geometry.within (samples_iff.mp h)

wvariable ReelClock.OK Scenery.Timed

omit [ReelClock.OK] in
lemma reel_iff {T} :
    Times T ↔ Ev i, T i ∈ Icc (ReelClock.a i) (ReelClock.b i) := by
  rw [times_iff]
  simp_rw [← Scenery.Timed.a, ← Scenery.Timed.b]

lemma Samples.reel {T t} (h : Samples T t) : t ∈ ReelClock.span := by
  obtain ⟨_, m, r⟩ :=
    ReelClock.OK.represents_a.capture_Icc ReelClock.OK.represents_b (reel_iff.mp h.1)
  exact (r.eq h.2) ▸ m

lemma Times.rep {T} (h : Times T) : ∃ t : 𝓡, Represents T t := by
  obtain ⟨t, -, ht⟩ := ReelClock.OK.represents_a.capture_Icc ReelClock.OK.represents_b (reel_iff.mp h)
  exact ⟨_, ht⟩

/-- Width dominates even twice a rapid step, including at endpoints. -/
public lemma width {r : RepresentativeSequence ℝ} (hr : Represents r (0 : 𝓡)) :
    Ev i, r i ≤ (rig i).s.b - (rig i).s.a := by
  have ta : Times ReelClock.a := reel_iff.mpr <| by
    filter_upwards [ReelClock.OK.times] with i h using ⟨le_rfl, h.2.1.le⟩
  have tb : Times ReelClock.b := reel_iff.mpr <| by
    filter_upwards [ReelClock.OK.times] with i h using ⟨h.2.1.le, le_rfl⟩
  have h := hr.lt (ReelClock.OK.represents_b.sub ReelClock.OK.represents_a)
    (sub_pos.mpr ReelClock.OK.lt)
  filter_upwards [ta, tb, h] with i ha hb hr using hr.le.trans (sub_le_sub hb.2 ha.1)

wvariable Scenery.Stalls

lemma span_era : era = {t | ∃ T, Samples T t} := by
  ext t
  constructor
  · intro ht
    have s := Scenery.Stalls.seats
    have hr : Ev i, (Scenery.f i).a ≤ (Scenery.f i).b := by
      filter_upwards [ReelClock.OK.times] with i hi
      rw [Scenery.Timed.a, Scenery.Timed.b]
      exact hi.2.1.le
    obtain ⟨T, m, h⟩ := s.a.hit_Icc s.b hr ht
    exact ⟨T, times_iff.mpr m, h⟩
  · rintro ⟨_, h⟩
    exact h.mem

end

lemma box100 {L : ℝ} (hL : 0 < L) {x : R3} (h : ‖x‖ ≤ L / 100) :
    x ∈ perBox L :=
  ball_subset_perBox L <| mem_ball_zero_iff.mpr
    (h.trans_lt <| div_lt_div_of_pos_left hL (by norm_num) (by norm_num))

section
variable [p : Params]
wvariable Geometry

public lemma length : Ev i, (rig i).s.L = scalePower (p.S 218) i :=
  Geometry.layout.mono fun _ h => h.length

public lemma length_pos : Ev i, 0 < (rig i).s.L :=
  length.mono fun i h => h.symm ▸ scalePower_pos (p.S 218) i

lemma InBox.rep {X} (h : InBox X) : ∃ x, VRep X x := by
  have e : Ev i, ‖X i‖ ≤ scalePower (p.S 218) i := by
    filter_upwards [h, length, length_pos] with i hi hl hp
    exact (norm_le_of_mem_perBox_three hp.le hi).trans (hl ▸
      mul_le_of_le_one_left hp.le (by norm_num))
  exact VRep.of_poly (Growth.of_le (e.mono fun _ h => h.trans (le_abs_self _))).polyGrowth

lemma inner {X x} (r : VRep X x) (h : inside x) :
    InBox X ∧ (Ev i, ‖X i‖ ≤ (rig i).s.L / 100) := by
  have lt : ‖((100 : ℕ) : 𝓡) • x‖ < Real.exp (p.S 218) := by
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ..)) h
  rw [InBox, ← holds_and]
  filter_upwards [length_pos, length,
    (r.smul (Represents.natCast 100)).eventually_lt lt] with i hp hl hr
  refine (fun q => ⟨box100 hp q, q⟩) ?_
  rw [norm_smul, Real.norm_natCast] at hr
  rw [hl, le_div_iff₀' (by norm_num : (0 : ℝ) < 100)]
  exact hr.le

end

lemma core.inside [p : Params] [Scale] {t x} (h : core t x) :
    inside x :=
  h.1.trans_lt (Real.one_lt_exp_iff.mpr (p.S_pos _))

open ReturnCalibration Coupon AmbientField
wvariable Geometry Slides Cage.Cabinet PhysicalCascade.Echo Cage.Portico HarmonicTransfer.FarApart

lemma work {T X} (ht : Times T)
    (hx : Ev i, X i ∈ ChamberPersistence.workspace (rig i).c (rig i).f (T i)) :
    ∃ x, VRep X x ∧ inside x ∧ ∀ t, Represents T t → TrajectoryColumnBounds.Glazed t x := by
  have small : Ev i, ‖X i‖ ≤ scalePower HarmonicTransfer.Ex.Rc i := by
    filter_upwards [ht, hx, Geometry.layout] with i m h g
    exact (g.interior _ m _ ((rig i).region_sub h)).le.trans
      (mul_le_of_le_one_right (index i).Rc_pos.le (g.size.aperture.2.trans (by norm_num)))
  obtain ⟨x, rx⟩ := VRep.of_poly (polyGrowth_iff_le_scalePower.mpr ⟨_, small⟩)
  refine ⟨x, rx, ?_, fun t rt => ?_⟩
  · exact (rx.norm_le_exp_iff.mpr (.of_le_scalePower small)).trans_lt
      (Real.exp_lt_exp.mpr (by separate))
  have m := Geometry.air (Samples.mem ⟨ht, rt⟩)
  have wakes : Ev i, T i ∈ PhysicalCascade.wakes i := by
    filter_upwards [ht, Geometry.layout] with i h g
    exact ⟨g.early.trans h.1, h.2⟩
  refine Slides.glazed m (cabin_sight m ?_)
  refine lt_of_lt_of_le (by norm_num : (0 : 𝓡) < 0.17)
    ((Represents.ofScientific ..).le (PhysicalCascade.Echo.d rt rx wakes) ?_)
  filter_upwards [hx, times_iff.mp ht, Cage.Portico.good] with i h hi g
  obtain ⟨l, hl, e⟩ := h
  rw [← e]
  exact g.work hi hl

end Region

/-!
## Alignment with the K nominal motion
-/

section Align

open ReturnCalibration Coupon Cage

section
wvariable Installed Portico

omit [Installed] in
lemma castleEq : Ev i, ChamberPersistence.castle (rig i).f = Castle.ω i :=
  Portico.good.mono fun _ h => funext h.vorticity

end

section Basin

wvariable FinalInsertion.Gallery.Recalled Setting

lemma forecast_era {t} (ht : t ∈ era) : forecast t = Basin.wind t := by
  rw [FinalInsertion.Gallery.Recalled.ramp (Setting.era ht), Setting.light _ ht, one_smul]

wvariable Sail Fortified Geometry ReelClock.OK Scenery.Timed

/-- Curl on the basin. -/
lemma vort_era [NearlyInternal.ColKernelTheory] {T t} (ht : Samples T t) :
    vort forecast t = Basin.ω t := by
  have r : Regular (Basin.ω t) := (Fortified.vorticity ht.2 (reel_iff.mp ht.1)).regOn
  have b : BoundedSupport (Basin.ω t) := ⟨1, fun _ h => Sail.home ht.reel h⟩
  rw [vort, forecast_era ht.mem, Basin.wind, NearlyInternal.ccurl_cBs r b]
  exact NearlyInternal.cLeray_of_cdiv_zero r b (Sail.sol ht.reel)

wvariable Portico Awake

lemma curl_echoes [NearlyInternal.ColKernelTheory] :
    Echoes (fun i => (rig i).s.w) (vort forecast) := by
  intro T t X x ht hx hbox
  rw [vort_era ht]
  have v : VRep (fun i => Castle.ω i (T i) (X i)) (Basin.ω t x) :=
    (Fortified.vorticity ht.2 (reel_iff.mp ht.1)).repOn trivial hx
  apply v.congr
  filter_upwards [Awake.persistent, Awake.rates, hbox, castleEq] with i h ready bx ce
  rw [ChamberPersistence.omega_box h.reference.toModel bx, ce]

omit [Sail] [ReelClock.OK] in
lemma self_inner [KernelTheory] :
    Inner (fun i => ChamberPersistence.selfField (rig i).s.L (rig i).s.w) forecast := by
  intro T t X x ht hx hi
  rw [forecast_era ht.mem]
  have v : VRep (fun i => Castle.wind i (T i) (X i)) (Basin.wind t x) :=
    (Fortified.wind ht.2 (reel_iff.mp ht.1)).repOn trivial hx
  apply v.congr
  filter_upwards [Awake.persistent, Awake.rates, (inner hx hi).2, length_pos, castleEq]
    with i h ready bx hp ce
  have hx' := bx.trans (div_le_div_of_nonneg_left hp.le (by norm_num : (0 : ℝ) < 16) (by norm_num))
  rw [ChamberPersistence.selfField, ChamberPersistence.omega_bs h.reference.toModel hx', ce]
  rfl

end Basin

open AmbientField.TrajectoryColumnBounds

public theorem aligned [KernelTheory] [NearlyInternal.ColKernelTheory] :
    WStep (Repinning.Base Geometry PhysicalCascade.Echo
      Awake Scenery.Stalls Scenery.Timed ReelClock.OK
      Portico Fortified Sail FinalInsertion.Gallery.Recalled Setting Prices HarmonicTransfer.FarApart
      AmbientField.Slides Cabinet)
      (: Aligned) := by
  filter_upwards
  intros
  exact {
    all_times := Times.rep
    span := span_era
    box := InBox.rep
    inner := inner
    work := work
    core := core.inside
    glazed := fun _ ht _ hx => AmbientField.Slides.glazed
      (Geometry.air ht) (AmbientField.unit_sight hx.1 hx.2)
    base := fun _ _ _ _ h => Prices.basis.follows h.2
    panel := fun c _ _ _ _ h => (Prices.sleeve c).follows h.2
    curl := curl_echoes
    self := self_inner
  }

end Align

/-!
## Reflection: the intermediate model
-/

section Model

open ReturnCalibration Coupon
open VX (Field)

wvariable Installed

public abbrev zeta (c : Code) (π : Launch) (i : ℕ) :=
  ChamberPersistence.zeta (rig i).f (model c π i)
public abbrev wave (c : Code) (π : Launch) (i : ℕ) :=
  ChamberPersistence.wave (rig i).s (rig i).f (model c π i)

/-- Launch impulse such that the model represents both adjusted fields,
vorticity on the box, velocity everywhere, with **untruncated** Biot–Savart for self velocity. -/
public structure Mirror (c : Code) (π : Launch) : Prop where
  impulse : Impulse π
  curl : Echoes (zeta c π) (vort (estimate c))
  vel : ∀ ⦃T t X x⦄, Samples T t → VRep X x →
    VRep (fun i => ChamberPersistence.selfField 0 (zeta c π i) (T i) (X i)) (estimate c t x)

end Model

/-!
## Reading the adjusted fields from a compact momentum

We use the regularity and support clauses in `Cast.Feature`.
Construct real representatives via Col calculus.
-/

section Images

open Function ReturnCalibration Coupon

variable [Scale]

/-- Saturate against failure of polynomial control of the jet: a point
failing every power bound would contradict pointwise tameness. -/
lemma uniform {W : RepresentativeSequence (ℝ × R3 → R3)} {D : RepresentativeSequence (Set (ℝ × R3))}
    (h : ∀ X, (Ev i, X i ∈ D i) → TameAt W X) :
    ∃ b, Ev i, JetBoundOn 2 1 1 (W i) (D i) (scalePower b i) := by
  by_contra! hn
  let p (k : ℕ) (i) (x) := x ∈ D i ∧ ¬JetBoundAt 2 1 1 (W i) x (scalePower (k : ℝ) i)
  have anti : Antitone p :=
    fun _ _ e i x q => ⟨q.1, fun hj => q.2 (hj.weaken (scalePower_mono (by exact_mod_cast e) i))⟩
  have bad (k) : Ev i, ∃ x, p k i x := by
    simpa [p, JetBoundOn] using hn k
  obtain ⟨X, hX⟩ := saturation_decreasing _ anti bad
  obtain ⟨A, ⟨a, r⟩, hw⟩ := (h X ((hX 0).mono fun _ hp => hp.1)).jetAt 2
  obtain ⟨k, e⟩ := exists_nat_gt a
  apply holds_const.mp
  filter_upwards [hX k, hw, growth_iff_le_scalePower.mp r _ e] with i hp hj hr
  exact hp.2 (hj.weaken ((le_abs_self _).trans hr))

abbrev Family := 𝓡 → AsymptoticVector3 → AsymptoticVector3

wvariable Aligned

lemma echo_lift {S : Set 𝓡} (ho : OpenRep S) (hs : era ⊆ S)
    {f g : Family} (r : RegularOn (uncurry f) (S ×ˢ univ)) (e : EqOn f g era) :
    ∃ W : RepresentativeSequence VX.Field, Echoes W g ∧ (Ev i, ContDiff ℝ 2 (uncurry (W i))) ∧
      ∃ b, Ev i, JetBoundOn 2 1 1 (uncurry (W i))
        ((rig i).s.I ×ˢ perBox (rig i).s.L) (scalePower b i) := by
  -- Use Euclidean representatives on both sides.
  let F (p : 𝓡 × CEu 3) := CEu.ofVc (f p.1 p.2.toVc)
  have idr : RegularOn (fun p : 𝓡 × CEu 3 => p) (S ×ˢ univ) := RegularOn.id
  have q := CEu.toVc_smooth.regOn.comp idr.snd fun _ _ => trivial
  have r0 := r.comp (idr.fst.prod q) (fun _ h => ⟨h.1, trivial⟩)
  have r' : RegularOn F (S ×ˢ univ) := CEu.ofVc_smooth.regOn.comp r0 (fun _ _ => trivial)
  obtain ⟨W, u, reg⟩ := RegOn.exists_sMRepOn r' (ho.prod .univ)
  refine ⟨fun i => curry (W i), ?_, holds_of_all (fun i => (reg i).of_le (by decide)), uniform ?_⟩
  · intro T t X x ht hx _
    have he : t ∈ era := Aligned.span.symm ▸ (show ∃ T, Samples T t from ⟨_, ht⟩)
    rw [← e he]
    exact u.repOn (z := (t, CEu.ofVc x)) ⟨hs he, trivial⟩ (x := fun i => (T i, X i)) ⟨ht.2, hx⟩
  · intro X hX
    have hm : Times (fun i => (X i).1) := hX.mono fun _ h => h.1
    obtain ⟨t, ht⟩ := Aligned.all_times hm
    have he : t ∈ era := by rw [Aligned.span]; exact ⟨_, hm, ht⟩
    obtain ⟨x, hx⟩ := Aligned.box (X := fun i => (X i).2) (hX.mono fun _ h => h.2)
    exact u.tameOn (z := (t, CEu.ofVc x)) ⟨hs he, trivial⟩ (x := X) ⟨ht, hx⟩

wvariable Cast.Schedule Setting

omit [Cast.Schedule] in
/-- Smooth representative of adjusted vorticity; also identify adjusted fields
throughout the era by curl and Biot–Savart. -/
lemma read_feature [NearlyInternal.ColKernelTheory] {c K k} (f : Cast.Feature c K k) :
    (∃ w, Version c w) ∧
    (∀ t ∈ era, vort (estimate c) t = ccurl univ (K.π t)) ∧
    ∀ t ∈ era, estimate c t = NearlyInternal.cBs (vort (estimate c) t) := by
  let S := LaunchDepth.Track.screen Cadence.t2 0
  have o : OpenRep S :=
    Ports.hours_openRep.inter (LaunchDepth.Track.open_path Cadence.t2 _)
  have s : era ⊆ S := Setting.era
  have br {t} (ht : t ∈ era) : BoundedSupport (K.π t) :=
    ⟨1, fun _ hx => of_not_not fun h => hx.not_ge (f.support (s ht) h)⟩
  have r {t} (ht : t ∈ era) : Regular (K.π t) :=
    f.reg.comp ((RegularOn.const t).prod RegularOn.id) (fun _ _ => ⟨s ht, trivial⟩)
  have curl {t} (ht : t ∈ era) : vort (estimate c) t = ccurl univ (K.π t) := by
    rw [vort, f.late ht]
    exact NearlyInternal.ccurl_cLeray (r ht) (br ht)
  obtain ⟨w, hw, rw, jet⟩ := echo_lift o s (f := vort K.π) (g := vort (estimate c))
    (f.reg.labelCurl (o.isOpen.prod isOpen_univ)) (fun _ ht => (curl ht).symm)
  refine ⟨⟨w, hw, rw, jet⟩, fun _ => curl, fun t ht => ?_⟩
  rw [curl ht, f.late ht, NearlyInternal.cBs_ccurl (r ht) (br ht)]

end Images

/-!
## Pilot access for a calibration

As in mercury, use a forecast agreement for the inviscid model itself.
For a known invitation this forecast does not depend on the
accuracy parameter. As we have panel access with any accuracy, the
physical model momentum will represent the forecast.
-/

section Reflection

open ReturnCalibration Coupon

section
open NearlyInternal.Conv
variable [p : Params]
wvariable Awake AmbientField.TrajectoryColumnBounds

abbrev placed (c π i) := Cargo.place (rig i).f (model c π i)

lemma placed_jet {π} (hπ : Impulse π) (c) [PanelTest c] (T : RepresentativeSequence ℝ) :
    Ev i, JetBoundOn 2 1 1 (placed c π i (T i)) univ
      (scalePower (p.B 1000 + p.B 1000 + p.B 940) i) := by
  filter_upwards [PanelTest.baseRun c hπ] with i h
  have j : JetBoundOn 2 1 (scalePower (p.B 1000) i)⁻¹
    (placed c π i (T i)) univ (scalePower (p.B 940) i) :=
    ((h.bounds.placed (T i)).order (by decide)).jetOn
  have hj := j.scale (one_le_scalePower (p.B_pos 1000).le i)
  rw [mul_inv_cancel₀ (scalePower_pos _ _).ne'] at hj
  rw [scalePower_add_apply, scalePower_add_apply, ← sq]
  exact hj

wvariable Geometry

/-- Transfer exact momentum representation to curl and self velocity.
We exploit spatial derivative bounds on the model; no time derivative bounds
needed. -/
lemma mirror_of_placed [NearlyInternal.ColKernelTheory] {c π} [PanelTest c] (hπ : Impulse π)
    (bs : ∀ t ∈ era, estimate c t = NearlyInternal.cBs (vort (estimate c) t))
    (read : ∀ {T t}, Samples T t → ∃ k,
      SpatialRepVec (fun i => placed c π i (T i)) k ∧ vort (estimate c) t = ccurl univ k) :
    Mirror c π := by
  have curl {T t} (ht : Samples T t) :
      SpatialRepVec (fun i => zeta c π i (T i)) (vort (estimate c) t) := by
    obtain ⟨_, m, e⟩ := read ht
    rw [e]
    intro Y y _ hy
    exact (vrep_curl_of_jetNorm (fun _ _ hx => m trivial hx)
      (polyGrowth_scalePower _) (placed_jet hπ c T) (x := fun i => WithLp.toLp 2 (Y i)) hy).2
  refine ⟨hπ, ?_, ?_⟩
  · intro T t X x ht hx _
    exact curl ht trivial hx
  · intro T t X x ht hx
    have supp : PolySupport (fun i => zeta c π i (T i)) := by
      refine ⟨p.S 218, ?_⟩
      filter_upwards [Awake.rates, PanelTest.baseRun c hπ, length] with i ready h hl
      refine (h.played.strip.zeta_room h.reference.toModel _).trans
        (Metric.closedBall_subset_closedBall ?_)
      rw [hl]
      exact div_le_self (scalePower_pos ..).le (by norm_num)
    have cont : Ev i, Continuous (zeta c π i (T i)) := by
      filter_upwards [PanelTest.baseRun c hπ] with i h
      exact ((h.played.strip.zeta_good h.reference.toModel).smooth _).continuous
    rw [bs _ ht.mem]
    exact NearlyInternal.cBs_rep (curl ht) supp cont trivial hx

end

section
open NearlyInternal.Conv Cargo VX.Theater

lemma hit [Scale] {E : Type} {F : ℕ → Type} [Model E F] [NormedAddCommGroup E]
    {X : ∀ i, F i} {y : E} (a : ℝ)
    (h : ∀ b, a ≤ b → ValNear X y (‖cpowN b‖ ^ 2)⁻¹) :
    Represents X y := by
  obtain ⟨x, hx, -⟩ := h _ le_rfl
  refine ValNear.zero ⟨_, hx, ?_⟩
  refine ge_of_tendsto ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    Real.tendsto_exp_atTop).inv_tendsto_atTop ?_
  filter_upwards [Filter.eventually_ge_atTop a] with b hb
  obtain ⟨z, hz, d⟩ := h b hb
  rw [norm_cpowN, hz.eq hx] at d
  exact d

variable [p : Params]
wvariable Geometry Awake AmbientField.TrajectoryColumnBounds Afloat

/-- Call the pilot with every accuracy. The model itself is unchanged each time.
`price`: for this invitation the forecast does not change either. -/
lemma see_model {c k π} [PanelTest c] (hπ : Impulse π)
    (ha : Ev i, ChamberPersistence.Aboard (rig i).c (π i))
    (hg : Invitation.Granted scene Scenery.c Scenery.f π (wind c) (.known k (Cast.cue c)))
    {T t} (ht : Samples T t) :
    SpatialRepVec (fun i => placed c π i (T i)) (fun y => mass scene scene.actual k 0 (t, y)) := by
  intro Y y _ hy
  refine hit (p.B 998) (fun b hb => ?_)
  obtain ⟨M, fc, m⟩ := Mercury.film (s := fun i => (rig i).s)
    (Awake.persistent.mono fun _ h => h.models) Afloat.pilots hπ ha (PanelTest.tested (c := c))
    (represents_cpowN b) (PanelTest.proxy_self c hb) hg
  have price : M = mass scene scene.actual k 0 := fc.price
  rw [price] at m
  exact m (samples_iff.mp ht) hy

wvariable Aligned

omit [Awake] [Afloat] in
lemma known_winds (c k) :
    Invitation.Winds scene Scenery.f (.known k (Cast.cue c)) (wind c) := by
  intro T t Y ht x hx y hy
  have core : core t y := Geometry.active (Geometry.within ht) x hx _
  have here := Aligned.panel c (samples_iff.mpr ht) hy core.inside
  exact ⟨fun _ => here, fun _ => here⟩

end

open Cargo VX.Theater

wvariable Geometry Awake Aligned Minted AmbientField.TrajectoryColumnBounds
wvariable Cargo.Afloat Cast.Schedule
  Setting SmallCoins

/-- Representatives for every calibration, and registration giving a model
yielding exactly the adjusted variation at the level of representation.
Not yet moments — only pointwise. -/
public theorem reflection [NearlyInternal.ColKernelTheory] (c) [PanelTest c] :
    (∃ w, Version c w) ∧
    ∀ ⦃Z : (i : ℕ) → (rig i).panel.Knob⦄, Represents Z (Coins.bid c) →
      (Ev i, ‖Z i‖ ≤ (index i).P 856) ∧
        ∀ ⦃k : RepresentativeSequence ChamberPersistence.Booking⦄
          ⦃r : RepresentativeSequence ℝ⦄, (Ev i, (rig i).Visit (Z i) (k i) (r i)) →
          ∃ π : Launch, (Ev i, ChamberPersistence.Qualified
            (rig i).s (rig i).c (rig i).f (k i) (r i) (π i)) ∧
            Mirror c π := by
  obtain ⟨_, k, f⟩ := Cast.Schedule.feature c
  obtain ⟨version, curl, bs⟩ := read_feature f
  refine ⟨version, fun Z hz => ⟨?_, fun _ _ visit => ?_⟩⟩
  · let p : Params := inferInstance
    have lt := hz.eventually_lt ((SmallCoins.bid c).trans
      (Real.one_lt_exp_iff.mpr (p.B_pos 856)))
    exact lt.mono (fun _ h => h.le)
  · -- Mint on the known column.
    obtain ⟨π, q, aboard, load⟩ := Minted.issue hz visit f.column
    have hπ : Impulse π := by
      filter_upwards [q] with i h
      obtain ⟨_, _, p, _⟩ := h
      exact p.impulse
    refine ⟨π, q, mirror_of_placed hπ bs fun ht => ⟨_, ?_, curl _ ht.mem⟩⟩
    rw [funext (f.through ht.mem)]
    exact see_model hπ aboard ⟨f.column.valid, load, known_winds c k⟩ ht

end Reflection

end PressureFeedback.LocalControl.Cal

end

end OAI.MathematicalPhysics.NavierStokes
