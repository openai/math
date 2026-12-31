module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Bale
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Oculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Measuring flat footage for the weave (III RW, RZ.n1)

Fixed-time smooth representatives (SM reps hereafter), read at
times within the play including endpoints. From the Col estimates
we read all necessary raw prices including strain. Here for the
flat shots; in WeftStep for the wall itself.

For the weave we only need this spatial analysis. In particular:

* Rates include designated sharp regions and the coarse region all
  the way through the pasting collars.
* Uniform through all offsets (by periodicity), including for the
  muted footage.
* At zero offset the locations are secured for reading chamber
  fields. There we have actual raw embedding.
* No packet or Fourier estimates on the pasted wall are required
  in this step. We have those in flat coordinates, and `Loom` and
  the solver will reach them through the chart.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise

namespace PressureFeedback

open Analysis.AsymptoticField ChamberPackets IV Backstage
open scoped FastCol FastVector

/-! ## From Col prices to raw jets -/

namespace ChamberPackets.Backstage.Quote

variable [Scale] {R B : RepresentativeSequence ℝ} {r b : ℝ}

lemma one : Quote (fun _ => 1) 1 := ⟨0, (by rw [scalePower_zero]; rfl), Real.exp_zero.symm⟩

lemma positive (hr : Quote R r) : 0 < r := by
  obtain ⟨_, rfl, rfl⟩ := hr
  exact Real.exp_pos _

lemma mono (hr : Quote R r) (hb : Quote B b) (h : r ≤ b) (i) : R i ≤ B i := by
  obtain ⟨_, rfl, rfl⟩ := hr
  obtain ⟨_, rfl, rfl⟩ := hb
  exact scalePower_mono (Real.exp_le_exp.mp h) i

lemma rpow (hr : Quote R r) (s : ℝ) : Quote (fun i => R i ^ s) (r ^ s) := by
  obtain ⟨u, rfl, rfl⟩ := hr
  exact ⟨_, funext fun i => (Real.rpow_mul (Scale.pos i).le u s).symm, (Real.exp_mul _ _).symm⟩

lemma pow (hr : Quote R r) (k : ℕ) : Quote (fun i => R i ^ k) (r ^ k) := by
  simpa only [Real.rpow_natCast] using hr.rpow (k : ℝ)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
  {f : CEu 3 → Y} {F : ∀ i, R3 → Y₀ i} {S : Set (CEu 3)} {X : RepresentativeSequence R3} {x : CEu 3}
  (m : SMRepOn F f S) (op : IsOpen S) (here : x ∈ S) (hx : VRep X x)
include m op here hx

/-- On a quoted scale, read jets from the Col bound, leaving
a strict margin in the target budget. The hypothesis takes the Col
jet bound on derivatives themselves: we can use prices written on
Vc3, even though Model for spatial representatives uses CEu. -/
lemma read {a : ℝ} {k : ℕ} (hb : Quote B b) (hr : Quote R r)
    (bound : ∀ vs, (∀ v ∈ vs, v ∈ Metric.closedBall 0 r) → ‖cds univ vs f x‖ ≤ a)
    (cheap : a < b) : Ev i, JetBoundAt k 1 (R i) (F i) (X i) (B i) := by
  obtain ⟨u, rfl, rfl⟩ := hr
  obtain ⟨v, rfl, rfl⟩ := hb
  obtain ⟨z, hz, hv⟩ := exists_between (max_lt cheap (Real.exp_pos _))
  obtain ⟨hz, hp⟩ := max_lt_iff.mp hz
  refine (SMRepOn.cjet_iff_jetAt m op here hx 1).mp ?_ k v ((Real.log_lt_iff_lt_exp hp).mpr hv)
  rw [Real.exp_log hp]
  refine ⟨⟨_, op, here, m.regOn⟩, fun vs hv => (bound _ ?_).trans hz.le⟩
  simpa only [Metric.mem_closedBall, dist_zero_right]

/-- Or read at unit scale, paying for the dilation. -/
lemma atOne {a : ℝ} {k : ℕ} (hb : Quote B b)
    (bound : ∀ vs, (∀ v ∈ vs, v ∈ Metric.closedBall 0 r) → ‖cds univ vs f x‖ ≤ a)
    (cheap : 0 < r ∧ r ≤ 1 ∧ a < b / r⁻¹ ^ k) :
    Ev i, JetBoundAt k 1 1 (F i) (X i) (B i) := by
  obtain ⟨R, q⟩ := exists_of_pos cheap.1
  filter_upwards [read m op here hx (k := k) (hb.div (q.inv.pow k)) q bound cheap.2.2] with i h
  have h' := h.scale ((one_le_inv₀ (q.pos i)).mpr (q.mono one cheap.2.1 i))
  rwa [inv_mul_cancel₀ (q.pos i).ne', mul_div_cancel₀ _ ((q.inv.pow k).pos i).ne'] at h'

end ChamberPackets.Backstage.Quote

namespace Cage

/-! ## The raw data and supplies -/

section

variable [Scale] [Params] [ReelClock] [RawSet] [PhysicalCascade.Almanac]

/-- Use the handoff play, nominal shots and chamber seal. -/
def bale (i : ℕ) : Bale :=
  ⟨bills i, RawSet.v i, ReelClock.a i, ReelClock.b i, PhysicalCascade.D i, PhysicalCascade.dRad i⟩

/-- The raw footage is measured; the castle runs on the sheet. -/
class Supply [Castle] : Prop where
  measured : Ev i, (bale i).Measured
  sheet : Ev i, (bale i).Sheet (Castle.ω i)

end

/-! ## Reading derivatives -/

section

variable [Scale]

section

variable {W : RepresentativeSequence (R3 → R3)} {w : AsymptoticVector3 → AsymptoticVector3}
  {S : Set AsymptoticVector3} {X : RepresentativeSequence R3}
  {x : AsymptoticVector3} {B : RepresentativeSequence ℝ} {b : ℝ}

lemma volume_model (m : SMVOn W w S) (op : IsOpen S) :
    SMRepOn (fun i v => (fderiv ℝ (W i) v).det)
      (fun v : CEu 3 => (jacobianWithin univ w v).det) S := by
  simp_rw [det_eq]
  exact (m.jacobian_open op).det

/-- If volume-preserving in Col then the volume discrepancy is
rapid, even measured in unscaled jets. -/
lemma discrepancy (m : SMVOn W w S) (op : IsOpen S) (here : x ∈ S) (hx : VRep X x)
    (h : ∀ v ∈ S, (jacobianWithin univ w v).det = 1) (q : Quote B b) (k : ℕ) :
    Ev i, JetBoundAt k 1 1 (fun v => (fderiv ℝ (W i) v).det - 1) (X i) (B i) :=
  Quote.read (((volume_model m op).sub .one).congr (v := fun _ => 0)
    (fun _ hv => (sub_eq_zero.mpr (h _ hv)).symm))
    op here hx q .one (JetBound.const _).bound (norm_zero.trans_lt q.positive)

end

/-! ## Dates and chamber seals -/

variable [ReelClock]

/-- Time in the play, unclipped. -/
structure Date (T : RepresentativeSequence ℝ) (t : 𝓡) : Prop where
  rep : Represents T t
  plays : Ev i, T i ∈ play i

section
variable [ReelClock.OK] {T : RepresentativeSequence ℝ} {t : 𝓡}

lemma Date.mem (d : Date T t) : t ∈ ReelClock.span :=
  (At.of_interval d.rep d.plays).mem

lemma Date.start : Date ReelClock.a ReelClock.ent :=
  ⟨ReelClock.OK.represents_a, ReelClock.OK.times.mono fun _ h => ⟨le_rfl, h.2.1.le⟩⟩

lemma date (h : Ev i, T i ∈ play i) : ∃ t, Date T t := by
  obtain ⟨t, k⟩ := time_shadow T
  exact ⟨t, Represents.congr k (h.mono fun _ hi => clip_eq hi), h⟩
end

variable [Params] [PhysicalCascade.Almanac]

lemma Date.wakes [Handoff] {T t} (d : Date T t) : Ev i, T i ∈ PhysicalCascade.wakes i := by
  filter_upwards [d.plays, Handoff.shape] with i hp hs
  exact ⟨hs.1.trans hp.1, hp.2.trans_eq (congrFun Handoff.finish i)⟩

/-! ## Reading the entrance and play at zero offset -/

open Inventory RawSet

variable [Inventory] [RawSet]

/-- Zero-offset flat placement. -/
abbrev project (t : 𝓡) := fun x => y.Y (t, x, 0)

namespace Date

variable [Released] [ReelClock.OK] {T : RepresentativeSequence ℝ} {t : 𝓡}

omit [PhysicalCascade.Almanac] in
lemma zero (d : Date T t) :
    Reading (fun i => (v i).full) y l.η T t 0 0 :=
  (readings d.rep d.mem (.of_represents .zero)).1

lemma model (d : Date T t) :
    SMVOn (fun i => (bale i).y (T i)) (project t) Backstage.outer :=
  d.zero.y

end Date

omit [PhysicalCascade.Almanac] [RawSet] in
lemma det_projection [Inventory.OK] {t} (ht : t ∈ ReelClock.span)
    (β) {x} (hx : x ∈ Backstage.outer) : (y.F (t, x, β)).det = 1 :=
  (OK.ready.look.cost _ ⟨OK.inside ht, outer_sub hx, trivial⟩).jac

omit [PhysicalCascade.Almanac] [RawSet] in
lemma project_immersion [Inventory.OK] {t} (ht : t ∈ ReelClock.span)
    (x) (hx : x ∈ Backstage.outer) : Function.Injective (fderiv 𝓡 (project t) x) :=
  (bijective_fderiv_of_det ((det_projection ht 0 hx).symm ▸ one_ne_zero)).1

/-! ## Outer labels -/

variable [Released]

lemma mark_model :
    SMRep (fun i => (bale i).v.C.mark) (show CEu 3 → 𝓡 from s.C) :=
  Released.plays.window.C.comp_univ CEu.toVc_smooth

lemma capture_aperture {X : RepresentativeSequence R3} {A : ℝ} {a b : 𝓡}
    (h : Ev i, (bale i).v.C.mark (X i) ≤ A)
    (ha : Represents (fun _ => A) a) (small : A ≤ 0.8) (hab : a < b) :
    ∃ x ∈ aperture b, VRep X x := by
  obtain ⟨x, hx⟩ := captureMark (h.mono fun _ hi => hi.trans small)
  exact ⟨x, ((mark_model.repOn trivial hx).le ha h).trans_lt hab, hx⟩

lemma capture_spare {X : RepresentativeSequence R3} (h : Ev i, X i ∈ (bale i).spare) :
    ∃ x ∈ Backstage.outer, VRep X x :=
  capture_aperture (h.mono fun i hi => (show (v i).C.mark (X i) < 0.66 from hi).le)
    (Represents.ofScientific ..) (by norm_num) (by norm_num)

lemma cut_model (m : ℝ) :
    SMRep (fun i => (bale i).cut m)
      (fun x : CEu 3 => cstep (fixed m - 20 * s.C x)) :=
  sm_cstep.comp_univ ((SMRepOn.const (represents_fixed _)).sub
    ((SMRepOn.const (Represents.natCast 20)).mul mark_model))

end

open HarmonicTransfer Inventory RawSet
open VR (bill price tol Footage labJac)

/-! ## Muting

The strain and vorticity prices are for a *product*. First transport
these products by the small twist, then pay for errors. This avoids
separately estimating two large factors for the main term.
-/

section

private structure Estimate [Scale] [Params] (z : Footage)
    (η : AsymptoticVector3 × VR.Ang → AsymptoticVector3) (p : VR.Pt) : Prop where
  det : ‖(z.F p).det - 1‖ < 1
  jac : ‖z.F p‖ ≤ price
  inv : ‖(z.F p)⁻¹‖ ≤ price
  strain : ‖labJac z.dot p * (z.F p)⁻¹‖ ≤ stretch
  vorticity : ‖z.F p *ᵥ η p.2‖ ≤ stretch

wvariable FarApart Inventory.OK Display

private lemma nominal {p : VR.Pt} (ht : p.1 ∈ ReelClock.span) (hx : p.2.1 ∈ Ω) :
    Estimate y l.η p := by
  have h := OK.ready.look
  have t := OK.inside ht
  have c := h.cost p ⟨t, hx, trivial⟩
  have d := h.depth _ t
  exact ⟨by simp [c.jac], c.F, by trop [c.inverse, d.2],
    Display.speed ht hx _, Display.small ht hx _⟩

wvariable Released
attribute [local trop_rule] norm_matMul_le norm_mulVec_le

private lemma muted {p : VR.Pt} (ht : p.1 ∈ ReelClock.span) (hx : p.2.1 ∈ Ω) :
    Estimate y.mute l.muted p := by
  have n := nominal ht hx
  have hp : p ∈ VR.scope I Ω := ⟨OK.inside ht, hx, trivial⟩
  have s := static_ticket hp
  obtain ⟨_, t, it⟩ := s.twisted
  have gap : price * tol ≤ stretch := by tfast
  refine ⟨s.det_near, ?_, ?_, ?_, ?_⟩
  · rw [s.F]
    trop [t, n.jac]
  · trop [s.inverse, s.depth.2]
  · rw [s.F, Matrix.mul_inv_rev, ← mul_assoc,
      ← sub_add_cancel (labJac y.mute.dot p) (labJac y.dot p), add_mul]
    trop [Released.mute.dF _ hp, n.inv, n.strain, gap, it]
  · rw [s.F, ← Matrix.mulVec_mulVec, ← sub_add_cancel (l.muted p.2) (l.η p.2), Matrix.mulVec_add]
    trop [Released.mute.diff p.2, n.jac, n.vorticity, gap, t]

end

/-! ## Reading prices -/

private lemma oriented [Scale] {d : 𝓡} (g : ‖d - 1‖ < 1) : 0.9 < d := by
  apply (sub_lt_sub_iff_left 1).mp
  refine col_lt (by norm_num) ?_
  rw [norm_sub_rev]
  norm_num
  trop [g]

section

wvariable Released

private lemma bright {X x} (hx : VRep X x)
    (h : Ev i, X i ∈ ((v i).A.zone 1000 ∪ (v i).B.zone 1000)) :
    s.A x ≤ 0.8 ∨ s.B x ≤ 0.8 :=
  (holds_or.mp h).imp (fun g => (collarA.trap hx g).trans (by norm_num))
    (fun g => (collarB.trap hx g).trans (by norm_num))

wvariable Inventory.OK FarApart
variable [PhysicalCascade.Almanac]

private lemma reading_price {shot z η T t B β X x} (r : Reading shot z η T t B β)
    (hx : VRep X x) (ti : t ∈ I) (o : x ∈ Backstage.outer)
    (c : Estimate z η (t, x, β)) (f : Focus z η) :
    Ev i, (bale i).Price (shot i) (T i) (B i) (X i) := by
  have op := open_aperture 0.7
  have j : MRep _ (z.F (t, x, β)) := SMVOn.fderiv r.y op o hx
  have oriented := oriented c.det
  have i := j.inverse (lt_trans (by norm_num) oriented).ne'
  have d := (Represents.ofScientific ..).lt j.det oriented
  have q := Quote.cost 878.1
  have money : price < bill 878.1 := by tfast
  have w := (Quote.cost 700).rpow 1.10
  have margin : stretch < bill 700 ^ (1.10 : ℝ) := by tfast
  have a := q.matrix j (c.jac.trans_lt money)
  have b := q.matrix i (c.inv.trans_lt money)
  have s := w.matrix ((SMVOn.fderiv r.dot op o hx).comp i) (c.strain.trans_lt margin)
  have v := w.vector (j.apply (r.eta.repOn trivial hx)) (c.vorticity.trans_lt margin)

  -- Through the active regions we can read sharp jets.
  by_cases h : Ev i, X i ∈ (bale i).live 1000
  · have cheap : 0 < sharpRate⁻¹ ∧ sharpRate⁻¹ ≤ 1 ∧ fee < bill 878.1 / sharpRate⁻¹⁻¹ ^ 801 :=
      ⟨by tfast, by tfast, by tfast⟩
    have sharp := f.sharp ti (outer_sub o) (bright hx h) β
    have y := Quote.atOne r.y op o hx q sharp.1.bound cheap
    have dy := Quote.atOne r.dot op o hx q sharp.2.bound cheap
    have e := Quote.atOne r.eta isOpen_univ trivial hx q (f.eta x β).bound cheap
    internal k [d, a, b, s, v, y, dy, e]
    exact ⟨d.le, a, b, s, v, fun _ => ⟨y, dy, e⟩⟩
  · replace h := holds_not.mpr h
    internal k [d, a, b, s, v, h]
    exact ⟨d.le, a, b, s, v, fun hk => (h hk).elim⟩

end

/-! ## Flat-label statements -/

section
wvariable FarApart Inventory.OK Released
variable [PhysicalCascade.Almanac]

private lemma cuts (m : ℝ) :
    Ev i, JetBoundOn 801 1 1 ((bale i).cut m) (bale i).spare (bale i).baseCost := by
  unfold JetBoundOn
  nonstandard
  intro X h
  obtain ⟨x, -, hx⟩ := capture_spare h
  have j : JetBound (Metric.closedBall 0 (bill 600)⁻¹)
      (fun z => cstep (fixed m - 20 * s.C z)) x 1 := by
    have z := OK.ready.patch.screen.c_mark.jet x
    refine (cjet_cstep _).comp_ball ?_
    exact ((JetBound.const (fixed m)).sub
      ((JetBound.const (20 : 𝓡)).mul (z.mono_set fun _ h =>
        mem_closedBall_zero_iff.mp h))).mono (max_le (norm_fixed_le m) (by simp))
  exact Quote.atOne (cut_model m) isOpen_univ trivial hx (Quote.cost _) j.bound
    ⟨by tfast, by tfast, by tfast⟩

wvariable ReelClock.OK Meter

private lemma coarse {T t} (d : Date T t) :
    Ev i, JetBoundOn 801 1 (bale i).coarse ((bale i).y (T i)) (bale i).spare (bale i).baseCost := by
  unfold JetBoundOn
  nonstandard
  intro X h
  obtain ⟨x, o, hx⟩ := capture_spare h
  have j := Meter.coarse (OK.inside d.mem) (outer_sub o)
  have q : Quote (fun i => (bale i).coarse) VR.rough⁻¹ := by
    unfold VR.rough
    rw [mul_comm, Real.exp_mul]
    exact ((Quote.cost 1000).rpow _).inv
  exact Quote.read d.model (open_aperture _) o hx (Quote.cost _) q j.bound (by tfast)

end

section
wvariable ReelClock.OK Inventory.OK Released FarApart
  Slots Security Display PhysicalCascade.Echo Handoff

private lemma home {T t} (d : Date T t) :
    Ev i, ∀ x ∈ (bale i).spare,
      ‖(bale i).y (T i) x‖ ≤ (bale i).p.low 420 ∧
      0.98 ≤ (bale i).D (T i) ((bale i).y (T i) x) := by
  nonstandard
  intro X h
  obtain ⟨x, o, hx⟩ := capture_spare h
  have n := (Display.place d.mem (outer_sub o)).inside (Slots.span_d d.mem)
  have y : VRep _ (project t x) := d.model.repOn o hx
  constructor
  · exact (y.eventually_lt (n.1.trans_lt (by tfast))).mono fun _ h => h.le
  · have r : Represents (fun _ => 0.98) (0.98 : 𝓡) := Represents.ofScientific ..
    exact (r.lt (PhysicalCascade.Echo.d d.rep y d.wakes)
      (lt_of_lt_of_le (by norm_num) n.2)).mono fun _ h => h.le

end

section
wvariable ReelClock.OK Inventory.OK Released
variable [PhysicalCascade.Almanac]

private lemma injective {T t} (d : Date T t) :
    Ev i, InjOn ((bale i).y (T i)) (bale i).spare := by
  exact d.model.eventually_injOn (open_aperture _)
    ((OK.ready.look.inj (OK.inside d.mem) 0).mono outer_sub)
    (project_immersion d.mem) (fun _ => capture_spare)

wvariable Meter FarApart Display

/-- Both shots at all offsets, and determinant jets on the full shot. -/
private lemma pairs {T t} (d : Date T t) :
    Ev i, ∀ β x, x ∈ (bale i).spare → (bale i).Pair (T i) β x := by
  nonstandard
  intro B X h
  obtain ⟨x, o, hx⟩ := capture_spare h
  obtain ⟨β, w⟩ := wrap B
  obtain ⟨f, m, _⟩ := readings d.rep d.mem w
  have ti := OK.inside d.mem
  have xΩ := outer_sub o
  have p := reading_price f hx ti o (nominal d.mem xΩ) Meter.full
  have q := reading_price m hx ti o (muted d.mem xΩ) Meter.muted
  have det := discrepancy f.y (open_aperture _) o hx
    (fun _ h => det_projection d.mem β h)
    (((Quote.cost 1000).pow 100).inv) 800
  internal i [p, q, det]
  exact ⟨p, q, det⟩
end

theorem measure :
    WStep (FarApart Slots ReelClock.OK Handoff PhysicalCascade.Echo
      Inventory.OK Inventory.Released Meter Display Security) (Castle : Supply) := by
  filter_upwards [provided_ready] with p ready
  intros
  have cues : Ev i, ∀ t ∈ play i, (bale i).Cue t := by
    nonstandard
    intro T h
    obtain ⟨t, d⟩ := date h
    filter_upwards [pairs d, coarse d, injective d, home d] with i pair jet inj through
    exact ⟨pair, jet, inj, through _⟩
  have m : Ev i, (bale i).Measured := by
    filter_upwards [ReelClock.OK.times, ready, Released.plays.ok, cues, cuts 8, cuts 10]
      with i times bank ok cue c8 c10
    refine ⟨times.1, times.2.1, times.2.2, ?_, bank, ok, c8, c10, fun {t} => cue t⟩
    exact ⟨scalePower_mono (by tfast) _, scalePower_mono (by tfast) _⟩
  obtain ⟨w, s⟩ := (m.mono fun _ mi => mi.sheet).choice
  let : Castle := ⟨w⟩
  exact ⟨this, m, s⟩

end Cage
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
