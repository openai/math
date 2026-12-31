module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.DriveProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Bureau
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.RIEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Estimates
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.InducedField
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellVector
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.NormEstimates.Absorption


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion.Gap

open Analysis.AsymptoticField Set StressInverse MovingDomain Motor
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

variable (d : ProbeBudget)

abbrev mark := MovingDomain.fibre d.K d.launch
abbrev core := d.U ×ˢ mark d
abbrev sea := d.U ×ˢ d.omega

/-- Roughest cap all the way. -/
def chart : MovingDomain.Ledger AsymptoticVector3 := ⟨d.clock, fun _ => d.L.cap d.launch, sea d⟩

variable [Return.Baseline]

abbrev Ready (x g) := Steers d x g d.U d.omega (mark d)

/-- Climate and its rough-placement counterpart. -/
structure Survey (R : Vec) : Prop where
  climate : d.Climate
  vacuum : MovingDomain.Inside d.D (core d) (MovingDomain.curlY d.Y (MovingDomain.dot d.Y))
  move : MovingDomain.Move (sea d) R
  agree : EqOn R d.Y d.eraLedger.dom
  safe : ∀ p ∈ sea d, Repinning.Safe p.1 (R p)
  ribbon : Geo.Ribbon (chart d) R d.tier.G d.tier.resolution
  increment : ∀ p ∈ sea d, ∀ v, ‖(chart d).cap p.1 v‖ < 1 →
    ‖R (p.1, p.2 + v) - R p‖ ≤ (Return.fee 268)⁻¹

/-- Outcome on the rough chart: a new motion with a tiny displacement,
canonical launch positions, and full equations under the reference
hypothesis. Includes its glow at all observations. -/
structure Crossing (R : Vec) (x : Pose) (g : Stress) : Prop where
  start : EqOn (MovingDomain.freeze (ferry d R x) d.launch) (MovingDomain.freeze R d.launch) d.omega
  era : EqOn (ferry d R x) (Motor.root d x.v) d.eraLedger.dom
  safe : ∀ p ∈ sea d, Repinning.Safe p.1 (ferry d R x p)
  position : MovingDomain.LineExtensionBound (chart d) (ferry d R x - R) (Real.exp (-p.B 824))
  velocity : MovingDomain.LineExtensionBound (chart d)
    (MovingDomain.dot (ferry d R x) - MovingDomain.dot R) (Real.exp (-p.B 824))
  runs {H a} :
    MovingDomain.Euler (sea d) (core d) R (H ∘ MovingDomain.along R) 0 →
    MovingDomain.Starts (sea d) R (MovingDomain.dot R) d.launch (vertical a) →
    NonlinearStack.Glue.Active d.U d.omega d.launch (core d)
      (H + Function.uncurry x.b.incident) (ferry d R x) g (vertical (a + x.p)) 0 ∧
      MovingDomain.glow (sea d) (ferry d R x) (MovingDomain.dot (ferry d R x)) =
        MovingDomain.glow (sea d) R (MovingDomain.dot R) + MovingDomain.glow d.D d.Y x.v

end PressureFeedback.FinalInsertion.Gap

namespace PressureFeedback.StressInverse.ProbeBudget.Climate

/-! ### Permanent marker geometry -/

open Analysis.AsymptoticField Set MovingDomain FinalInsertion.Gap
open scoped FastCol

variable [Scale] [Params] {d : ProbeBudget}
variable (h : d.Climate)
include h

lemma sea_sub : d.D ⊆ sea d :=
  fun _ hp => ⟨h.time hp, h.layout.sub _ (h.time hp) hp⟩

lemma era_sea : d.eraLedger.dom ⊆ sea d :=
  fun _ hp => h.sea_sub (h.era_sub hp.1 hp.2)

lemma mark_era : MovingDomain.Inset d.era (mark d) := h.layout.inlage.slice _

lemma core_era : core d ⊆ d.eraLedger.dom := prod_mono Subset.rfl h.mark_era.sub

lemma sea_inlage : MovingDomain.Inlage d.U (sea d) (core d) :=
  Inlage.prod h.open_U h.open_omega
    (h.mark_era.left (h.layout.sub _ h.timing.start))

lemma mark_shift {x y : AsymptoticVector3} (hs : ‖y - x‖ ≤ d.tier.speed⁻¹)
    (hx : x ∈ mark d) : y ∈ mark d :=
  add_sub_cancel x y ▸ h.layout.stable (d.launch, x) hx _ hs

lemma mark_closed : IsClosed (mark d) := by
  refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun x hx =>
    ⟨d.tier.speed⁻¹, inv_pos.mpr (Real.exp_pos _), fun y hy hmem => hx (h.mark_shift ?_ hmem)⟩)
  rw [← dist_eq_norm, dist_comm]; exact le_of_lt hy

lemma chart_OK : (chart d).OK where
  clock := h.clock
  time hp := hp.1
  mem {p _} hp he :=
    let hs := h.timing.act_days.1
    ⟨h.clock.mem hp.1 he.1, h.ok.mem (p := (d.act, p.2)) hp.2
      ⟨h.clock.refl hs, h.epoch.narrowest hs he.2⟩⟩
  cap_eq _ _ := rfl
  linear _ := h.ok.linear h.timing.start
  upper := h.ok.upper.imp fun _ b _ _ => b _ h.timing.start
  lower := h.ok.lower.imp fun _ b _ _ => b _ h.timing.start

lemma chart_epoch : Epoch (chart d) d.launch d.launch ∅ :=
  .fixed h.chart_OK h.timing.start h.timing.ord rfl fun _ _ => rfl

end PressureFeedback.StressInverse.ProbeBudget.Climate

end


noncomputable section
namespace PressureFeedback.FinalInsertion.Gap

open Analysis.AsymptoticField Set StressInverse MovingDomain Motor
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

variable {S K : Set ST} {Y v w : Vec}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Move.inside_swirl
    (m : MovingDomain.Move S Y) (hv : RegularOn v S)
    (h : MovingDomain.Inside S K (MovingDomain.curlY Y v)) :
      MovingDomain.Inside S K (MovingDomain.swirl Y v) :=
  h.of_imp fun _ hp => (m.swirl_zero_iff (hv.regAt (m.nhds hp)) hp).mpr

/-- Test the linearized law on the vorticity marker. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Current.delta
    {f : Vec}
    (u : MovingDomain.Current S K Y v w) (gap : IsOpen (S \ K))
    (vac : MovingDomain.Inside S K (MovingDomain.curlY Y (MovingDomain.dot Y)))
    (force : RegularOn f S) (inside : MovingDomain.Inside S K f)
    (eqn : ∀ p ∈ S, p ∈ K → MovingDomain.curlY Y
      (MovingDomain.recoil Y v) p = MovingDomain.curlY Y f p) :
    MovingDomain.Delta S K Y v w f := by
  refine ⟨u, force, fun p hp => ?_⟩
  by_cases h : p ∈ K
  · exact eqn p hp h
  rw [← u.move.dot_swirl_drive_iff u.reg (force.regAt (u.move.nhds hp)) hp]
  have drive : MovingDomain.Inside S K (MovingDomain.swirlDrive Y v) :=
    vac.of_imp fun _ _ h => by rw [MovingDomain.swirlDrive, h, map_zero]
  have a := Move.inside_swirl u.move u.reg u.inside
  have b := Move.inside_swirl u.move ((u.move.reg_swirlDrive u.reg).add force)
    ((drive.add inside).curlY gap)
  exact ((a.cd gap _).eq_zero hp h).trans (b.eq_zero hp h).symm

variable [Params] {d : ProbeBudget}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Climate.open_gap
    (c : d.Climate) (op : IsOpen S)
    (hs : S ⊆ sea d) : IsOpen (S \ core d) := by
  have e : S \ core d = S \ Prod.snd ⁻¹' mark d :=
    ext fun _ => ⟨fun ⟨m, n⟩ => ⟨m, fun k => n ⟨(hs m).1, k⟩⟩, fun ⟨m, n⟩ => ⟨m, fun k => n k.2⟩⟩
  exact e.symm ▸ op.sdiff (c.mark_closed.preimage continuous_snd)

end

/-- Local recovery of a spatial derivative. -/
lemma recover {L : MovingDomain.Ledger AsymptoticVector3} {f : Vec}
    (ok : L.OK) (h : MovingDomain.HasLineExtensionBound L f)
    {p} (hp : p ∈ L.dom) {v} (hv : ‖L.cap p.1 v‖ ≤ 1)
    {B} (bound : ∀ s : 𝓡, ‖s‖ < 1 → p + s • (0, v) ∈ L.dom →
      ‖f (p + s • (0, v))‖ ≤ B) :
    ‖dirDerivWithin univ (0, v) f p‖ ≤ B := by
  obtain ⟨A, hf⟩ := h
  have d : (0, v) ∈ L.dirs p.1 := ⟨norm_zero.trans_le (ok.clock.pos (ok.time hp)).le, hv⟩
  have stay {s} hs := ok.mem hp (ok.same_dirs hp d (a := s) hs)
  have k : JetBound {(0, v)} f (p + (0 : 𝓡) • (0, v)) B := by
    refine (hf.reg ok.sheet).interp_segment ok.open_dom (fun _ _ hs => stay hs)
      (B := A) ?_ (fun s _ hs => bound s hs (stay hs)) _ le_rfl (by simp)
    intro s _ hs
    apply (hf.cjet_ledger ok (stay hs)).mono_set
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    exact singleton_subset_iff.mpr d
  rw [zero_smul, add_zero] at k
  exact k.bound [(0, v)] (by simp)

variable [par : Params] [HarmonicTransfer.FarApart] [Return.Baseline]

namespace Ready
variable {d : ProbeBudget} (c : d.Climate) {x : Pose} {g : Stress} (h : Ready d x g)

/-! ### The stress on the expanding side -/

include c h
variable [Motorway]

lemma slid_core : MovingDomain.Inside d.D (core d) (slide d x.v g) := by
  have into := c.layout.sub _ c.timing.start
  exact (h.mild.slide_inside c into h.inside).mono c.sea_sub

lemma slid : RegularOn (slide d x.v g) d.D := by
  have r := (h.mild.ride c).drift
  have reg : RegularOn (slide d x.v g) d.eraLedger.dom :=
    (h.grease.comp r.P.reg_along (fun _ hp => c.era_sea (r.mapsBack hp))).congr
      fun _ hp => ite_eq_left hp.2
  have s := h.slid_core c
  have hi : MovingDomain.Inlage d.U d.eraLedger.dom (core d) :=
    Inlage.prod c.open_U c.open_era c.mark_era
  apply RegularOn.congr ((hi.reg_indicator reg (s.mono (fun _ hp => c.era_sub hp.1 hp.2))).mono
    c.layout.inlage.world)
  intro p hp
  by_cases he : p ∈ d.eraLedger.dom
  · rw [indicator_of_mem he]
  rw [indicator_of_notMem he]
  exact s.eq_zero hp fun m => he (c.core_era m)

lemma equation :
    MovingDomain.Delta d.D d.K d.Y x.v (d.incident x.b)
      (vortex d.Y x.v - MovingDomain.sdivY d.Y (slide d x.v g)) := by
  obtain ⟨_, b⟩ := h.settlement
  simpa only [add_zero] using
    ((Rental.linear_iff (F := 0) c (.const _) (h.slid c)).mp ⟨h.valid, b⟩).1

end Ready

/-! ### Contraction in the gap -/

open Filter Topology

omit [Return.Baseline] in
/-- If the covector inside a label curl is bounded by B in the gap,
the derivative there costs at most the inverse tiny-shift radius
`speed`. -/
lemma label_gap {d : ProbeBudget} (c : d.Climate) {q : Vec}
    (hf : MovingDomain.HasLineExtensionBound d.L q)
    {B} (pos : 0 ≤ B)
    (bound : ∀ p ∈ d.D, p.2 ∉ mark d → ‖q p‖ ≤ B)
    {p} (hp : p ∈ d.D) (hx : p.2 ∉ mark d) :
    ‖MovingDomain.labelCurl q p‖ ≤ d.tier.speed * B := by
  have big : 0 < d.tier.speed := Real.exp_pos _
  let a := Geo.rod d.tier.speed⁻¹
  have ha : ‖a‖ = d.tier.speed⁻¹ := Geo.norm_rod (inv_pos.mpr big)
  rw [MovingDomain.labelCurl_eq]
  apply (norm_axial_le _).trans
  refine (Matrix.norm_le_iff (mul_nonneg big.le pos)).mpr fun i j => ?_
  have hv : ‖d.L.cap p.1 (a • asymptoticUnitVec j)‖ ≤ 1 := by
    rw [(c.ok.linear (c.time hp)).map_smul, norm_smul, ha, inv_mul_le_iff₀ big, mul_one]
    exact (c.cap_asymptoticUnitVec j _ (c.time hp)).trans (by ratify d.tier [])
  rw [MovingDomain.frame_apply ((hf.loan.reg c.ok.sheet).regAt (c.move.nhds hp))]
  refine (norm_le_pi_norm _ _).trans ?_
  rw [← inv_mul_le_iff₀ big, ← ha, ← norm_smul, ← dirDerivWithin_smul_dir]
  simp only [Prod.smul_mk, smul_zero]
  apply recover c.ok hf hp hv
  intro s hs hm
  apply bound _ hm
  intro hx'
  refine hx (c.mark_shift ?_ hx')
  rw [norm_sub_rev, Prod.snd_add, add_sub_cancel_left, Prod.smul_snd,
    norm_smul, norm_smul, norm_asymptoticUnitVec, mul_one, ha]
  exact mul_le_of_le_one_left (inv_pos.mpr big).le hs.le

namespace Ready
variable [Motorway] {d : ProbeBudget} {R : Vec} (s : Survey d R)
variable {x : Pose} {g : Stress} (h : Ready d x g)
include s h

lemma homogeneous {p} (hp : p ∈ d.D) (hx : p.2 ∉ mark d) :
    MovingDomain.dot (MovingDomain.swirl d.Y x.v) p = MovingDomain.swirl d.Y (vortex d.Y x.v) p := by
  have c := s.climate
  have op := c.open_gap c.move.isOpen c.sea_sub
  rw [(h.equation c).dot_swirl hp]
  apply MovingDomain.labelCurl_congr
  filter_upwards [op.eventually_mem (show p ∈ d.D \ core d from ⟨hp, fun k => hx k.2⟩)] with q hq
  simp only [MovingDomain.oneForm, Pi.sub_apply, MovingDomain.swirlDrive, s.vacuum.eq_zero hq.1 hq.2,
    ((h.slid_core c).sdivY (Y := d.Y) op).eq_zero hq.1 hq.2, map_zero, sub_zero, zero_add]

/-- Bounding residual vorticity in the gap. -/
def Dry (d : ProbeBudget) (x : Pose) (B : ℝ) : Prop :=
  ∀ p ∈ d.D, p.2 ∉ mark d → ‖MovingDomain.curlY d.Y x.v p‖ ≤ B

lemma derivative {B : ℝ} (b : 0 ≤ B) (bound : Dry d x B)
    {p} (hp : p ∈ d.D) (hx : p.2 ∉ mark d) :
    ‖MovingDomain.dot (MovingDomain.swirl d.Y x.v) p‖ ≤
      d.tier.speed * (d.tier.resolution * (tiny * B)) := by
  have c := s.climate
  rw [h.homogeneous s hp hx]
  let hw := h.mild.loan
  have f := c.belt.jac.transpose
  have q : MovingDomain.HasLineExtensionBound d.L (MovingDomain.oneForm d.Y (vortex d.Y x.v)) :=
    (f.mulVec (hw.cross (c.curl hw))).filed
  refine label_gap c q (mul_nonneg f.nonneg (mul_nonneg hw.nonneg b)) ?_ hp hx
  intro p hp hx
  apply (norm_mulVec_le ..).trans
  exact mul_le_mul (f.bound hp)
    ((norm_crossProduct_le ..).trans (mul_le_mul (hw.bound hp) (bound p hp hx)
      (norm_nonneg _) hw.nonneg))
    (norm_nonneg _) f.nonneg

lemma improve {B : ℝ} (b : 0 < B) (bound : Dry d x B) :
    Dry d x (d.tier.resolution * (d.tier.speed * (d.tier.resolution * (tiny * B)))) := by
  intro p hp hx
  have c := s.climate
  have v := h.valid.current.reg
  have inside := Move.inside_swirl c.move v h.valid.current.inside
  have f := c.belt.jac
  have pos := mul_nonneg (a := d.tier.speed) (Real.exp_pos _).le
    (mul_nonneg f.nonneg (mul_nonneg h.mild.pos.le b.le))
  rw [← c.move.frame_swirl (v.regAt (c.move.nhds hp)) hp]
  refine (norm_mulVec_le ..).trans
    (mul_le_mul (f.bound hp) ?_ (norm_nonneg _) f.nonneg)
  refine ProbeBudget.Ride.trace_blank c.layout.inlage (c.move.reg_swirl v) inside
    (c.timing.norm_sub (c.time hp) c.timing.start)
    (c.timing.ord.uIcc_subset c.timing.start (c.time hp)) hp pos ?_
    (fun _ _ hq => h.derivative s b.le bound hq hx)
  exact fun hq => by rw [inside.eq_zero hq hx, norm_zero]; exact pos

/-- No vorticity leaks into the gap at a solution. -/
theorem permanent : MovingDomain.Inside d.D (core d) (MovingDomain.curlY d.Y x.v) := by
  suffices Dry d x 0 from
    fun p hp hn => ⟨s.climate.time hp,
      by_contra fun hx => (norm_pos_iff.mpr hn).not_ge (this p hp hx)⟩
  obtain ⟨_, k⟩ := (s.climate.curl h.mild.loan).filed
  have pt : AbsorptionTest (Dry d x) :=
    .all fun _ => .all fun _ => .all fun _ => .bound _
  exact pt.absorb ⟨_, fun _ hp _ => k.bound hp⟩ fun _ pos hi =>
    ⟨_, by ratify d.tier [pos], h.improve s pos hi⟩

end Ready

end PressureFeedback.FinalInsertion.Gap

end

/-!
## Ferry on the roughest sea

Extend the velocity correction by the velocity law onto the
final workspace; recover the linearized-law identity there
and cruise over to the actual root solution, keeping track
of original (expanding workspace) glow and era labels.
-/

noncomputable section
namespace PressureFeedback.FinalInsertion.Gap

open Analysis.AsymptoticField Set StressInverse MovingDomain Motor
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] {d : ProbeBudget} {R : Vec}

variable [Return.Baseline]

/-! ## Geometry for paying incident fields -/

namespace Survey
variable (s : Survey d R)
include s

lemma enters : MapsTo (MovingDomain.along R) (sea d) Repinning.region :=
  fun _ hp => (s.safe _ hp).in_region (s.climate.timing.hours hp.1)

open Return (fee)

variable [HarmonicTransfer.FarApart]

lemma probe : Probe (chart d) R (Return.fee 268) d.tier.G where
  ok := s.climate.chart_OK
  big := by ratify d.tier []
  high := by ratify d.tier []
  narrow t ht := by
    have c : (chart d).clock = d.clock := rfl
    rw [c]
    ratify d.tier [s.climate.span ht, s.climate.clock.pos ht]
  post := .make s.climate.chart_OK.sheet s.ribbon.position (by simpa using s.ribbon.velocity)
  step q hq v hv := by
    have sub : dirDerivWithin univ (0, v)
      (fun x => R x - R q) q = dirDerivWithin univ (0, v) R q := by
      simp [dirDerivWithin, fderiv_sub_const]
    rw [← sub]
    have L := s.climate.chart_OK
    refine recover L (s.ribbon.position.sub (.const _ _)).filed hq hv ?_
    intro z hz _
    simp only [Prod.smul_mk, smul_zero]
    rw [show q + ((0 : 𝓡), z • v) = (q.1, q.2 + z • v) by ext <;> simp]
    refine s.increment q hq _ ?_
    rw [(L.linear (L.time hq)).map_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt hz

end Survey

/-! ## Extension -/

namespace Ready
variable (s : Survey d R) {x : Pose} {g : Stress} (h : Ready d x g)
include s h

open Function (uncurry)
local notation "V" => extend d R x

lemma extends_era : EqOn V x.v d.eraLedger.dom := by
  intro q hq
  rw [extend, Function.comp_apply, MovingDomain.along, s.agree hq]
  exact (h.valid.current.velo q (s.climate.era_sheet.dom hq)).symm

local notation "stress" => (g ∘ MovingDomain.along (back d.launch (wind R V)))

lemma era [Motorway] :
    EqOn (ferry d R x) (Motor.root d x.v) d.eraLedger.dom ∧
    EqOn (vortex R V - MovingDomain.sdivY R stress)
      (vortex d.Y x.v - MovingDomain.sdivY d.Y (slide d x.v g)) d.eraLedger.dom := by
  have dr := (h.mild.ride s.climate).drift
  have o := s.climate.epoch.ok.open_dom
  have y := s.agree
  have v := h.extends_era s
  have w : EqOn (wind R V) (wind d.Y x.v) d.eraLedger.dom := by
    intro q hq
    rw [wind, wind, v hq, MovingDomain.frame_congr (y.eventuallyEq_of_mem (o.mem_nhds hq))]
  obtain ⟨a, b⟩ := dr.congr w
  constructor
  · intro q hq
    rw [ferry, sail, Function.comp_apply, MovingDomain.along, a hq]
    exact y (dr.maps hq)
  have t : EqOn stress (slide d x.v g) d.eraLedger.dom := by
    intro q hq
    rw [Function.comp_apply, MovingDomain.along, b hq, slide, ite_eq_left hq.2]
    rfl
  intro q hq
  have n := o.mem_nhds hq
  have y' := y.eventuallyEq_of_mem n
  rw [Pi.sub_apply, Pi.sub_apply, vortex, vortex,
    MovingDomain.curlY_congr y' (v.eventuallyEq_of_mem n), v hq,
      MovingDomain.sdivY_congr y' (t.eventuallyEq_of_mem n)]

variable [HarmCol] [HarmonicTransfer.FarApart]

lemma incident :
    Repinning.Fair d.dial Repinning.region x.b.incident (Return.fee 299 * tiny) :=
  max_self tiny ▸ h.fee.fair s.climate.timing.dial

lemma cloud : MovingDomain.LineExtensionBound (chart d)
    (uncurry x.b.incident ∘ MovingDomain.along R) (Return.fee 299 * tiny) := by
  refine (h.incident s).over.lineExtensionBound_cds (vs := [])
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    Repinning.region_open s.climate.chart_OK
      (fun _ _ => Subset.rfl) s.move.reg.ni s.enters ?_ (by simp)
  intro q v r
  obtain ⟨a, b, f⟩ := s.probe.ray_shift r
  exact f.mono
    (by simpa only [Repinning.leeway, one_div] using ((le_div_iff₀' s.probe.bpos).mpr b.le))

variable [NearlyInternal.ColKernelTheory]

omit [HarmCol] [HarmonicTransfer.FarApart] in
lemma self_reg : RegularOn (MovingDomain.glow d.D d.Y x.v) (d.U ×ˢ univ) :=
  h.valid.current.reg_glow s.climate.layout.inlage

lemma strength {q} (hq : q ∈ sea d) :
    MovingDomain.divY R V q = 0 ∧ MovingDomain.curlY R V q =
      MovingDomain.bodyCurl d.D d.Y x.v (MovingDomain.along R q) := by
  have sky := h.incident s
  have m := s.enters hq
  -- At fixed time use physical curl and divergence since R is a placement.
  have a : RegularAt (MovingDomain.freeze (uncurry x.b.incident) q.1) (R q) :=
    (sky.over.reg.regAt (Repinning.region_open.mem_nhds m)).freeze
  have n : (d.U ×ˢ univ) ∈ nhds (MovingDomain.along R q) :=
    (s.climate.open_U.isOpen.prod isOpen_univ).mem_nhds ⟨hq.1, trivial⟩
  have b : RegularAt (MovingDomain.freeze (MovingDomain.glow d.D d.Y x.v) q.1)
    (R q) := ((h.self_reg s).regAt n).freeze
  have c := s.move.place q.1
  have e : q.2 ∈ MovingDomain.fibre (sea d) q.1 := hq
  change MovingDomain.freeze (MovingDomain.divY R V) q.1 q.2 =
    _ ∧ MovingDomain.freeze (MovingDomain.curlY R V) q.1 q.2 = _
  rw [MovingDomain.freeze_divY, MovingDomain.freeze_curlY]
  refine ⟨(c.divAt_comp e (a.add b)).trans ?_, (c.curlAt_comp e (a.add b)).trans ?_⟩
  · rw [a.cdiv_add b, h.valid.current.div_glow, Pi.zero_apply, add_zero]
    exact sky.div m
  · rw [a.ccurl_add b, h.valid.current.curl_glow]
    exact add_eq_right.mpr (sky.curl m)

/-! ### Permanent core and velocity law -/

variable [Motorway]

lemma contains : MovingDomain.Inside (sea d) (core d) (MovingDomain.curlY R V) := by
  intro q hq hn
  rw [(h.strength s hq).2] at hn
  obtain ⟨r, hr, e⟩ := s.climate.move.inside_put (h.permanent s) trivial hn
  have e' : MovingDomain.along R r = MovingDomain.along R q := by
    rw [← e, MovingDomain.along, s.agree (s.climate.core_era hr)]
    rfl
  exact s.move.inj_along (s.climate.sea_inlage.sub hr) hq e' ▸ hr

lemma same_glow : MovingDomain.glow (sea d) R V = MovingDomain.glow d.D d.Y x.v := by
  have c := s.climate
  have op : OpenRep d.eraLedger.dom := c.open_U.prod c.open_era
  rw [← s.move.glow_restrict op c.era_sea ((h.contains s).weaken c.core_era),
    ← c.move.glow_restrict op c.era_sheet.dom ((h.permanent s).weaken c.core_era)]
  exact (c.move.mono op c.era_sheet.dom).glow_congr s.agree (h.extends_era s)

lemma current : MovingDomain.Current (sea d)
    (core d) R V (uncurry x.b.incident ∘ MovingDomain.along R) where
  move := s.move
  reg := ((h.incident s).over.reg.comp s.move.reg_along s.enters).add
    ((h.self_reg s).comp s.move.reg_along (fun _ hq => ⟨hq.1, trivial⟩))
  inset := s.climate.sea_inlage.slice
  inside := h.contains s
  div _ hq := (h.strength s hq).1
  velo _ _ := by rw [h.same_glow s]; rfl

lemma starts : MovingDomain.Starts (sea d) R V d.launch (vertical x.p) := by
  have u := h.current s
  refine Launch.of_curl (s.move.place _) (u.reg.freeze _)
    ((h.reg.mono (subset_univ _)).smul (.const _)) ?_
  have core : MovingDomain.Starts d.D R V d.launch (vertical x.p) :=
    h.valid.start.congr
      (fun _ he => s.agree ⟨s.climate.timing.start, he⟩)
      (fun _ he => h.extends_era s ⟨s.climate.timing.start, he⟩)
      (eqOn_refl _ _)
  intro y hy
  by_cases m : y ∈ mark d
  · exact core.curl_eq (s.climate.mark_era.sub m)
  have z : ccurl univ (vertical x.p) y = 0 := by
    by_contra hn
    exact m (h.spark hn)
  rw [z, Matrix.mulVec_zero, ← MovingDomain.freeze_curlY]
  exact u.inside.eq_zero hy (fun k => m k.2)

/-! ### Pricing and cruising -/

lemma curl_ticket : MovingDomain.LineExtensionBound (chart d)
    (MovingDomain.curlY R V) (tiny * d.tier.resolution ^ 2) := by
  have c := s.climate
  have a := (c.curl h.mild.loan).blank_indicator c.ok c.layout.inlage h.valid.current.inside
  have sub : (chart d).sheet.Sub d.L.blank :=
    ⟨fun _ hq => ⟨hq.1, trivial⟩,
      fun hq _ => Or.imp id (fun v => ⟨v.1, c.epoch.narrowest hq.1 v.2⟩)⟩
  refine (a.restrict sub).congr fun q hq => ?_
  by_cases m : q ∈ core d
  · have e := c.core_era m
    rw [indicator_of_mem (show q ∈ d.L.dom from c.era_sheet.dom e)]
    have n := c.epoch.ok.open_dom.mem_nhds e
    exact MovingDomain.curlY_congr (s.agree.eventuallyEq_of_mem n)
      ((h.extends_era s).eventuallyEq_of_mem n)
  exact ((h.contains s).eq_zero hq m).trans ((h.permanent s).indicator.eq_zero trivial m).symm

/-- Self glow now emitted on the final workspace. -/
lemma ticket : MovingDomain.LineExtensionBound (chart d) V (Real.exp (-p.B 828)) := by
  have v := h.current s
  have ps := passage_of_ribbon s.climate.chart_OK s.move s.ribbon 1
  have mem := v.lading_curl s.climate.sea_inlage
  have l := MovingDomain.door_cBs.cargo.lineExtensionBound_pull ps mem (h.curl_ticket s)
  refine (((h.cloud s).add l).mono (by ratify d.tier [])).congr fun q hq => ?_
  rw [v.velo q hq, s.move.glow_emit]
  rfl

lemma cruising : Cruising d (chart d) (core d) R V (Real.exp (-p.B 828)) where
  period := ⟨_, _, s.climate.chart_epoch, fun _ m => m.elim⟩
  clock := rfl
  cap := rfl
  move := s.move
  sub := s.climate.sea_inlage.sub
  stable _ hp _ _ b := ⟨hp.1, s.climate.mark_shift b hp.2⟩
  ribbon := s.ribbon
  loan := h.ticket s
  small := by ratify d.tier []

variable [EpochAPI]

lemma delta (before : MovingDomain.Inside (sea d) (core d)
    (MovingDomain.curlY R (MovingDomain.dot R))) :
    MovingDomain.Delta (sea d) (core d) R V (uncurry x.b.incident ∘ MovingDomain.along R)
      (vortex R V - MovingDomain.sdivY R stress) := by
  have c := s.climate
  have z := (h.cruising s).cruise c
  have f := z.drift
  have t : MovingDomain.Inside (sea d) (core d) stress := by
    intro q hq hg
    have b := z.holds.there (h.inside (f.mapsBack hq) hg)
    rwa [MovingDomain.along, f.rightInv q hq] at b
  have u := h.current s
  have v : MovingDomain.Inside (sea d) (core d) (vortex R V) :=
    u.inside.of_imp fun _ _ hv => by rw [vortex, hv, map_zero]
  have gap := c.open_gap s.move.isOpen Subset.rfl
  have grease := h.grease.comp f.P.reg_along f.mapsBack
  refine Current.delta u gap before ((s.move.reg_vortex u.reg).sub (s.move.reg_sdivY grease))
    (v.sub (t.sdivY gap)) ?_
  intro q _ m
  have n := c.epoch.ok.open_dom.mem_nhds (c.core_era m)
  have y := s.agree.eventuallyEq_of_mem n
  rw [MovingDomain.curlY_congr y ((h.era s).2.eventuallyEq_of_mem n),
    MovingDomain.curlY_congr y
      (MovingDomain.eventually_recoil y ((h.extends_era s).eventuallyEq_of_mem n))]
  exact (h.equation c).eqn q (c.era_sheet.dom (c.core_era m))

/-- Paid correction has been crossed on the final workspace. -/
public theorem crossing : Crossing d R x g := by
  have z := (h.cruising s).cruise s.climate
  refine ⟨?_, (h.era s).1, fun _ hq => s.safe _ (z.drift.maps hq),
    z.position.mono (by ratify d.tier []), z.velocity.mono (by ratify d.tier []), ?_⟩
  · exact fun _ hy => z.sails.start ⟨s.climate.timing.start, hy⟩
  · intro H a e r
    rw [vertical_add, ← h.same_glow s]
    exact ⟨z.sails.with_stress z.holds e r h.grease ⟨h.delta s e.inside, h.starts s⟩,
      z.sails.glow e.toCurrent (h.current s)⟩

end Ready

/-! ## Analytic plots -/

variable [NearlyInternal.ColKernelTheory]

omit [Params] [Return.Baseline] in
lemma glow_pulse {S K : Set ST} {Y : Vec} {v w : 𝓡 → Vec}
    (h : ∀ z, ‖z‖ < 1 → MovingDomain.Current S K Y (v z) (w z)) (u : Pulse S v) (q : ST) :
    Disc (fun z => MovingDomain.glow S Y (v z) q) := by
  obtain ⟨t, y⟩ := q
  have m := (h 0 (by simp)).move
  have c := Pulse.curlY (Y := Y) u m.isOpen (fun z hz => (h z hz).reg)
  have p := m.place t
  have a z hz := (h z hz).velocity t
  have k : NearlyInternal.KernelChart (MovingDomain.fibre S t) (fun _ => MovingDomain.freeze Y t)
      (fun z => MovingDomain.put (MovingDomain.fibre S t) (MovingDomain.freeze Y t)
        (MovingDomain.curlAt (MovingDomain.freeze Y t) (MovingDomain.freeze (v z) t))) := by
    refine ⟨fun _ _ => p.toIsChange, ?_, fun z hz => (a z hz).regular_put,
      ?_, fun _ _ => Disc.const _⟩
    · intro z hz
      obtain ⟨M, b, i, o⟩ := (a z hz).inset
      exact ⟨M, b, o, (p.inside_put ((a z hz).inside.weaken i)).support⟩
    · intro x hx
      refine (c (t, x) hx).congr fun _ _ => ?_
      rw [p.put_apply hx, ← MovingDomain.freeze_curlY]; rfl
  exact k.disc_cBs (x := fun _ => y) (fun _ _ _ => ⟨Disc.const _, fun _ _ => le_rfl⟩) []

variable [Motorway] [HarmonicTransfer.FarApart] [HarmCol] [Repinning.Sales]
  [EpochAPI]

/-- Analytic extension through the crossing. -/
public theorem pulse (s : Survey d R) {x : 𝓡 → Pose} (u : d.PosePlot x)
    (h : ∀ z, ‖z‖ < 1 → ∃ g, Ready d (x z) g) :
    Pulse (sea d) (ferry d R ∘ x) := by
  have w z hz := (h z hz).choose_spec
  refine (Cruising.pulse (fun z hz => (w z hz).cruising s) s.climate ?_).position
  intro q _
  refine Disc.add ?_ (glow_pulse (fun z hz => (w z hz).valid.current) u.v (MovingDomain.along R q))
  exact Repinning.Sales.incident_plot u.b q.1 (R q)

end PressureFeedback.FinalInsertion.Gap

end

end OAI.MathematicalPhysics.NavierStokes
