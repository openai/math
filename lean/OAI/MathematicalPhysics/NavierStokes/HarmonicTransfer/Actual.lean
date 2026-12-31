module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Factory
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.ApplyingPaddingEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.SpinPaddingDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.Padding
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Horizontal solver on fast detuned lanes

Paper II A12, A15, A16: track these lanes on actual trials,
across shifts in the input fields, and along analytic discs.

* Reference from Engine origin gives anchor.
* Even in cap (high pressure but also high speed),
  the post is close enough to shift from that reference.
* Hence Factory applies.
* Also get sharp load estimates on padding.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Set HamiltonJacobi Packet ElasticDrive Wall
open scoped FastPack FastCache

variable [Scale]

namespace HamiltonJacobi.VFits
variable [Challenge]

open SpinPadding

variable {f : Duo V} {k : ℝ}

lemma smul (h : VFits f k) (c : 𝓡) : VFits (c • f) (‖c‖ * k) :=
  ⟨h.1.smul _, h.2.smul _⟩

lemma pale (h : VFits f k) (w) : VPale w.width (f w) k :=
  ⟨h.1.clear.pale w, h.2.clear.pale w⟩

end HamiltonJacobi.VFits

namespace SpinPadding

/-- Scope of these solves. -/
def FastPair (b : Block) (i : Strip) :=
  track b i ≠ .compact ∧ track b i ≠ .slow

lemma Conservative.forcing {p} (h : Good .narrow p) : Conservative .narrow (-gpred p) :=
  ⟨h.gpred.neg, (Closed.gpred _).neg,
    by rw [Prod.snd_neg, map_neg, gpred_snd, mean_da, neg_zero]⟩

lemma Wind.Fair.gain {u : Wind} (hu : u.Fair)
    {f : Qpkt} (hg : Good .narrow f) {k} (hk : 0 ≤ k)
    (h : ∀ z, On z f (k * zGain z)) :
    Pale .narrow (u.ret f) (k * ‖B‖) := by
  have g := hu.ret_good hg
  refine ⟨fun x hx _ => ?_, g.macro, g.real⟩
  have p := hu.fast x hx
  have ne := (zero_lt_one.trans_le p).ne'
  rw [← mul_div_cancel_right₀ (k * ‖B‖) ne]
  refine hu.price_at hg.silent hx (by positivity) fun y b =>
    ⟨_, h _ _ b.mem (mem_zPatch_self _), ?_⟩
  unfold zGain zSpan
  cost_le [p, hk]

lemma ForceCost.mono {f k l} (h : ForceCost f k) (hl : k ≤ l) : ForceCost f l := by
  intro z
  have t : ‖P‖ ^ 2 * k / Pad.Sharp.span z ^ 2 ≤ ‖P‖ ^ 2 * l / Pad.Sharp.span z ^ 2 := by
    gcongr
  exact ⟨(h z).1.mono ⟨t, t, t⟩, (h z).2.mono ⟨t, t, t⟩⟩

lemma ForceCost.smul {f k} (h : ForceCost f k) (c : 𝓡) :
    ForceCost (c • f) (‖c‖ * k) := by
  intro z
  rw [mul_left_comm, mul_div_assoc]
  exact ⟨(h z).1.smul _, (h z).2.smul _⟩

namespace ReferenceLane
open Template (fee)

lemma drive {u : Wind} (hu : u.Fair)
    {p : Qpkt} (g : Good .narrow p)
    (hd : ∀ z, On z p (fee * zGain z)) :
    VPale .narrow (u.retV (u.s • -gpred p)) (coarse ^ 2) := by
  have f := (rm hu.s).vmul_good g.gpred.neg
  let k := ‖K‖ * fee
  have hk : 0 ≤ k := by unfold k; tfast
  have s := on hu.s
  refine VPale.mono ⟨hu.gain f.1 hk ?_, hu.gain f.2 hk ?_⟩ (by unfold k; tfast)
  · intro z
    exact ((s z).mul ((hd z).gz g.macro.z).neg).mono
      (by unfold k; cost_le [zGain_pos z])
  · intro z
    exact ((s z).mul (hd z).da.neg).mono
      (by unfold k; cost_le [zGain_pos z])

end ReferenceLane

variable [AxisymmetricTransport] [BedEst]

lemma root_k (b i) : (rootData b i).k = AxisymmetricTransport.k b i := by
  rw [Root.k, Design.root_vel]
  rfl

lemma root_force [BedLaneLaw] (b i) :
    resid (rootData b i).Y (rootData b i).k = -gpred (AxisymmetricTransport.p b i) := by
  rw [root_k]
  exact AxisymmetricTransport.force b i

variable [Challenge] [LayoutPkt]
variable [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds] [BedProfile]

lemma FastPair.fair {b i} (h : FastPair b i) : (wind b i).Fair :=
  Design.wind_fair b i h.1 h.2

/-! ## Reference lane -/

variable [Vacuum] [Reference] [BedLaneLaw] [Template.Law]

namespace ReferenceLane

def seed (b : Block) (i : Strip) : Seed :=
  (rootData b i, Template.area b, -gpred (Template.pressure b))

/-- The fixed template gives a lane for which transport is accessible.
We use transverse control on the template when wider sweeps are needed. -/
theorem licensed {b i} (ht : FastPair b i) :
    Licensed (wind b i) (seed b i) (seed b i) := by
  have h := Template.Law.anchor b i
  have g := Conservative.forcing h.forcing
  have ok : (seed b i).Sound (wind b i) .narrow :=
    ⟨Design.root_calm b i, h.pale, h.good.silent, g⟩
  have c : PureRun (seed b i) (wind b i) :=
    ⟨ok, ht.fair, drive ht.fair h.forcing h.decay⟩
  refine ⟨c, fun hw => ?_⟩
  suffices a : Anchor (wind b i) (seed b i) from a.licensed.pass hw
  refine ⟨c, Design.bias_zero b i hw, h.y, ?_, ?_, h.shift⟩
  · change CapSmallV (resid (rootData b i).Y (rootData b i).k + -gpred _) _
    rw [root_force, ← neg_add, ← map_add]
    exact h.g
  · change CapSmallV (rootData b i).k _
    rw [root_k]
    exact h.k

end ReferenceLane

/-! ## All trial posts -/

namespace Actual

-- Helpers in this part share a context of available laws.

variable (b : Block) (i : Strip) (p : Post)

def seeds : Duo Seed := fun w => (rootData b i, p.area b w, p.forces b w)

def nom := (seeds b i p .dry).orbit (wind b i)
def rows := pair (wind b i) (seeds b i p)
def density := Factory.density b i (nom b i) p

abbrev applied : Applied :=
  ⟨fun b p => pack (wind b .pad) (seeds b .pad p), fun b p w => (seeds b .pad p w).Y⟩

omit [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [Reference] [Template.Law] in
lemma target (w) :
    (seeds b i p w).target = p.targetG b i w := by
  change resid (rootData b i).Y (rootData b i).k + _ = _
  rw [root_force]
  rfl

omit [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [Reference] [Template.Law] in
lemma vel (w) :
    (Factory.actual b i (nom b i) p w).v = (rows b i p w).v := by
  rw [Factory.actual, ← target]
  rfl

/-! ## Inputs -/

variable [SceneRule] [Post.TargetLaw]

structure Goes : Prop where
  pair : FastPair b i
  post : p ∈ Post.box b i

namespace Goes
variable {b i p} (h : Goes b i p)
include h

omit [AxisymmetricTransport] [BedEst] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [Vacuum] [Reference] [BedLaneLaw] [Template.Law] [Post.TargetLaw] in
lemma scene : SceneRule.test p.scene := (Post.Okay.scene h.post)

omit [BedEst] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [BedLaneLaw] [Template.Law] in
lemma targets : p.Targets b i := Post.TargetLaw.fields h.pair.1 p h.post

omit [BedEst] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [BedLaneLaw] [Template.Law] in
lemma conservative : Conservative .narrow (p.forces b .dry) := by
  obtain ⟨q, g, e⟩ := h.targets.dry
  rw [e]
  exact Conservative.forcing g

omit [BedLaneLaw] [Template.Law] in
lemma shift : Shift (wind b i) (ReferenceLane.seed b i) (seeds b i p .dry) where
  calm x _ := by
    change Root.Calm (rootData b i + x • (rootData b i - rootData b i)) _
    rw [sub_self, smul_zero, add_zero]
    exact Design.root_calm b i
  silent := h.targets.area.silent .dry
  force := h.conservative
  area := (h.targets.delta.clear.pale .dry).mono (by tfast)
  diff := by
    by_cases hb : b = .cap
    · have r := Design.blank_rapid (i := i) (.inl hb)
      have e : (ReferenceLane.seed b i).force = 0 := by
        change -gpred (liftQ (Template.staticP b)) = 0
        rw [hb, show Template.staticP .cap = 0 from rfl, map_zero, map_zero, neg_zero]
      rw [e, sub_zero]
      exact ((h.targets.forces.pale .dry).mul r).mono (by tfast)
    · exact (((h.targets.force_diff hb).pale .dry).mul h.pair.fair.s).mono (by tfast)

lemma cable :
    Cable (wind b i) (seeds b i p) (ReferenceLane.seed b i) :=
  ⟨h.shift.licensed (ReferenceLane.licensed h.pair), fun _ => rfl,
    h.targets.area.mono (by tfast), h.targets.forces.1.mono (by tfast),
    h.targets.forces.2.mono (by tfast)⟩

end Goes

/-! ## Horizontal solver on these lanes -/

theorem open_nom (h : FastPair b i) :
    Factory.Open b i (nom b i) ceiling := by
  have c {p} (hp : p ∈ Post.box b i) := Goes.cable ⟨h, hp⟩
  refine
    { track_ne := h.1
      ceiling := by tfast
      trial := ?_
      early := ?_
      arc := ?_
      anchor := ?_ }
  · intro p hp w
    rw [← target]
    have t := (c hp).trial ((c hp).perturb w)
    exact { t with diffY := t.diffY.trans t.tiny, diffG := t.diffG.trans t.tiny, tiny := le_rfl }
  · intro p hp
    refine ⟨?_, (c hp).δ_good.silent⟩
    change VSilent (_ - axial (AxisymmetricTransport.u b i))
    rw [← Design.root_vel]
    exact (c hp).answers.v.silent
  · intro w p hd hp
    apply arc_licensed _ (fun x hx => (c (hp x hx)).toLicensed) w
    have a := Post.TargetLaw.arc h.1 hd hp World.dry
    exact (Disc.const _).prodMk (a.area.prodMk a.forces)
  · intro hw
    have g := ((ReferenceLane.licensed h).pass hw).1
    exact ⟨_, g.charted, g.data.onto, fun p hp _ => (c hp).robust hw⟩

/-!
## Sharp padding estimates on actual solves

Put the Inertia results (far field pressure decay, even in duo
difference) to use for the sharp sweep equations.
-/

open Pad

structure OnPad (b : Block) (p : Post) : Prop extends Goes b .pad p where
  which : b = .spin ∨ b = .cap

omit [AxisymmetricTransport] [BedEst] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [Vacuum] [Reference] [BedLaneLaw] [Template.Law] [Post.TargetLaw] in
lemma spin {p} (hp : p ∈ Post.box .spin .pad) : OnPad .spin p :=
  ⟨⟨⟨by decide, by decide⟩, hp⟩, .inl rfl⟩

omit [AxisymmetricTransport] [BedEst] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [Vacuum] [Reference] [BedLaneLaw] [Template.Law] [Post.TargetLaw] in
lemma cap {p} (hp : p ∈ Post.box .cap .pad) : OnPad .cap p :=
  ⟨⟨⟨by decide, by decide⟩, hp⟩, .inr rfl⟩

omit [LayoutPkt] [LayoutPktLaw] [LayoutBounds] [Vacuum] [Reference]
  [BedLaneLaw] [Template.Law] [SceneRule] [Post.TargetLaw] in
lemma near_m (b i) {x} (hx : x ∈ qSlab.dom)
    (hz : ‖Frame.z x‖ ≤ Real.exp (Ex.P + 0.1 * Ex.Qcut)) :
    WAt ((rootData b i).m - 1) (tWeight x) x (.const (Real.exp (-0.8 * Ex.Qcut))) := by
  apply ((BedEst.base_masked b i).sole.sub .one).wAt
  rw [Pack.sub_apply, TrigonometricField.sub_apply]
  rw [← Pack.single_zero_one, Pack.single_self, TrigonometricField.one_apply]
  exact BedProfile.masked_center b i hx hz

abbrev capSlope := hrad (-2.03)

variable [ElasticDrive.Base] [WallLaw] [InertiaLaw]

namespace OnPad
variable {b p} (h : OnPad b p)
include h

omit [BedEst] [LayoutPkt] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds]
  [BedProfile] [Reference] [BedLaneLaw] [Template.Law] [Post.TargetLaw] in
lemma far : DO (p.pressure b) Far (prad (-0.009)) := by
  have aux {x y} (he : Frame.z x = Frame.z y) (hy : y ∈ (Far : Set StripPoint)) :
      x ∈ (Far : Set ((𝓡 × 𝓡) × 𝓡)) := by change _ < ‖Frame.z x‖; rw [he]; exact hy
  apply vert_liftQ.dWOver_local _ (fun _ _ _ => aux)
  have g := InertiaLaw.estimate h.scene
  rcases h.which with rfl | rfl
  · exact g.far_spin
  · have g' := (WallLaw.running h.scene).cap_far
    refine DWOver.le ((vert_liftY.dWOver_local (S := Far) g.far_dop ?_).csub
      ((vert_uppY .cap).dWOver_local g' ?_)) (by tfast)
    all_goals intro x y _ hz hy; change _ < ‖Frame.z x‖; rw [hz]; exact hy

omit [BedEst] [LayoutPkt] [PadPop] [Layout] [LayoutPktLaw]
  [LayoutBounds] [BedProfile] [BedLaneLaw] [Template.Law] in
/-- Even after scaling up the force by a power of H there would be
room for the sharp estimates. -/
lemma forceCost : ForceCost (duoDiff (p.forces b)) (prad (-0.008)) := by
  intro z
  by_cases hz : prad 0.1 < ‖z‖

  · have hs : ZPatch z ⊆ (Far : Set StripPoint) := by
      intro x hx
      change prad 0.1 < ‖Frame.z x‖
      rw [ZNear.norm hx ((show Width.narrow.zMax⁻¹ ≤ prad 0.1 by tfast).trans_lt hz)]
      exact hz
    rw [Post.forces, duoDiff_add, duoDiff_neg, duoDiff_mapC gpred]
    have g := (h.far.restrict hs).diff
    have gz := g.gz h.targets.pressure.good_diff.macro.z
    exact ⟨(gz.neg.add (h.targets.noise.1.bound.diff.restrict (subset_univ _))).mono
        (by unfold Sharp.span; cost_le [hz]),
      (g.da.neg.add (h.targets.noise.2.bound.diff.restrict (subset_univ _))).mono
        (by unfold Sharp.span; cost_le [hz])⟩
  · exact ⟨(h.targets.forces.1.bound.diff.restrict (subset_univ _)).mono
        (by unfold Sharp.span; cost_le [not_lt.mp hz]),
      (h.targets.forces.2.bound.diff.restrict (subset_univ _)).mono
        (by unfold Sharp.span; cost_le [not_lt.mp hz])⟩

omit [AxisymmetricTransport] [BedEst] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout]
  [LayoutPktLaw] [LayoutBounds] [BedProfile] [Vacuum] [Reference] [BedLaneLaw]
  [Template.Law] [Post.TargetLaw] [ElasticDrive.Base] [WallLaw] [InertiaLaw] in
lemma outer : b ≠ .outer := by rcases h.which with rfl | rfl <;> decide

omit [BedEst] [LayoutBounds] [BedProfile] [Vacuum] [Reference] [BedLaneLaw]
  [Template.Law] [Post.TargetLaw] [ElasticDrive.Base] [WallLaw] [InertiaLaw] in
lemma windQ : PadWind (wind b .pad) := by
  change P⁻¹ • (blank b .pad).p = Q
  rw [Design.blank_p, LayoutPktLaw.design_pad h.outer, inv_smul_smul₀ Pne]

omit [BedEst] [BedProfile] [Vacuum] [Reference] [BedLaneLaw] [Template.Law]
  [Post.TargetLaw] [ElasticDrive.Base] [WallLaw] [InertiaLaw] in
lemma rapid : Pale .narrow (wind b .pad).s ‖P‖⁻¹ :=
  Design.blank_rapid (.inr ⟨rfl, h.outer⟩)

omit [ElasticDrive.Base] [WallLaw] [InertiaLaw] in
lemma drive :
    VPale .narrow ((seeds b .pad p .dry).drive (wind b .pad)) (capSlope ^ 2) :=
  (h.pair.fair.drive h.cable.force.good ((h.targets.forces.pale .dry).mul h.rapid)).mono (by tfast)

end OnPad

lemma OnPad.admissible {b p} (h : OnPad b p) :
    letI := applied
    Sharp.Admissible (Applied.area b p) (Applied.run b p) :=
  h.cable.admissible h.windQ (h.drive.mono (by tfast))
    (h.targets.area.bound.diff.mono (by cost_le)) (h.forceCost.mono (by tfast))

namespace OnPad
variable {p} (h : OnPad .cap p)
include h

omit [ElasticDrive.Base] [WallLaw] [InertiaLaw] in
lemma precise (hz : Applied.CapSlope (p.area .cap .dry)) :
    Price (seeds .cap .pad p .dry) (wind .cap .pad) capSlope := by
  have t := h.cable
  refine t.price t.fair (by tfast) (by tfast) ?_ ((h.rapid.mul t.Z.dt).mono (by tfast)) h.drive
  exact ⟨⟨hz.1, t.Z.dz.macro, t.Z.dz.real⟩, ⟨hz.2, t.Z.da.macro, t.Z.da.real⟩⟩

lemma sharper (hz : Applied.CapSlope (p.area .cap .dry)) : Applied.CapEdge
    (fun w => (seeds .cap .pad p w).Y) (pack (wind .cap .pad) (seeds .cap .pad p)) := by
  have t := h.cable
  have g := h.precise hz
  have a := g.speed h.windQ t.fair
  let k := hrad (-4)
  have u := (a.1.mono (l := k) (by unfold k; tfast)).bound
  have hs {x : StripPoint} (hr : x ∈ Farᶜ) : ‖Frame.z x‖ ≤ prad 0.1 := not_lt.mp hr
  refine ⟨?_, ?_, ?_, t.forces (h.forceCost.mono (by tfast))⟩ <;> rw [pack, t.dry]
  · exact (a.2.mono (by tfast)).bound
  · let r := ((seeds .cap .pad p .dry).base (wind .cap .pad)).run
    have m : Agree Farᶜ (wind .cap .pad).bias 0 :=
      t.fair.far.mono (fun _ hr => (hs hr).trans_lt (by tfast))
    have e : Agree Farᶜ (r.u - Q) (r.u - Q * (1 + (wind .cap .pad).bias)) := by
      symm
      apply (same.sub ((same.add m).mul_left _)).trans
      rw [add_zero, mul_one]
    change WOver (r.u - Q) _ _ _
    intro x hx hr i
    rw [e i x hx hr]
    exact u x hx trivial i
  · intro x hx hr
    have a := near_m .cap .pad hx ((hs hr).trans (by tfast))
    have b := g.density.bound x hx trivial
    rw [← sub_add_sub_cancel _ (rootData .cap .pad).m]
    exact (b.add a).mono (by cost_le)

end OnPad

theorem inputs : letI := applied; Applied.InputLaw :=
  letI := applied
  ⟨fun _ hp => (spin hp).admissible,
    fun _ hp => (cap hp).admissible,
    fun p hp hz => (cap hp).sharper (by
      change Applied.CapSlope (AxisymmetricTransport.Y .cap .pad +
        p.area .cap .dry - AxisymmetricTransport.Y .cap .pad) at hz
      rwa [add_sub_cancel_left] at hz)⟩

end Actual

end SpinPadding
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
