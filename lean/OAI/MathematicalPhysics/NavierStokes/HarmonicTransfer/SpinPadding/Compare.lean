module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Actual
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.Ideal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Comparing loads on spin padding

Interpolation *of the two-world data*, including force, area,
and bed. To globally bound the discrepancy in the last one, we
use a central extension and rely on locality of solutions.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set HamiltonJacobi Packet ElasticDrive Pad Wall
open scoped FastPack FastCache

/-! ## Central extension of the spin bed -/

namespace Center
open SpinPadding.Ideal

variable [Scale]

def center : Set 𝓡 := {z | ‖z‖ ≤ ‖emissionTimescale‖ * ‖P‖}

abbrev region : Set StripPoint := Column center

abbrev radius : 𝓡 := cpowN (Ex.P + 4)
lemma pos : 0 < radius := cpowN_pos _

open IsUltrametricDist HarmonicTransfer.Frame

lemma stable : ZStable center := fun _ hx _ hy =>
  (norm_add_le_max ..).trans (max_le hx (hy.trans (by tfast)))

lemma reach : Range region where
  op := stable.column
  thick := thick_column stable
  back {x y} hx _ hy := show ‖z y‖ ≤ _ from by
    rw [← add_sub_cancel (z x) (z y)]
    exact (norm_add_le_max ..).trans (max_le hx ((norm_sub_rev ..).trans_le hy))

open Wake.Gate

def clip := packet (ccut radius)

lemma form : Form radius (ccut radius) :=
  ⟨by tfast, regular_ccut _, cjet_ccut pos⟩

lemma eq : Agree region clip 1 :=
  form.agree fun x hx => ccut_eq_one_of_lt pos
    ((show ‖z x‖ ≤ ‖emissionTimescale‖ * ‖P‖ from hx).trans_lt (by tfast))

abbrev tiny := Real.exp (-0.8 * Ex.Qcut)

structure Small (f : Qpkt) : Prop where
  pale : Pale .narrow f tiny
  sole : Sole f

lemma trim {f} (hf : RMacro .narrow f) (hs : Sole f)
    (h : ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖radius‖ → ‖f 0 x‖ ≤ tiny) :
    Small (clip * f) := by
  have sole : Sole clip := form.fits.sole
  have rm_clip : RMacro .narrow clip := ⟨form.macro _, form.fits.single.real⟩
  have a := rm_clip.mul hf
  have g := sole.mul hs
  refine ⟨⟨fun x hx _ => g.wAt ?_, a.1, a.2⟩, g⟩
  rw [sole.mul_apply, TrigonometricField.mul_apply, clip, packet, form.fits.val hx]
  rcases lt_or_ge ‖radius‖ ‖z x‖ with hz | hz
  · rw [ccut_eq_zero_of_lt pos hz, map_zero, zero_mul, norm_zero]; tfast
  rw [norm_mul, norm_algebraMap']
  exact (mul_le_of_le_one_left (norm_nonneg _) (form.jet _).norm).trans (h x hx hz)

lemma trim_base {f} (hf : Base f) (h : ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖radius‖ → ‖f 0 x‖ ≤ tiny) :
    Small (clip * f) := trim (rm (hf.pale le_rfl)) hf.sole h

variable [Challenge] [ElasticDrive.Base] [AxisymmetricTransport] [LayoutPkt]

def dY := clip * (AxisymmetricTransport.Y .spin .pad - padLevel)
def dS := clip * (AxisymmetricTransport.shift .spin .pad - fan.glide AxisymmetricTransport.origin)
def dM := clip * (AxisymmetricTransport.masked .spin .pad - 1)
def drift : Root := (dY, dS, dM)

lemma matches_floor : Root.Match region (floor + drift) (rootData .spin .pad) := by
  have h (f g : Qpkt) : Agree region (g + clip * (f - g)) f := by
    apply (same.add (eq.mul same)).trans
    rw [one_mul, add_sub_cancel]
  exact ⟨h _ _, h _ _, h _ _⟩


variable [KPop] [DPop] [PadPop] [Layout] [LayoutPktLaw] [LayoutBounds]
  [ElasticDrive.BaseLaw] [BedEst] [BedProfile]

omit [LayoutPkt] [LayoutPktLaw] [LayoutBounds] in
lemma dy : Small dY := by
  refine trim_base ((BedEst.base_Y ..).toBase.sub level_base) fun x hx hz => ?_
  have h := BedProfile.Y_approx .spin .pad hx
  rw [sail_eq_one (hz.trans_lt (by tfast)), mul_one] at h
  rw [Pack.sub_apply, TrigonometricField.sub_apply, padLevel, axis, liftQ_apply _ _ hx,
    BaseLaw.axisRef_apply _ hx.1]
  exact h.trans (by tfast)

lemma ds : Small dS := by
  have p := (BedEst.base_shift .spin .pad).toBase
  refine trim ((rm (p.pale le_rfl)).sub (rm calm.shift))
    (p.sole.sub calm.sole_shift) fun x hx hz => ?_
  have e : AxisymmetricTransport.v0 .spin .pad 0 x = fan.p 0 x := by
    rw [fan, Design.blank_p]
    exact congrArg (fun p => p 0) (Design.v0_design _ _ hx (.inr (hz.trans_lt (by tfast))))
  rw [Pack.sub_apply, TrigonometricField.sub_apply, BedProfile.shift_apply _ _ hx, e, Wind.glide,
    (sole_lag _).mul_apply, TrigonometricField.mul_apply, lag_apply _ hx, add_sub_cancel_left]
  exact (TrigonometricField.norm_apply_le ..).trans ((Pack.norm_apply_le ..).trans
    ((BedEst.norm_del ..).trans (by tfast)))

omit [ElasticDrive.Base] [LayoutPkt] [LayoutPktLaw] [LayoutBounds] [BaseLaw] in
lemma dm : Small dM := by
  refine trim_base ((BedEst.base_masked ..).toBase.sub Base.one) fun x hx hz => ?_
  rw [Pack.sub_apply, TrigonometricField.sub_apply, ← Pack.single_zero_one,
    Pack.single_self, TrigonometricField.one_apply]
  exact BedProfile.masked_center _ _ hx (hz.trans (by tfast))

lemma interpolate {c : 𝓡} (hc : ‖c‖ ≤ Wall.hrad 1) :
    Root.Calm (floor + c • drift) fan where
  area := by
    change Pale _ (_ + _ - _) _
    rw [add_sub_right_comm]
    exact (calm.area.add (dy.pale.smul c)).mono (by cost_le [hc])
  sole_area := calm.sole_area.add (dy.sole.smul c)
  dz_area := by
    change Pale _ (dz (_ + _)) _
    rw [map_add]
    exact (calm.dz_area.add (dy.pale.smul c).dz).mono (by cost_le [hc])
  time := by
    change Pale _ (_ * dt (_ + _)) _
    rw [map_add, mul_add]
    exact (calm.time.add (fast.mul (dy.pale.smul c).dt)).mono (by cost_le [hc])
  shift := (calm.shift.add (ds.pale.smul c)).mono (by cost_le [hc])
  sole_shift := calm.sole_shift.add (ds.sole.smul c)
  dz_shift := by
    change Pale _ (dz (_ + _)) _
    rw [map_add]
    exact (calm.dz_shift.add (ds.pale.smul c).dz).mono (by cost_le [hc])
  speed := by
    change Pale _ (-(_ * dt (_ + _)) - _ - _) _
    rw [map_add, mul_add, neg_add, add_sub_right_comm, add_sub_right_comm _ _ fan.bias]
    exact (calm.speed.add (fast.mul (ds.pale.smul c).dt).neg).mono (by cost_le [hc])
  mass := (calm.mass.add (dm.pale.smul c)).mono (by cost_le [hc])

end Center

/-! ## Comparing passages -/

variable [Scale] [Challenge]

/-- Load on a paired solve. -/
def cargo (u : Wind) (d : Duo Seed) :=
  Sharp.load (fun i => (d i).Y) (pack u d)

namespace Cable

lemma cargo_disc {r : 𝓡 → Duo Seed} {u a₀}
    (hd : ∀ i, Disc (fun x => r x i)) (h : ∀ x, ‖x‖ < 1 → Cable u (r x) a₀) :
    Disc (fun x => cargo u (r x)) :=
  .pi fun i =>
    have a := Cable.arc hd h i
    disc_load (disc_run a.solve a.perturbed.v) a.solve.fst (fun x hx => ((h x hx).near_Y i).g_lt)

lemma cargo_match {u u' d e a₀ a₀'}
    (h : Cable u d a₀) (g : Cable u' e a₀')
    (hn : u.profile = u'.profile)
    (hm : ∀ i, Seed.Match Center.region (d i) (e i)) (i) :
    Agree Center.region (cargo u d i) (cargo u' e i) := by
  have a := h.match_pair g Center.reach hn hm i
  exact a.m.mul ((Ideal.run_match a).rr Center.stable.isOpen a.Y
    (near_unit (h.near_Y i).g_lt) (near_unit (g.near_Y i).g_lt))

end Cable

namespace Compare

abbrev budget := hrad (-0.002)
abbrev size := hrad (0.005)
abbrev high := cpowN (0.005 * Ex.H)

lemma along_disc {f : 𝓡 → Duo Qpkt}
    (hd : Disc (fun x => f (high * x)))
    (h : ∀ x, ‖x‖ ≤ size → DO (f x) univ (Real.exp 100)) :
    DO (f 1 - f 0) univ budget := by
  have hb : IsDisk {g : Duo Qpkt | DO g univ (Real.exp 100)} :=
    isDisk_dWOver _ _ (by cost_le)
  obtain ⟨_, hg, e⟩ := hd.schwarz hb (isClosed_dWOver ..)
    (fun x hx => h _ (by rw [norm_mul]; cost_le [hx]))
    (z := high⁻¹) (by tfast) (θ := cpowN (-0.003 * Ex.H)) (by tfast)
  rw [mul_inv_cancel₀ (cpowN_pos _).ne', mul_zero] at e
  rw [← e]
  exact (DWOver.smul hg _).mono (by cost_le)

lemma join_zone {f g : Duo Qpkt} {R}
    (ha : ∀ i, Agree R (f i) (g i))
    (hf : DO f Rᶜ budget) (hg : DO g Rᶜ budget) :
    DO (f - g) univ budget := by
  have d := hf.sub_same hg
  have a (i) : Agree R ((f - g) i) 0 :=
    ((ha i).sub same).trans (.of_eq (sub_self _))
  have b : Agree R (duoDiff (f - g)) 0 :=
    (((a _).sub (a _)).smul _).trans (.of_eq (by simp))
  have k : WOver (0 : Qpkt) tWeight R (.const budget) := WOver.zero.mono (by cost_le)
  have extend {q : Qpkt} (h : Agree R q 0) (g : WOver q tWeight Rᶜ (.const budget)) :
      WOver q tWeight univ (.const budget) := by
    intro x hx _ i
    by_cases hr : x ∈ R
    · rw [h i x hx hr]; exact k x hx hr i
    · exact g x hx hr i
  exact ⟨fun i => extend (a i) (d.all i), extend b d.diff⟩

open SpinPadding.Ideal

variable [AxisymmetricTransport] [Vacuum] [ElasticDrive.Base] [LayoutPkt]

def row (p : Post) := spinRow (fun i => (p.scene i).engine.rows)
def initial (p : Post) := seeds (row p)
def finalSeed (p : Post) := Actual.seeds .spin .pad p
def surface (p : Post) := fun i => (initial p i).Z
def addition (p : Post) := p.area .spin - surface p

def ζ (p : Post) (x : 𝓡) := surface p + x • addition p
def ν (p : Post) (x : 𝓡) := x • p.forces .spin

/-- Synthetic passage: interpolate to the centrally clipped input.
Retain ideal wind. On center even the bias difference vanishes;
in any case it is not used in locality. -/
def synth (p : Post) (x : 𝓡) : Duo Seed :=
  fun i => (floor + x • Center.drift, ζ p x i, ν p x i)

-- Common context for comparison.


lemma first {p} : synth p 0 = initial p := by
  funext i
  simp only [synth, ζ, ν, zero_smul, add_zero]
  rfl

lemma last (p i) : Seed.Match Center.region (synth p 1 i) (finalSeed p i) := by
  rw [synth, ζ, ν, addition]
  simp only [one_smul, add_sub_cancel]
  exact ⟨Center.matches_floor, same, VAgree.refl⟩

lemma along_high (p i) : Disc (fun x => synth p (high * x) i) :=
  have d : Disc (high * ·) := (Disc.const _).mul .id
  .prodMk ((Disc.const _).add (d.smul (.const _)))
    (.prodMk ((Disc.const _).add (d.smul (.const _))) (d.smul (.const _)))

variable [KPop] [DPop] [PadPop] [Layout] [Reference] [Paired] [ElasticOp] [FullOp]
  [DirectMap] [Capacity] [Playbook] [SceneRule]
  [Post.TargetLaw] [SceneLaw] [WallLaw] [SceneEngineLaw] [SolvedLaw] [FullFormula]

variable [LayoutPktLaw] [LayoutBounds] [BaseLaw]
  [OriginPad] [BedEst] [BedProfile]

variable [BedLaneLaw] [Template.Law]
variable [InertiaLaw]

variable {p} (h : Actual.OnPad .spin p)
include h

omit [AxisymmetricTransport] [Vacuum] [LayoutPkt] [KPop] [DPop] [Layout]
  [Post.TargetLaw] [SceneLaw] [WallLaw] [LayoutPktLaw] [LayoutBounds] [BaseLaw]
  [OriginPad] [BedEst] [BedProfile] [BedLaneLaw] [Template.Law] [InertiaLaw] in
lemma governed : row p ∈ ample :=
  have := SolvedLaw.solved (SceneEngineLaw.full h.scene)
  FullFormula.ample_of (nearbyRows.sub_elasticDomain this.near_rows)

omit [AxisymmetricTransport] [Vacuum] [KPop] [DPop] [PadPop] [Layout] [Reference] [Paired]
  [ElasticOp] [FullOp] [DirectMap] [Capacity] [Playbook] [SceneRule] [Post.TargetLaw]
  [SceneLaw] [WallLaw] [SceneEngineLaw] [SolvedLaw] [FullFormula] [LayoutPktLaw] [LayoutBounds]
  [BaseLaw] [OriginPad] [BedEst] [BedProfile] [BedLaneLaw] [Template.Law] [InertiaLaw] h in
lemma addition_eq :
    addition p = (fun i => liftQ ((p.scene i).engine.feed.dY .spin)) + p.mark := by
  rw [addition, Post.area, add_sub_right_comm]
  congr 1
  funext i
  change liftQ (_ - _) - liftQ (-_) = liftQ _
  rw [map_neg, map_sub, sub_neg_eq_add]
  exact sub_add_cancel _ _

omit [PadPop] [Layout] [Paired] [ElasticOp] [FullOp] [DirectMap] [Capacity] [Playbook]
  [SceneEngineLaw] [SolvedLaw] [FullFormula] [LayoutPktLaw] [LayoutBounds] [BaseLaw]
  [OriginPad] [BedEst] [BedProfile] [BedLaneLaw] [Template.Law] [InertiaLaw] in
lemma small : Fits (addition p) (hrad (-0.01)) := by
  have a := ((WallLaw.running h.scene).dY .spin).add (vert_liftY.fits (SceneLaw.bounds h.scene).doY)
  let b := fun i => liftY (p.scene i).doY
  change Fits (((fun i => (p.scene i).engine.feed.dY .spin) - b) + b) _ at a
  rw [sub_add_cancel] at a
  rw [addition_eq]
  exact ((vert_liftQ.fits a).add h.targets.mark).mono (by tfast)

omit [Layout] [LayoutPktLaw] [LayoutBounds] [BaseLaw] [OriginPad]
  [BedEst] [BedProfile] [BedLaneLaw] [Template.Law] [InertiaLaw] in
lemma graph {x} (hx : ‖x‖ ≤ size) : Fits (ζ p x) areaSize :=
  ((fits (governed h)).add ((small h).smul _)).mono (by cost_le [hx])

omit [ElasticDrive.Base] [LayoutPkt] [KPop] [DPop] [PadPop] [Layout] [Paired]
  [ElasticOp] [FullOp] [DirectMap] [Capacity] [Playbook] [SceneLaw] [WallLaw]
  [SceneEngineLaw] [SolvedLaw] [FullFormula] [LayoutPktLaw] [LayoutBounds] [BaseLaw]
  [OriginPad] [BedEst] [BedProfile] [BedLaneLaw] [Template.Law] [InertiaLaw] in
lemma source {x} (hx : ‖x‖ ≤ size) : VFits (ν p x) (hrad 4) :=
  (h.targets.forces.smul _).mono (by cost_le [hx])

omit [OriginPad] [BedLaneLaw] [Template.Law] [InertiaLaw] in
lemma step {x} (hx : ‖x‖ ≤ size) :
    Shift fan (initial p .dry) (synth p x .dry) where
  calm y hy := by
    change Root.Calm (floor + y • ((floor + _) - floor)) _
    rw [add_sub_cancel_left, smul_smul]
    exact Center.interpolate (by rw [norm_mul]; cost_le [hx, hy])
  silent := (graph h hx).silent .dry
  force := h.conservative.smul x
  area := by
    change Pale _ ((surface p .dry + _) - surface p .dry) _
    rw [add_sub_cancel_left]
    exact (((small h).smul x).clear.pale .dry).mono (by cost_le [hx])
  diff := by
    change VPale _ (_ • (ν p x .dry - 0)) _
    rw [sub_zero]
    exact (((source h hx).pale .dry).mul fast).mono (by tfast)

omit [BedLaneLaw] [Template.Law] [InertiaLaw] in
lemma ready {x} (hx : ‖x‖ ≤ size) :
    Cable fan (synth p x) (seed refRow) := by
  have f := source h hx
  have a := (step h hx).licensed (cable (governed h)).toLicensed
  exact ⟨a, fun _ => rfl, (graph h hx).mono (by tfast),
    f.1.mono (by tfast), f.2.mono (by tfast)⟩

omit [BedLaneLaw] [Template.Law] in
lemma sharp {x} (hx : ‖x‖ ≤ size) :
    Sharp.Admissible (fun i => (synth p x i).Y) (pack fan (synth p x)) := by
  have a := ready h hx
  refine a.admissible pad
    ((fair.drive a.force.good (((source h hx).pale .dry).mul fast)).mono (by tfast))
    ((graph h hx).bound.diff.mono (by cost_le)) ?_
  change ForceCost (duoDiff (ν p x)) _
  rw [ν, duoDiff_smul]
  exact (h.forceCost.smul _).mono (by cost_le [hx])

omit [BedLaneLaw] [Template.Law] in
/-- Load comparison with the synthetic passage, by interpolation. -/
lemma snap :
    DO (cargo fan (synth p 1) - cargo fan (initial p)) univ budget := by
  rw [← first]
  exact along_disc (f := fun x => cargo fan (synth p x))
    (Cable.cargo_disc (along_high p)
      (fun x hx => ready h (by rw [norm_mul]; cost_le [hx])))
    (fun x hx => load_coarse (sharp h hx))

attribute [local instance] Actual.applied

/-- Now switch from clipped bed to real bed, by locality and decay. -/
lemma central :
    DO (Applied.load .spin p - cargo fan (synth p 1)) univ budget := by
  have hx : ‖(1 : 𝓡)‖ ≤ size := by rw [norm_one]; tfast
  have eq := (ready h hx).cargo_match h.cable rfl (last p)
  have outside (x) (hx : x ∈ Center.regionᶜ) :
      Real.exp 60 / Sharp.span (Frame.z x) ≤ budget :=
    have h : ‖emissionTimescale‖ * ‖P‖ < ‖Frame.z x‖ := not_le.mp hx
    by unfold Sharp.span; cost_le [h]
  exact join_zone (fun i => (eq i).symm)
    (load_bound h.admissible outside) (load_bound (sharp h hx) outside)

variable [FullSpec]

lemma estimate :
    DO (Applied.load .spin p - Applied.ideal p) univ budget := by
  have e : Applied.ideal p = cargo fan (initial p) := by
    rw [FullSpec.eqn]
    exact load_eq
  rw [e, ← sub_add_sub_cancel _ (cargo fan (synth p 1))]
  exact (central h).add_same (snap h)

omit h

theorem result : Applied.CompareLaw := ⟨fun _ hp => estimate (Actual.spin hp)⟩

end Compare
end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
