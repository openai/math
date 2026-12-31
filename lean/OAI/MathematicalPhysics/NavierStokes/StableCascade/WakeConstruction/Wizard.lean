module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Script
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Album
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Grimoire
public import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic

/-!
# Writer deployment

This file defines and qualifies the **raw** operator of the writing gate, assuming
the rendering contract (proved in Draw), and also proves a literal restart lemma.
Use in the **model** and the resulting differential estimates: Notch and Palette.

## Drawing the wake

We take the output cellular payloads from the Writer, and generate
compact impulses, fitting next-stage activation. Each site can have
multiple lanes (offset cells); we read on the whole site cube.
Here are the rendering interface and its prices.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.WakeConstruction

open Set _root_.MeasureTheory Activation LocalizedVorticity MemoryGeometry SDK PacketWriting
open Analysis.AsymptoticField CapsuleExposure
open scoped ContDiff FastVector

@[expose] public section

namespace Art

variable {d : Dim}

abbrev depth : ℕ := 1000000

abbrev scale (x : Root) (b : Station) := x.strength b * x.mesh b ^ 3

def mean (x : Root) (M : VF) (b : Station) (j : d.Raw b) : V 3 ℂ :=
  (scale x b)⁻¹ • ∫ y in R.cube x b j, M y

abbrev fee (x : Root) (b : Station) := x.E b ^ (120.1 : ℝ) * x.strength b

/-- Price on rendered impulses. -/
structure Color (x : Root) (s : Spec d) (z : d.Z → ℂ) (M : VF) : Prop where
  smooth : ContDiff ℝ ∞ M
  per : IsPer x.L M
  jet : Jets depth (x.high 899) M
  quiet y : y ∉ s.zone x → M y = 0 ∧ curl M y = 0
  size b j : s.live b j = true → ∀ y ∈ R.cube x b j,
    max ‖M y‖ (x.h (x.E b) * ‖curl M y‖) ≤ fee x b
  reading b j : s.live b j = true →
    ‖mean x M b j - s.eval z b j‖ ≤ x.E b ^ (-0.0047 : ℝ)

structure TestColor (m : Mode) (M : ℂ → VF) : Prop where
  val : TestVF m M
  curl : TestVF m (fun z => curl (M z))

/-- Input payload criterion. -/
structure Image (T : Studio d) (s : Spec d) (z : d.Z → ℂ) (f : d.Tower → VF) : Prop where
  has : (gallery T).Has f
  canvas : Canvas T.x s z f
  jet (i) : Jets depth (T.x.high 800) (f i)

structure Renderer (d : Dim) where
  render : Spec d → (d.Tower → VF) → VF

structure Ready (T : Studio d) (R : Renderer d) : Prop where
  color {s z f} : Image T s z f → Color T.x s z (R.render s f)
  seam {s z f} : Image T s z f →
    SupLe ((gallery T).weight T.mainCaps f - curl (R.render s f))
      (Real.exp (-T.x.e 290.6))
  test {m s} {z : ℂ → d.Z → ℂ} {f : ℂ → d.Tower → VF} :
    (∀ w ∈ disk, Image T s (z w) (f w)) →
    (∀ i, TestVF m (fun w => f w i)) →
    TestColor m (fun w => R.render s (f w))

end Art

class Easel [Width] where
  renderer (i : ℕ) : Art.Renderer (Width.table i)

class Easel.Works [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Easel] : Prop where
  ready : Ev i, Art.Ready (Studio.current i) (renderer i)

/-!
## Deploying

Paper IV GM.h. Actual deterministic calls, as also used in
uncut deployment and verification. Complex inputs for the
analytic estimates. Chamber coordinates throughout.

* `Good` feeds one invocation at an ordinary scale.
* `Kit` supplies the claimed outputs and analytic tests.
* For model-qualified calls we earn `Good` and representative
  matches.
* The seam and restart criteria are useful for chaining to new
  uncut evolutions. We use a rendered wake, with an intentional
  small mismatch (dropping disabled cells), not the entire
  vorticity. This is accounted for like the mismatches between
  program packet payloads and literal vorticities.
-/

/-- Instance data at one raw scale. Profiles come from the Forge, i.e.,
an earlier stage in the same through-weathering. -/
structure Wizard (d : Dim) where
  studio : Studio d
  forge : Forge.Solver d .early
  writer : Solver d
  spec : Spec d
  renderer : Art.Renderer d

namespace Wizard

@[ext] structure Input (d : Dim) where
  e : Env
  w : d.Wand → ℂ
  z : d.Z → ℂ

abbrev span := Ico (0.147 : ℝ) 0.18
abbrev pre := Ico (0.147 : ℝ) 0.153
abbrev specTime := Act.sky.J

section
variable {d : Dim} (W : Wizard d)

abbrev x := W.studio.x
abbrev c := W.studio.mainCaps
abbrev score := W.writer.score
abbrev data := W.writer.data W.spec
abbrev signs : d.Wand → ℝ := fun j => ResponseSwitch.sign (W.data j)

variable (u : Input d)

abbrev job : Job d where
  e a := W.c.clip a.J u.e
  profile := W.forge.profile (W.c.clip pre u.e)
  w := u.w
  z := u.z

abbrev result := W.writer.run (W.job u)
abbrev J := (W.result u).J

/-- The compact impulse payload. -/
def M := W.renderer.render W.spec (W.result u).payload

abbrev send := Feedback.send W.c W.score (W.J u)
abbrev emit := Feedback.emit W.c W.score (W.J u)

/-- Fees for raw invocation: complex weather with ordinary through-fee
and better spectator fee, inscription fee (need not be the wand
output), cue input bound. -/
structure Good : Prop where
  fits : Hangar.Fits W.c span W.x.Eo u.e
  spectator : Hangar.Fits W.c specTime W.x.Et u.e
  wand j : ‖u.w j - W.signs j‖ ≤ W.x.Eo ^ (-0.0105 : ℝ)
  cue j : ‖u.z j‖ ≤ 1e12

structure Tested (m : Mode) (U : ℂ → Input d) : Prop where
  e : TestEnv m univ (fun z => (U z).e)
  w j : Test m (fun z => (U z).w j)
  z j : Test m (fun z => (U z).z j)

structure OutputTest (m : Mode) (U : ℂ → Input d) : Prop where
  J : TestTape m univ (fun z => W.J (U z))
  emit : TestTape m univ (fun z => W.emit (U z))
  color : Art.TestColor m (fun z => W.M (U z))

def RealInput : Prop :=
  TestEnv .real univ (fun _ => u.e) ∧ (∀ j, (u.w j).im = 0) ∧ (∀ j, (u.z j).im = 0)

/-- Metric used on the proxy. -/
abbrev E (t : ℝ) :=
  if 0.159 ≤ t ∧ t < 0.173 then W.x.Et else W.x.Eo

/-- Restart qualification of a candidate terminal vorticity. -/
structure Rejoins (Ω : R3 → R3) : Prop where
  reg : SpatiallyPeriodic ∞ W.x.L Ω
  sol : coordDivergence Ω = 0
  mean : (∫ y in perBox W.x.L, Ω y) = 0
  pace : bcNorm Art.depth Ω ≤ W.x.high 999
  matchesJ (y : R3) : ‖Ω y - reVF (W.J u W.score.b) y‖ ≤ Real.exp (-W.x.e 290.7)

/-- The raw output contract. Includes a seam mismatch through sup
and also a restart estimate (derived by interpolation). -/
structure Stamp : Prop where
  paced : (W.job u).Paced Art.depth 1
  agrees : (W.job u).Agrees u.e
  flows : Flows W.c W.x.Eo W.x.Et W.score (inlet W.studio) (gallery W.studio)
    (W.job u) (W.result u)
  color : Art.Color W.x W.spec u.z (W.M u)
  seam : SupLe (W.J u W.score.b - curl (W.M u)) (Real.exp (-W.x.e 290.7))
  wake_pace : bcNorm (memoryOrder + 5) (W.M u) ≤ W.x.high 929.8
  restart {Ω} : W.Rejoins u Ω →
    ∃ r : R3 → R3, Ω = curl (reVF (W.M u) + r) ∧ SpatiallyPeriodic ∞ W.x.L r ∧
      bcNorm memoryOrder r ≤ Real.exp (-W.x.e 290.9)
  bill (t) : Feedback.PaceBill W.c (W.E t) (W.emit u t)
  fax (t y) : W.send u t y = reVF (W.emit u t) y

structure RealOutput : Prop where
  reality t : RealVF (W.J u t)
  M y : W.M u y = ofRealVec ℂ (reVF (W.M u) y)
  emit t y : W.emit u t y = ofRealVec ℂ (W.send u t y)

structure Kit : Prop where
  span : W.score.a = 0.153 ∧ W.score.b = 0.18
  issue {u : Input d} : W.Good u → W.Stamp u
  test {m U} : Tested m U → (∀ z ∈ disk, W.Good (U z)) → W.OutputTest m U

theorem Stamp.radiant {W : Wizard d} {u} (s : W.Stamp u) :
    Radiant W.c W.x.Eo W.score u.e (W.J u) :=
  s.flows.radiant s.agrees

theorem Stamp.wake_reg {W : Wizard d} {u} (s : W.Stamp u) :
    SpatiallyPeriodic ∞ W.x.L (W.M u) :=
  ⟨s.color.smooth, s.color.per⟩

theorem Kit.real {W : Wizard d} (k : W.Kit) {u} (h : W.Good u) (hr : RealInput u) :
    W.RealOutput u := by
  have r := k.test (m := .real) (U := fun _ => u)
    ⟨hr.1, fun j _ _ => hr.2.1 j, fun j _ _ => hr.2.2 j⟩ (fun _ _ => h)
  have h0 : (0 : ℂ) ∈ disk := by simp [disk]
  refine ⟨fun t => TestVF.real_iff.mp (r.J t trivial) 0 h0, fun y =>
    (ofRealVec_reVec (TestVF.real_iff.mp r.color.val 0 h0 y)).symm, fun t y => ?_⟩
  rw [(k.issue h).fax]
  exact (ofRealVec_reVec (TestVF.real_iff.mp (r.emit t trivial) 0 h0 y)).symm

/-- Raw through-weather price on real inputs (also used on directions). -/
structure Toll (a : ℝ) (v : Hangar.Cause W.c) : Prop where
  span : Hangar.MainFee W.c span W.x.Eo a v
  spectator : Hangar.MainFee W.c specTime W.x.Et a v

abbrev ticket (v : Hangar.Cause W.c) (w : d.Wand → ℂ) (z : d.Z → ℂ) : Input d :=
  ⟨Hangar.main W.c v, w, z⟩

/-- Saved qualifications on a model invocation (incl. slack for perturbation). -/
structure Permit (v : Hangar.Cause W.c) (w : d.Wand → ℂ) (z : d.Z → ℂ) : Prop where
  toll : W.Toll 1 v
  wand j : ‖w j - W.signs j‖ ≤ W.x.Eo ^ (-0.0107 : ℝ)
  cue j : ‖z j‖ ≤ 10
  good : W.Good (W.ticket v w z)
  real : RealInput (W.ticket v w z)

end

variable [Scale] [Params] [Screens]

open Classical in
/-- Package as a raw activation payload where possible. -/
def pack (i : ℕ) (f : VF) : R.Mesh i :=
  if h : ∃ g : R.Mesh i, ⇑g = reVF f then h.choose else 0

variable [Width] [Rental] [Roster] [Fleet]
variable [CapsuleExposure.Grimoire] [Album] [Activation.Script] [Easel]

abbrev now (i : ℕ) : Wizard (Width.table i) where
  studio := Studio.current i
  forge := Grimoire.forge i .early
  writer := Album.writer i
  spec := Script.spec i
  renderer := Easel.renderer i

/-- The uncut and model invocation both hand off this payload. -/
abbrev mesh (i : ℕ) (u : Input (Width.table i)) : R.Mesh i :=
  pack i ((now i).M u)

structure Enabled (i : ℕ) : Prop extends (now i).Kit where
  pack {u} : (now i).Good u → ⇑(mesh i u) = reVF ((now i).M u)

/-- Almost-everywhere guarantee for the canonical Wizard data. -/
class Trusted : Prop where
  enables : Ev i, Enabled i

/-- Matching the model Writer on all representatives. -/
class Valid [Palette] : Prop where
  match_run {x} {a : ∀ i, Sky.raw i}
    {w : ∀ i, (Width.table i).Wand → ℂ} {z : ∀ i, (Width.table i).Z → ℂ} :
    Palette.run.Ok x → Represents a x.1 →
    Represents (fun i j => (w i j).re) x.2.1 → Represents (fun i j => (z i j).re) x.2.2 →
    (Ev i, (∀ j, (w i j).im = 0) ∧ (∀ j, (z i j).im = 0)) →
    let u i := (now i).ticket (a i) (w i) (z i)
    (Ev i, (now i).Permit (a i) (w i) (z i)) ∧
    Represents (fun i => (now i).send (u i)) (Palette.run.out x).1 ∧
    Represents (fun i => mesh i (u i)) (Palette.run.out x).2

end Wizard

end

/-! ## Some prices and seam estimates -/

namespace Wizard

public lemma curl_re {f : VF} (h : ContDiff ℝ ∞ f) (y) :
    curl (reVF f) y = reVec ℂ (curl f y) :=
  curl_mapVec RCLike.reCLM (h.differentiable (by decide) y)

lemma smooth_re {f : VF} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (reVF f) :=
  (reVec ℂ).contDiff.comp h

lemma per_re {f : VF} {L} (h : IsPer L f) :
    IsPer L (reVF f) :=
  h.comp _

public lemma realSeam {f g : VF} {A} (h : ContDiff ℝ ∞ g)
    (hs : SupLe (f - curl g) A) (y) :
    ‖reVF f y - curl (reVF g) y‖ ≤ A := by
  rw [curl_re h, reVF, ← map_sub]
  exact (norm_reVec_le ..).trans (hs y)

public lemma pre_sub : pre ⊆ span :=
  Ico_subset_Ico_right (by norm_num)

public lemma act_sub (j : Act) : j.J ⊆ span := by
  cases j <;> apply Ico_subset_Ico <;>
    norm_num [Act.start, Act.stop, start, mid, last, stop]

variable {d : Dim} (W : Wizard d)

public lemma high_one : 1 ≤ W.c.high ^ (0.01 : ℝ) :=
  Real.one_le_rpow (Real.one_le_exp <| Real.rpow_nonneg (@scalePower_pos W.x.calendar _ _).le _)
    (by norm_num)

public lemma Q : W.c.Q = Real.exp W.x.M := by
  norm_num [Caps.Q, Caps.u]

variable [W.x.Tuned]

public lemma allows : W.c.Allows W.x.Eo := ⟨by weave, by weave⟩

lemma allows_spec : W.c.Allows W.x.Et := ⟨by weave, by weave⟩

end Wizard

/-!
## Lifting the activation error

Though we restart the model using idealized impulse packets,
the literal solution also restarts, from the *actual* vorticity.
These two wakes can be compared in the impulse norm thanks to
the exact solenoidal and mean-zero laws on the vorticities.
-/

namespace Residual

public structure Kit (x : Root) : Prop where
  residue {w M : R3 → R3}
      (hw : ContDiff ℝ ∞ w) (hper : IsPer x.L w)
      (hdiv : coordDivergence w = 0) (hm : (∫ y in perBox x.L, w y) = 0)
      (hjet : JetBoundOn (memoryOrder + 1) 1 1 w univ (x.high 999))
      (hM : ContDiff ℝ ∞ M) (hp : IsPer x.L M)
      (hj : JetBoundOn (memoryOrder + 2) 1 1 M univ (x.high 999))
      (hsup : ∀ y, ‖w y - curl M y‖ ≤ Real.exp (-x.e 290.8)) :
    ∃ W : R3 → R3, ContDiff ℝ ∞ W ∧ IsPer x.L W ∧
      JetBoundOn memoryOrder 1 1 W univ (Real.exp (-x.e 290.9)) ∧ w = curl (M + W)

variable [KernelTheory]

abbrev m := memoryOrder + 1

public theorem kit [Scale] [p : Params] [Separated p] :
    Ev i, Kit (Root.system i) := by
  filter_upwards [eventually_funded,
    holds_le_scalePower zero_lt_one bsPerC,
    holds_le_scalePower zero_lt_one (pdCost m 1 1),
    holds_le_scalePower zero_lt_one (interpCost 1 ^ m)] with i hi hC hd hI
  let x := Root.system i
  have hL : 0 < x.L := by bank []
  constructor
  intro w M hw hp hv hm hw' hM hp' hM' hs
  let f := w - curl M
  have hf : JetBoundOn m 1 1 f univ (x.high 999.1) := by
    apply (hw'.sub (hM'.curl one_pos)).weaken
    bank [hd]

  have hc : ContDiff ℝ ∞ (curl M) := contDiff_curl hM (by decide)
  have hfs : ContDiff ℝ ∞ f := hw.sub hc
  have hfp := hp.sub hp'.curl
  have hsW := contDiff_bsPer hL hfs
  refine ⟨bsPer x.L f, hsW, bsPer_isPer hfp hL, ?_, ?_⟩
  · have j (y : R3) := (hf.subset (subset_univ _)).interp (x := y) (i := memoryOrder)
      (θ := 0.999999) one_pos (fun z _ => hs z) (by norm_num) (by norm_num)
      (by norm_num [memoryOrder, m])
    apply (jetNorm_bsPer hL (fun y _ => j y) hfp).weaken
    bank [hC, hI, bsPerC_pos, interpCost_pos 1]
  · have hd : coordDivergence f = 0 := by
      funext y
      rw [coordDivergence_op.sub_pi
        (hw.differentiable (by decide) y) (hc.differentiable (by decide) y),
        hv, coordDivergence_curl ((hM.of_le (by decide)).contDiffAt), sub_zero]
    have ha : perAvg x.L f = 0 := by
      simp only [f, perAvg, Pi.sub_apply]
      rw [integral_sub (continuous_integrableOn_perBox (hf := hw.continuous) _)
        (continuous_integrableOn_perBox (hf := hc.continuous) _),
        hm, IsDiffOp.integral_perBox curl_op hL (hM.of_le (by decide)) hp', sub_self, smul_zero]
    funext y
    rw [curl_op.add_pi (hM.differentiable (by decide) y) (hsW.differentiable (by decide) y),
      curl_bsPer_solenoidal hL (hfs.of_le (by decide)) hfp hd ha]
    exact (add_sub_cancel _ _).symm

end Residual

/-! ## Raw writer deployment -/

namespace Wizard

section
variable {d : Dim} {W : Wizard d} {u : Input d}

/-! ### Weather and input credentials -/

lemma prefix_mild (h : W.Good u) :
    W.c.Mild W.x.Eo W.forge.score.I (W.c.clip pre u.e) :=
  ((h.fits _ _ pre_sub).mono (subset_univ _)).mild

lemma ambient (h : W.Good u) (j : Act) :
    Hangar.Ambient W.c j.I (W.x.E j.band) ((W.job u).e j) := by
  cases j with
  | sky => exact (h.spectator _ _ Subset.rfl).mono (subset_univ _)
  | draft => exact (h.fits _ _ (act_sub .draft)).mono (subset_univ _)
  | paint => exact (h.fits _ _ (act_sub .paint)).mono (subset_univ _)

lemma paced (h : W.Good u) :
    (W.job u).Paced Art.depth 1 :=
  fun j => (ambient h j).pace

lemma agrees : (W.job u).Agrees u.e :=
  fun _ => (W.c.agrees_clip _ _).symm

structure Setup (W : Wizard d) : Prop where
  deep : Art.depth ≤ W.c.depth
  profiles : Book.Polished W.c W.x.Eo W.forge.toTip
  ok : W.spec.Ok W.x
  solves : Solves W.studio W.x.level W.writer
  ready : Art.Ready W.studio W.renderer
  feedback : Feedback.Kit W.c
  residual : Residual.Kit W.x

variable (s : Setup W)
include s

lemma span_eq : W.score.J = Ico 0.153 0.18 := by
  rw [MotionSchedule.J, s.solves.paid.1, s.solves.paid.2.1]
  norm_num [start, stop]

lemma deed (h : W.Good u) : Deed W.studio W.writer W.spec (W.job u) :=
  ⟨s.ok, fun j => (ambient h j).mild, s.profiles.profiles (prefix_mild h), h.wand, h.cue⟩

lemma flow (h : W.Good u) :
    Flows W.c W.x.Eo W.x.Et W.score (inlet W.studio) (gallery W.studio)
      (W.job u) (W.result u) :=
  s.solves.flows ⟨_, deed s h⟩

lemma radiant (h : W.Good u) :
    Radiant W.c W.x.Eo W.score u.e (W.J u) :=
  (flow s h).radiant agrees

variable [W.x.Tuned]

/-! ### Shape and nominal wake -/

lemma image (h : W.Good u) :
    Art.Image W.studio W.spec u.z (W.result u).payload := by
  have f := flow s h
  refine ⟨f.has, s.solves.canvas (deed s h), fun i => ?_⟩
  apply ((f.pace ⟨by decide, s.deep⟩ ⟨le_rfl, W.high_one⟩ (paced h)).2 i).weaken
  rw [W.c.tax_eq s.deep]
  weave

lemma color (h : W.Good u) : Art.Color W.x W.spec u.z (W.M u) :=
  s.ready.color (image s h)

lemma seam (h : W.Good u) :
    SupLe (W.J u W.score.b - curl (W.M u)) (Real.exp (-W.x.e 290.7)) := by
  apply ((flow s h).finish.trans (s.ready.seam (image s h))).mono
  rw [W.Q]
  weave

lemma restart (h : W.Good u) {Ω} (hr : W.Rejoins u Ω) :
    ∃ r : R3 → R3, Ω = curl (reVF (W.M u) + r) ∧ SpatiallyPeriodic ∞ W.x.L r ∧
      bcNorm memoryOrder r ≤ Real.exp (-W.x.e 290.9) := by
  have hc := color s h
  have hw := ((perX_infty_iff.mp hr.reg Art.depth).jetOn (by weave)).weaken hr.pace
  have he (y) : ‖Ω y - curl (reVF (W.M u)) y‖ ≤ Real.exp (-W.x.e 290.8) := by
    rw [← sub_add_sub_cancel (Ω y) (reVF (W.J u W.score.b) y)]
    apply ((norm_add_le ..).trans
      (add_le_add (hr.matchesJ y) (realSeam hc.smooth (seam s h) y))).trans
    weave
  obtain ⟨r, hs, hp, hj, hEq⟩ := s.residual.residue
    hr.reg.smooth hr.reg.per hr.sol hr.mean
      (hw.order (by decide)) (smooth_re hc.smooth) (per_re hc.per)
    (((jet_reVF hc.jet).order (by decide)).weaken (by weave)) he
  exact ⟨r, hEq, ⟨hs, hp⟩, hj.sup_le univ_nonempty⟩

/-! ### Feedback -/

lemma signal (h : W.Good u) : Feedback.Signal W.c W.x.Eo (W.emit u) :=
  s.feedback.signal W.allows (radiant s h)

lemma bill (h : W.Good u) (t) : Feedback.PaceBill W.c (W.E t) (W.emit u t) := by
  unfold E
  split
  · rename_i ht
    have hi : t ∈ W.score.J := by
      rw [span_eq s]
      exact ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩
    rw [emit, Feedback.emit_mem hi]
    exact s.feedback.bill W.allows_spec
      ((radiant s h).reg.slice _ (Ico_subset_Icc_self hi)) ((flow s h).spectator t ht)
  · exact (signal s h).bill _

lemma stamp (h : W.Good u) : W.Stamp u where
  paced := paced h
  agrees := agrees
  flows := flow s h
  color := color s h
  seam := seam s h
  wake_pace := (((color s h).jet.order (by decide)).sup_le univ_nonempty).trans (by weave)
  restart := restart s h
  bill := bill s h
  fax := s.feedback.rule (Feedback.cadence (radiant s h).toTrajectory)

/-! ### Analytic tests -/

lemma test {m U} (h : Tested m U) (hg : ∀ z ∈ disk, W.Good (U z)) :
    W.OutputTest m U := by
  have ht : TestJob m (fun z => W.job (U z)) :=
    ⟨fun j => (h.e.mono (subset_univ _)).clip _,
      s.profiles.test_profile ((h.e.mono (subset_univ _)).clip _) (fun _ hz => prefix_mild (hg _ hz)),
      h.w, h.z⟩
  have tr := s.solves.test ht (fun _ hz => ⟨_, deed s (hg _ hz)⟩)
  exact ⟨tr.emissions,
    s.feedback.test (fun _ hz => radiant s (hg _ hz)) (tr.emissions.mono (subset_univ _)),
    s.ready.test (fun _ hz => image s (hg _ hz)) tr.payload⟩

lemma valid : W.Kit where
  span := ⟨s.solves.paid.1, s.solves.paid.2.1.trans (by norm_num [stop])⟩
  issue := stamp s
  test := test s

end

lemma pack_eq [Scale] [Params] [Screens] [Width] [Script] [Script.Credited]
    {i : ℕ} {z f} (h : Art.Color (Root.system i) (Script.spec i) z f) :
    ⇑(pack i f) = reVF f := by
  have reg : SpatiallyPeriodic ∞ (Root.system i).L (reVF f) := ⟨smooth_re h.smooth, per_re h.per⟩
  have p : ∃ g : R.Mesh i, ⇑g = reVF f := by
    let f₀ : Sm memoryOrder := Sm.mk _ fun k => (perX_infty_iff.mp reg k).bc (scalePower_pos _ _)
    refine ⟨R.Mesh.mk f₀ reg.per (fun y hy => ?_), rfl⟩
    rw [Script.Credited.zone] at hy
    change reVF f y = 0 ∧ curl (reVF f) y = 0
    obtain ⟨hv, hc⟩ := h.quiet _ hy
    rw [curl_re h.smooth, hc, reVF, hv, map_zero]
    exact ⟨rfl, rfl⟩
  rw [pack, dite_eq_left p]
  exact p.choose_spec

public theorem trusted [KernelTheory] : WStep (Root.TunedTable Rental.Sound Grimoire.Sound Album.Paid
    Easel.Works Feedback.Granted Script.Credited) (: Trusted) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [Root.TunedTable.tuned, Rental.Sound.depth Art.depth, Grimoire.Sound.sound,
    Album.Paid.mounts, Easel.Works.ready, Feedback.Granted.grants, Residual.kit,
    Script.Credited.ok] with i tuned deep g a ready feed res ok
  have : (now i).x.Tuned := tuned
  have v : (now i).Kit := valid
    ⟨deep, (g.forge .early).toPolished, ok, a.solves, ready, feed .early, res⟩
  exact ⟨v, fun h => pack_eq (v.issue h).color⟩

end Wizard
end StableCascade.WakeConstruction

end

end OAI.MathematicalPhysics.NavierStokes
