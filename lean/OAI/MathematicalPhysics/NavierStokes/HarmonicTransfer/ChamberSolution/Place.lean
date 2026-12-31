module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.StripEquations
public import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Junction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.ElemReg
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint

/-!
# Wide strip equations, seam joining and exact overlap

We work over all times/stresses of a piece of movie
(`Yarn` with `Yarn.Good`). The goal here is a consistent whole-layer
motion.

* Prepare for unrolling: joint estimates via stress analyticity,
  and spools of layer data including a transported line field.
* Verify the equations of motion within each ribbon separately.
* Verify junctions: launch momentum (from rotational symmetry),
  vertical traces, jet caps (again via analyticity) for the dynamic seam
  theorem.
* Deduce genuine overlap throughout the stress disk.
  This is `Yarn.Good.overlap`, a key application of the Cloth theory
  (here with forcing, which vanishes at zero stress).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Filter Set FiberEquations
open scoped Matrix Topology FastCol

variable [Scale]

/-!
## Analytic stress parameters

Regularity and jet bounds on the joint fields. It is essential to
keep the scale of the loose disk in these jets: the working disk is
much smaller, but we still need cheap stress derivatives there.
-/

section

variable [p : Params]

def stressUnit : 𝓡 := cpowN (-p.B 255)

theorem stressUnit_ne : stressUnit ≠ 0 := (cpowN_pos _).ne'

theorem stressUnit_norm : ‖stressUnit‖ = Slot.sigLoose := norm_cpowN _

theorem mul_mem_loose (z : 𝓡) (hz : ‖z‖ < 1) : stressUnit * z ∈ loose := by
  change ‖_ * _‖ ≤ _
  rw [norm_mul, ← stressUnit_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) hz.le

theorem disc_loose {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {f : 𝓡 → Y}
    (hf : RigOn f loose) : Disc (fun z => f (stressUnit*z)) :=
  hf ((Disc.const stressUnit).mul Disc.id) mul_mem_loose

variable [FarApart]

theorem stress_pull {z} (hz : z ∈ disk) : ‖stressUnit⁻¹ * z‖ < 1 := by
  rw [norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.mpr stressUnit_ne), stressUnit_norm]
  exact lt_of_lt_of_le (show ‖z‖ < Slot.sigWorking from hz) (by tfast)

namespace Reel

def rollcell (f : Reel) (b : Block) (i : Strip) (s : 𝓡 × Site) :=
  (f s.1).cell b i s.2

private def pad (s : 𝓡 × Site) := (stressUnit⁻¹ * s.1, s.2)

private def runup (g : 𝓡 × Site → Patch 𝓡) (s : 𝓡 × Site) :=
  g (stressUnit * s.1, s.2)

omit [FarApart] in
private theorem retract (g) : (fun s => runup g (pad s)) = g := by
  funext s; simp [runup, pad, mul_inv_cancel_left₀ stressUnit_ne]

omit [FarApart] in
private theorem jet_pad (P : Set Site) (zero : (0 : Site) ∈ P) (s) :
    PositiveOrderJetBound (loose ×ˢ P) pad s ({z | ‖z‖ ≤ 1} ×ˢ P) := by
  refine map_of_affine (d := pad) ?_ ⟨by simp, zero⟩ ?_
  · intro x v
    unfold pad
    jets
    simp
  · exact fun v hv => ⟨by
      change ‖stressUnit⁻¹ * v.1‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr stressUnit_ne),
        stressUnit_norm]
      exact hv.1, hv.2⟩

variable [Skyline] {f : Reel} {F : Frame} {R : 𝓡 → ℝ} {I : Set 𝓡} {k : 𝓡 → 𝓡} {C : ℝ}

namespace Prints

variable (h : f.Prints F R I k C) (hi : IsOpen I) (b : Block) (i : Strip)
include h hi

omit hi [FarApart] in
private theorem slice {x} (hx : x ∈ sites I) :
    Disc (fun z => (f (stressUnit*z)).cell b i x) :=
  disc_loose (f := fun z => (f z).cell b i x) (h.rig b i hx)

omit [FarApart] in
private theorem joint :
    RegularOn (runup (f.rollcell b i)) ({z | ‖z‖ < 1} ×ˢ sites I) := by
  refine Disc.joint_bound (f := fun z => (f (stressUnit*z)).cell b i) (sites_open hi)
    (fun _ hz => (h.stamp _ (mul_mem_loose _ hz)).reg b i)
    (fun _ => h.slice b i) ?_
  have hp : heavyCap ∈ 𝓝 (0 : Site) :=
    continuous_norm.continuousAt.eventually
      (ge_mem_nhds (by simp only [norm_zero]; exact Real.exp_pos _))
  intro z hz vs
  obtain ⟨_, a⟩ := JetBound.word_bound (Y := Patch 𝓡) hp vs
  exact ⟨_, fun _ hx => a ((h.stamp _ (mul_mem_loose _ hz)).heavy b i hx)⟩

theorem reg : RegularOn (f.rollcell b i) (disk ×ˢ sites I) := by
  rw [← retract (f.rollcell b i)]
  exact (joint h hi b i).comp (((RegularOn.const _).mul RegularOn.id.fst).prod RegularOn.id.snd)
    (fun _ hs => ⟨stress_pull hs.1, hs.2⟩)

theorem heavy {s} (hs : s ∈ disk ×ˢ sites I) :
    JetBound (loose ×ˢ heavyCap) (f.rollcell b i) s (Real.exp (p.B 2000)) := by
  rw [← retract (f.rollcell b i)]
  exact JetBound.comp (f := pad) (Disc.joint_cjet
    (f := fun z => (f (stressUnit*z)).cell b i) (sites_open hi)
    (joint h hi b i) (fun _ => h.slice b i) hs.2
    (fun _ hz => (h.stamp _ (mul_mem_loose _ hz)).heavy b i hs.2) (stress_pull hs.1))
    (jet_pad _ (show ‖(0 : Site)‖ ≤ _ by simp [Real.exp_nonneg]) _)

theorem light {s} (hs : s ∈ disk ×ˢ sites I) :
    JetBound (loose ×ˢ lightCap (R s.2.t)) (Patch.light ∘ f.rollcell b i) s
      (Real.exp (p.B 240)) := by
  rw [← retract (Patch.light ∘ f.rollcell b i)]
  have zero : (0 : Site) ∈ lightCap (R s.2.t) := by
    change ‖(0 : Site)‖ ≤ _ ∧ _ * ‖(0 : 𝓡)‖ ≤ _
    simp [Real.exp_nonneg]
  refine JetBound.comp (f := pad) (Disc.joint_cjet
    (f := fun z => Patch.light ∘ (f (stressUnit*z)).cell b i)
    (sites_open hi) ?_ ?_ hs.2
    (fun _ hz => (h.stamp _ (mul_mem_loose _ hz)).light b i hs.2) (stress_pull hs.1))
    (jet_pad _ zero _)
  · have j := joint h hi b i
    have a := j.fst.fst
    exact ((a.fst.prod (a.snd.fst.prod (a.snd.snd.fst.prod
      (RegularOn.const 0)))).prod j.fst.snd).prod j.snd
  · intro x hx
    have j := h.slice b i hx
    have a := j.fst.fst
    exact ((a.fst.prodMk (a.snd.fst.prodMk (a.snd.snd.fst.prodMk
      (Disc.const 0)))).prodMk j.fst.snd).prodMk j.snd

end Prints
end Reel
end

/-! ## Spooling -/

open InteriorSeam
open PhysicalLayer (ax dt)

def Patch.values (i : Strip) (f : Patch 𝓡) : Values :=
  (f.v i, (f.film.m, f.h), f.film.p, 0)

def shelve (a : 𝓡 × Spot) : 𝓡 × Site :=
  (a.2.1.2, .ofVec a.2.1.1 a.1 a.2.2)

namespace Yarn

variable [par : Params]

variable (y : Yarn)

def window : Window :=
  ⟨y.I, y.run.isOpen, y.run.ord, y.start, y.start_mem, Slot.sigWorking, Real.exp_pos _⟩

/- Main spools. `stuff` carries the whole patch; `layer` and `line`
convert coordinates and forget auxiliary fields. It's for these last two
that we'll need overlap. -/
def stuff : Spool (Patch 𝓡) := fun b i => y.f.rollcell b i ∘ shelve
def layer : Spool Values := fun b i => Patch.values i ∘ y.stuff b i
def line : Spool AsymptoticVector3 := fun b i a => (y.stuff b i a).w i

def graph : Graph where
  region := {z | setQ z.1 z.2 ∈ y.C.tube}
  point z := y.F.place (node z.1) z.2
  rate z := (y.F.jac (node z.1) z.2)⁻¹

abbrev film (p) := y.layer.strip p
abbrev string (p) := y.line.atPin p

def slab : PhysicalLayer.Slab where
  top := wide.hi
  levels := wide.dom
  period := y.F.per
  base := y.window.base
  Y := y.layer.whole.place y.graph

def strand (p) (s) :=
  dirDerivWithin univ (0, y.string p s) ((y.film p).place y.graph) s

def scalar [Skyline] (s : Spot) := y.k s.1.2 * root (s.2 2)^2

def force [Skyline] (p) (s) :=
  y.scalar s • dirDerivWithin univ (0, y.string p s) (PhysicalLayer.unitVec ∘ y.strand p) s

omit par in
lemma regular_shelve : Regular shelve := by
  unfold shelve Site.ofVec Node.ofVec
  fun_prop

lemma room_open (p) : IsOpen (y.room p) := y.window.open_strip (open_ribbon p)

variable {y} {p : StripGridPoint} {s : Spot}

lemma probe_site (hs : s ∈ y.room p) : probe p s ∈ sites y.I :=
  ⟨hs.1.1, p.y_mem, hs.2⟩

namespace Good

variable [Skyline] [FarApart] (h : y.Good)
include h

lemma stuff : y.stuff.Regular y.window := fun b i =>
  (h.print.reg y.run.isOpen b i).comp (regular_shelve.mono (subset_univ _)) fun _ ha =>
    ⟨ha.2.1.2, ha.2.1.1, ha.1, ha.2.2⟩

lemma layer : y.layer.Regular y.window := by
  intro b i
  have r := (h.stuff b i).fst.fst
  have v := RegularOn.vec3 r.fst.fst r.fst.snd.fst
    ((RegularOn.const (pitch i)).mul r.fst.snd.snd)
  exact v.prod ((r.snd.fst.prod r.snd.snd.fst).prod
    (r.snd.snd.snd.prod (RegularOn.const 0)))

lemma line : y.line.Regular y.window := by
  intro b i
  have r := (h.stuff b i).fst.snd
  exact RegularOn.vec3 r.fst.fst r.fst.snd ((RegularOn.const (pitch i)).mul r.snd.fst)

lemma patch (p) : RegularOn (y.f.patch p) (y.room p) := h.stuff.atPin p

lemma patch_at (hs : s ∈ y.room p) : RegularAt (y.f.patch p) s :=
  (h.patch p).regAt ((y.room_open p).mem_nhds hs)

lemma film (p) : RegularOn (y.film p) (y.room p) := h.layer.atPin p

lemma high (hs : s ∈ y.room p) : RegularAt (y.film p).height s :=
  ((h.film p).regAt ((y.room_open p).mem_nhds hs)).snd.fst.snd

lemma stamp {σ} (hσ : σ ∈ disk) : (y.f σ).Stamp y.F y.R y.I (y.k σ) y.cost :=
  h.print.stamp σ (disk_loose hσ)

end Good
end Yarn

/-! ## Frame geometry and periods for a spool -/

lemma Frame.regular_jac {F : Frame} (hr : Regular F.wall) :
    Regular (fun z : Spot × 𝓡 => F.jac (node z.1) z.2) := by
  have h : Regular (fun z : Spot × 𝓡 => F.base (node z.1)) :=
    hr.comp ((regular_node.comp RegularOn.id.fst (mapsTo_univ _ _)).fst) (mapsTo_univ _ _)
  have d : Regular (fun z : Spot × 𝓡 => F.diff (node z.1)) :=
    (hr.cd uniqueDiffOn_univ (0, 1)).comp ((regular_node.comp RegularOn.id.fst (mapsTo_univ _ _)).fst)
      (mapsTo_univ _ _)
  unfold Frame.jac
  simp_rw [Smooth.g_eq hr]
  have r := (RegularOn.id (S := @univ (Spot × 𝓡))).snd
  exact (h.fst.fst.add (r.mul h.snd.fst)).mul
    ((h.snd.fst.mul (d.fst.snd.add (r.mul d.snd.snd))).sub
      (h.snd.snd.mul (d.fst.fst.add (r.mul d.snd.fst))))

namespace Yarn.Good

variable [Params] [Skyline] {y : Yarn} (h : y.Good)
include h

lemma smooth : y.F.Smooth := h.reg

lemma frame : y.graph.Regular where
  region := (Gap.Collar.Valid.open_tube h.valid).isOpen.preimage
    (continuous_iff_continuousAt.mpr fun _ => (regular_uncurry_setQ.regAt univ_mem).diff.continuousAt)
  point := by
    have e : y.graph.point = y.C.chart ∘ Function.uncurry setQ := funext fun _ => h.place _ _
    rw [e]
    exact h.valid.reg.comp (regular_uncurry_setQ.mono (subset_univ _)) fun _ => id
  rate := ((Frame.regular_jac h.reg).mono (subset_univ _)).inv fun _ a => (h.jac a).ne'
  positive := fun _ a => inv_pos.mpr (h.jac a)

end Yarn.Good

namespace Yarn

variable [Params]

inductive Shift (y : Yarn) : Spot → Prop
  | dx : y.Shift y.slab.dx
  | da : y.Shift PhysicalLayer.Slab.da

variable {y : Yarn} {s d : Spot} {p : StripGridPoint}

lemma Shift.lower (hd : y.Shift d) (s : Spot) :
    (s + d).1 = s.1 ∧ (s + d).2 2 = s.2 2 := by
  cases hd <;> simp [PhysicalLayer.Slab.dx, PhysicalLayer.Slab.da, asymptoticUnitVec]

namespace Good

variable [Skyline] [FarApart] (h : y.Good)
include h

lemma shift (hs : s ∈ y.room p) (hd : y.Shift d) : y.f.patch p (s + d) = y.f.patch p s := by
  unfold Reel.patch; rw [(hd.lower s).1]
  have a := h.stamp hs.1.2
  cases hd
  · rw [show probe p (s + y.slab.dx) =
        probe p s + ((((0, y.F.per), 0), 0), 0) from by
      simp [probe, node, Node.ofVec, PhysicalLayer.Slab.dx, asymptoticUnitVec]; rfl]
    exact a.meridian _ _ (probe_site hs)
  · rw [show probe p (s + PhysicalLayer.Slab.da) =
        probe p s + (((0, 2*cpi), 0), 0) from by
      simp [probe, node, Node.ofVec, PhysicalLayer.Slab.da, asymptoticUnitVec]]
    exact a.angle _ _ (probe_site hs)

lemma periodic (hs : s ∈ y.slab.full) (hd : y.Shift d) :
    y.layer.whole (s+d) = y.layer.whole s ∧ y.line.melt (s+d) = y.line.melt s := by
  have a := h.shift (p := readPin (s.2 2)) ⟨hs.1, (readPin_covers _).mem hs.2⟩ hd
  unfold Spool.whole Spool.melt
  rw [(hd.lower s).2]
  exact ⟨congrArg (Patch.values _) a, congrArg (Patch.w · _) a⟩

end Good
end Yarn

/-! ## Wide-label ribbon equations -/

namespace Yarn

variable [par : Params]

def lens (y : Yarn) (p : StripGridPoint) (s : Spot) : Lens :=
  ⟨s, p.block, p.strip, pitch p.strip, p.y, p.localQ, y.f⟩

namespace Good

variable [Skyline] [FarApart] {y : Yarn} {p : StripGridPoint} {s : Spot} (h : y.Good) (hs : s ∈ y.room p)
include h hs

theorem acts : (y.lens p s).Acts y.F (weight (y.k s.1.2) p.block p.strip (probe p s)) := by
  obtain ⟨J, hj, ht, hw⟩ := (h.stamp hs.1.2).auth _ hs.1.1
  have g : (y.lens p s).Focus J :=
    ⟨pitch_ne_zero _, cd_probe p, (sites_open hj).mem_nhds ⟨ht, p.y_mem, hs.2⟩, h.patch_at hs⟩
  exact g.acts hw h.smooth rfl

theorem velocity :
    Trip.cyl (s.2 1) ((y.film p).D ((y.film p).place y.graph) s) = (y.f.patch p s).vel :=
  (h.acts hs).velocity

theorem surface : SurfaceAt (y.film p) y.graph s where
  mem := h.tube _ hs
  height := (eq_inv_mul_iff_mul_eq₀ (h.jac (h.tube _ hs)).ne').mpr (h.acts hs).height
  det := (h.smooth.det (h.high hs)).trans (congrArg Neg.neg (h.acts hs).height)

theorem len : clen (y.strand p s) * (y.f.patch p s).thread.k = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg (clen_nonneg _)
    ((h.dense _ hs.1.2).sign _ _ (probe_site hs)).le) zero_le_one).mp
  rw [mul_pow, sq_clen, one_pow]
  exact (h.acts hs).norm

theorem thick : ‖y.strand p s‖ * ‖(y.f.patch p s).thread.k‖ = 1 := by
  simpa only [norm_mul, norm_clen, norm_one] using congrArg norm (h.len hs)

theorem direction : (PhysicalLayer.unitVec ∘ y.strand p) =ᶠ[𝓝 s] (y.lens p s).direction y.F := by
  filter_upwards [(y.room_open p).eventually_mem hs] with z hz
  exact congrArg (· • (y.strand p z)) (inv_eq_of_mul_eq_one_right (h.len hz))

omit hs in
theorem sound : Sound y.window y.graph y.layer where
  graph := h.frame
  regular := h.layer
  positive _ _ hz := (h.dense _ hz.1.2).positive _ _ (probe_site hz)
  surface _ _ := h.surface
  continuity _ _ hz := (h.acts hz).continuity
  collar p _ hz rim := mul_eq_zero_of_right (pitch p.strip)
    ((h.stamp hz.1.2).quiet _ _ (probe_site hz) rim)

variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

theorem force : y.force p s =
    weight (y.k s.1.2) p.block p.strip (probe p s) •
      (y.lens p s).along ((y.lens p s).direction y.F) s := by
  have r : root (s.2 2) = Skyline.thread p.block p.strip (probe p s).q :=
    thread_masked.eq hs.2
  rw [Yarn.force, scalar, r, dirDerivWithin_congr_near (h.direction hs)]
  rfl

theorem marker :
    (y.film p).v s 2 * dirDerivWithin univ 1 root (s.2 2) = 0 ∧
    (y.film p).v s 2 * dirDerivWithin univ 1 cut (s.2 2) = 0 :=
  mask_slope p hs.2 (fun n g =>
    mul_eq_zero_of_right (pitch p.strip) ((h.stamp hs.1.2).marker _ _ (probe_site hs) n g))

theorem motion : MotionAt (y.film p) y.graph s (y.force p s) := by
  intro i
  rw [dotProduct_comm, h.force hs]
  exact (h.acts hs).momentum i

end Good
end Yarn

/-!
## Launch momentum

At launch the volume motion has no swirl and meridian
components do not depend on angle; the momentum form has
angular component zero and angle-independent axial component.
-/

namespace Yarn

variable [par : Params]
variable {y : Yarn} {p p' : StripGridPoint} {s s' : Spot}

def mom (y : Yarn) (p) := (y.film p).momentum y.graph

namespace Good

variable [Skyline] [FarApart]
variable (h : y.Good)
include h

lemma mom_eq (hs : s ∈ y.room p) (i) (ha : (y.f.patch p s).vel.a = 0) :
    y.mom p i s =
      let n : Node := ((node s).1, 0)
      let a := (y.f.patch p s).vel
      let H := (y.film p).height
      let b := y.F.base n
      a.r * (asymptoticUnitVec i 0 * y.F.er n (H s) + dirDerivWithin univ (ax i) H s * b.nr) +
        a.z * (asymptoticUnitVec i 0 * y.F.ez n (H s) + dirDerivWithin univ (ax i) H s * b.nz) := by
  have e := (h.smooth.dirDerivWithin_place (h.high hs) (asymptoticUnitVec i)).2
  change Trip.cyl (s.2 1) (dirDerivWithin univ (axis i) ((y.film p).place y.graph) s) = _ at e
  rw [mom, Film.momentum, ← cyl_dot (s.2 1), h.velocity hs, e, ha, zero_mul, add_zero]; rfl

omit [FarApart] in
lemma room (hs : s ∈ studio y.K p) : s ∈ y.room p := ⟨⟨h.sub hs.1.1, hs.1.2⟩, hs.2⟩

omit h par [Skyline] [FarApart] in
lemma parts {f g : Patch 𝓡} (e : Patch.head f = Patch.head g) :
    f.h = g.h ∧ f.film.m = g.film.m := Prod.mk.inj (Prod.mk.inj e).2

/-- To match axial momentum at launch, match axial position and match the head
(velocity, height and mass) along the axial line. The line allows comparison
of the axial derivatives of height without any time derivatives or any
openness requirement on the launch set. -/
lemma mom_match (hs : s ∈ studio y.K p) (hs' : s' ∈ studio y.K p')
    (he : (node s).1 = (node s').1)
    (eq : ∀ a : 𝓡, Patch.head (y.f.patch p (s + a • ax 0)) =
                     Patch.head (y.f.patch p' (s' + a • ax 0))) :
    y.mom p 0 s = y.mom p' 0 s' := by
  have d := dirDerivWithin_test (h.high (h.room hs)) (h.high (h.room hs')) (ax 0) (ax 0)
    (.of_forall fun a => (parts (eq a)).1)
  have e := eq 0; simp only [zero_smul, add_zero] at e
  have a : (y.f.patch p s).vel = (y.f.patch p' s').vel := congrArg Prod.fst e
  have b : (y.film p).height s = (y.film p').height s' := (parts e).1
  rw [h.mom_eq (h.room hs) _ (h.roll.angle _ hs), h.mom_eq (h.room hs') _ (h.roll.angle _ hs')]
  dsimp only
  rw [he, d, a, b]

lemma mom_angle (hs : s ∈ studio y.K p) : y.mom p 1 s = 0 := by
  have d := dirDerivWithin_still (h.high (h.room hs)) (ax 1) fun a =>
    (parts (h.roll.spin _ a hs)).1
  rw [h.mom_eq (h.room hs) _ (h.roll.angle _ hs)]
  simp [asymptoticUnitVec, d]

omit h [FarApart] [Skyline] in
lemma glide {K} (hs : s ∈ studio K p) (a : 𝓡) (i) (hi : i ≠ 2) :
    s + a • ax i ∈ studio K p := by
  -- Separate these two coordinate equalities to keep kernel replay cheap.
  have back (x : Spot) (h : x.1 = s.1) (z : x.2 2 = s.2 2) : x ∈ studio K p := by
    simpa [studio, h, z] using hs
  exact back _ (by simp [ax]) (by simp [ax, asymptoticUnitVec, hi.symm])

lemma mom_spin (hs : s ∈ studio y.K p) (a : 𝓡) :
    y.mom p 0 (s + a • ax 1) = y.mom p 0 s := by
  apply h.mom_match (glide hs _ _ (by decide)) hs
  · simp [node, Node.ofVec, ax, asymptoticUnitVec]
  · intro b; rw [add_right_comm]; exact h.roll.spin _ a (glide hs b 0 (by decide))

lemma symmetric (hz : s ∈ studio y.K p) :
    y.string p s = asymptoticUnitVec 1 ∧ dirDerivWithin univ (ax 1) (y.film p).m s = 0 := by
  have hs := h.room hz
  have r := (h.film p).regAt ((y.room_open p).mem_nhds hs)
  exact ⟨h.roll.tie _ hz, dirDerivWithin_still r.snd.fst.fst (ax 1)
    (fun a => (parts (h.roll.spin _ a hz)).2)⟩

lemma place_reg (p) : RegularOn ((y.film p).place y.graph) (y.room p) :=
  h.frame.point.comp (RegularOn.id.prod (h.film p).snd.fst.snd) fun _ => h.tube p

lemma mom_reg (p i) : RegularOn (y.mom p i) (y.room p) := by
  have r := h.film p
  have ry := h.place_reg p
  exact (ry.dir ((RegularOn.const (1, 0)).prod r.fst) (y.room_open p)).dot
    (ry.dir (.const _) (y.room_open p))

end Good
end Yarn

/-! ## Joining launch momentum -/

section

variable {p p' : StripGridPoint} {s : Spot}

variable [Params]

lemma near_rooms {K} (a : p.Adj p') (hs : s.1 ∈ base K) (h : ‖s.2 2 - p'.offset‖ ≤ wide.margin) :
    s ∈ studio K p ∧ s ∈ studio K p' :=
  ⟨⟨hs, (edge_rim (.inr (adjacent_upper a)) h).1⟩, ⟨hs, (edge_rim (.inl rfl) h).1⟩⟩

namespace Yarn.Good

variable [Skyline] [FarApart] {y : Yarn} (h : y.Good)
include h

lemma stitches (a : p.Adj p') (hs : s.1 ∈ y.window.base) (e : s.2 2 = p'.offset) :
    (y.film p).height s = (y.film p').height s ∧
    (y.film p).pressure s = (y.film p').pressure s := by
  obtain ⟨_, _, ht, hu⟩ := (h.stamp hs.2).auth _ hs.1
  apply Prod.mk.inj
  change stitch (y.f.patch p s) = stitch (y.f.patch p' s)
  unfold Reel.patch probe
  rw [e, StripGridPoint.localQ_stop, a.offset, StripGridPoint.localQ, sub_self, zero_div, StripGridPoint.stop_zero, StripGridPoint.start_zero]
  exact hu.stitch_adj ht a

lemma weld (a : p.Adj p') (hs : s.1 ∈ ChamberSolution.base y.K)
    (d : ‖s.2 2 - p'.offset‖ ≤ wide.margin) :
    y.mom p 0 s = y.mom p' 0 s := by
  obtain ⟨l, r⟩ := near_rooms a hs d
  refine h.mom_match l r rfl fun b =>
    h.roll.seams a (glide l b 0 (by decide)).1 ?_
  simpa [ax, asymptoticUnitVec] using d

omit [FarApart] in
lemma begin_mem (hs : s ∈ y.room p) : y.window.initial s ∈ studio y.K p :=
  ⟨⟨h.start, hs.1.2⟩, hs.2⟩

lemma launch (hs : s ∈ y.room p) {b} (e : y.mom p 0 (y.window.initial s) = b s) :
    LaunchAt y.window (y.film p) y.graph 0 b s := by
  have z (i) : dirDerivWithin univ (axis i) (y.film p).init s = 0 := dirDerivWithin_const 0 _
  constructor
  · rw [z, zero_add]; exact e
  · rw [z]; exact h.mom_angle (h.begin_mem hs)
  · rw [z, zero_mul]

lemma begin_reg (p) : RegularOn (y.mom p 0 ∘ y.window.initial) (y.room p) :=
  (h.mom_reg p 0).comp (((RegularOn.const _).prod RegularOn.id.fst.snd).prod RegularOn.id.snd)
    fun _ => y.window.initial_mem

lemma begin_spin (hs : s ∈ y.room p) :
    dirDerivWithin univ (axis 1) (y.mom p 0 ∘ y.window.initial) s = 0 := by
  apply dirDerivWithin_still ((h.begin_reg p).regAt ((y.room_open p).mem_nhds hs))
  intro a
  have e : y.window.initial (s + a • axis 1) = y.window.initial s + a • axis 1 := by
    simp [axis, Window.initial]
  rw [Function.comp_apply, e]
  exact h.mom_spin (h.begin_mem hs) a

theorem joined : Joined y.window y.graph y.layer := by
  refine ⟨wide.margin, wide.margin_pos, le_rfl, ?_⟩
  intro p p' a
  have d {s} (hs : s ∈ y.window.strip (Metric.closedBall p'.offset wide.margin)) :
      ‖s.2 2 - p'.offset‖ ≤ wide.margin := by rw [← dist_eq_norm]; exact hs.2
  refine
    { height := fun _ hs e => (h.stitches a hs.1 e).1
      pressure := fun _ hs e => (h.stitches a hs.1 e).2
      init := fun _ _ _ => Eq.refl (0 : 𝓡)
      mass := fun s hs e => (parts (h.roll.seams a ⟨e ▸ h.start, hs.1.2⟩ (d hs))).2
      momentum := ⟨0, _, (h.begin_reg p).mono
        (fun _ hs => (near_rooms a hs.1 (d hs)).1), ?_⟩ }
  intro s hs
  obtain ⟨l, r⟩ := near_rooms a hs.1 (d hs)
  exact ⟨h.begin_spin l, h.launch l rfl,
    h.launch r (h.weld a (h.begin_mem l).1 (d (y.window.initial_mem hs))).symm⟩

end Yarn.Good
end

/-!
## Jet budgets in ribbons

We will use a very expensive cap (isotropic except in stress) to derive
overlap. For actual physical tags we use instead the cheap
non-pressure caps allowing a fast time rate. Both are *joint*, in
particular with cheap stress derivatives on the working disk.
-/

lemma slices {A} {d : Spot} (e : ‖d‖ ≤ A) :
    ‖d.1.1‖ ≤ A ∧ ‖d.1.2‖ ≤ A ∧ ∀ i, ‖d.2 i‖ ≤ A := by
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at e
  exact ⟨e.1.1, e.1.2, fun i => (norm_le_pi_norm _ _).trans e.2⟩

lemma probe_bound {A B} (ab : A ≤ B) (b : ‖eta‖⁻¹ * A ≤ B) (p : StripGridPoint) {d : Spot}
    (a : ‖d.1.1‖ ≤ A) (c : ∀ i, ‖d.2 i‖ ≤ A) : ‖siteD (InteriorSeam.pitch p.strip) d‖ ≤ B := by
  simp only [siteD, node, Node.ofVec, Prod.norm_def, max_le_iff, norm_zero,
    norm_mul, norm_inv, norm_pitch]
  exact ⟨⟨⟨⟨a.trans ab, (c 0).trans ab⟩, (c 1).trans ab⟩, (norm_nonneg _).trans (a.trans ab)⟩,
    (mul_le_mul_of_nonneg_left (c 2) (by positivity)).trans b⟩

variable {P : Set Spot} {s : Spot} {A : ℝ}

lemma pitched {f : Spot → 𝓡} (c : JetBound P f s A) (i : Strip) :
    JetBound P (fun s => pitch i * f s) s A :=
  ((JetBound.const _).mul c).mono (mul_le_of_le_one_left c.nonneg
    ((norm_pitch _).le.trans norm_eta_le_one))

lemma Patch.cjet_w {f : Spot → Patch 𝓡} (c : JetBound P (Patch.thread ∘ f) s A) (i) :
    JetBound P (fun s => (f s).w i) s A :=
  JetBound.vec3 c.fst.fst c.fst.snd (pitched c.snd.fst i)

lemma Patch.cjet_v {f : Spot → Patch 𝓡} (c : JetBound P (fun s => (f s).film.1) s A) (i) :
    JetBound P (fun s => (f s).v i) s A :=
  JetBound.vec3 c.fst c.snd.fst (pitched c.snd.snd i)

lemma Patch.cjet_values {f : Spot → Patch 𝓡} (c : JetBound P f s A) (i) :
    JetBound P (Patch.values i ∘ f) s A := by
  have a := c.fst.fst
  exact (cjet_v a.fst i).prod_same ((a.snd.fst.prod_same a.snd.snd.fst).prod_same
    (a.snd.snd.snd.prod_same (.zero c.nonneg)))

variable [par : Params]

abbrev denseCost := Real.exp (par.B 242)
abbrev bulky := par.B 2001
abbrev toe := Slot.sigLoose

def fineCap : Set Spot := seamBox Slot.sigWorking bulky
def toeCap (r : ℝ) : Set Spot := {d | ‖d‖ ≤ toe ∧ r * ‖d.1.1‖ ≤ toe}

lemma toe_spatial (v : AsymptoticVector3) (hv : ‖v‖ ≤ toe) (r : ℝ) : (0, v) ∈ toeCap r := by
  simp [toeCap, Prod.norm_def, hv, (Real.exp_pos _).le]

namespace Yarn

variable [FarApart]

lemma pull_heavy (p) (x) : PositiveOrderJetBound fineCap
    (fun s => (s.1.2, probe p s)) x (loose ×ˢ heavyCap) := by
  exact map_of_affine (fun z d => HasRegularDerivAlongAt.id.fst.snd.prod (cd_probe p z d))
    ⟨norm_zero.le.trans (by tfast), norm_zero.le.trans (by tfast)⟩
    fun _ h => ⟨h.2.1.trans (by tfast), probe_bound (by tfast) (by tfast) p h.1
      (fun i => (norm_le_pi_norm _ _).trans h.2.2)⟩

lemma pull_light (p) (x) (r : ℝ) :
    PositiveOrderJetBound (toeCap r) (fun s => (s.1.2, probe p s)) x (loose ×ˢ lightCap r) := by
  refine map_of_affine (fun z d => HasRegularDerivAlongAt.id.fst.snd.prod (cd_probe p z d))
    ⟨norm_zero.le.trans (by tfast), ⟨norm_zero.le.trans (by tfast), ?_⟩⟩
    fun _ h => ⟨(slices h.1).2.1,
      probe_bound (by tfast) (by tfast) p (slices h.1).1 (slices h.1).2.2, h.2.trans (by tfast)⟩
  change r * ‖(0 : 𝓡)‖ ≤ _
  rw [norm_zero, mul_zero]
  exact (Real.exp_pos _).le

namespace Good

variable [Skyline] {y : Yarn} {p : StripGridPoint} (h : y.Good)
include h

lemma fine_patch (hs : s ∈ y.room p) :
    JetBound fineCap (y.f.patch p) s (Real.exp (par.B 2000)) :=
  (h.print.heavy y.run.isOpen _ _ ⟨hs.1.2, probe_site hs⟩).comp (pull_heavy p s)

lemma toe_patch (hs : s ∈ y.room p) :
    JetBound (toeCap (y.R s.1.1)) (Patch.light ∘ y.f.patch p) s fare :=
  (h.print.light y.run.isOpen _ _ ⟨hs.1.2, probe_site hs⟩).comp (pull_light p s _)

lemma caps_layer : y.layer.Caps y.window bulky :=
  fun p _ hs => (Patch.cjet_values (h.fine_patch hs) p.strip).mono (by tfast)

lemma caps_line : y.line.Caps y.window bulky :=
  fun p _ hs => (Patch.cjet_w (h.fine_patch hs).fst.snd p.strip).mono (by tfast)

lemma toe_w (hs : s ∈ y.room p) : JetBound (toeCap (y.R s.1.1)) (y.string p) s fare :=
  Patch.cjet_w (f := y.f.patch p) (h.toe_patch hs).fst.snd p.strip

lemma toe_v (hs : s ∈ y.room p) : JetBound (toeCap (y.R s.1.1)) (y.film p).v s fare :=
  Patch.cjet_v (f := y.f.patch p) (h.toe_patch hs).fst.fst.fst p.strip

omit [FarApart] in
lemma lower (hs : s ∈ y.room p) : denseCost⁻¹ ≤ ‖(y.film p).m s‖ :=
  let d := h.dense _ hs.1.2
  (inv_le_comm₀ (Real.exp_pos _) (norm_pos_iff.mpr
    (d.positive _ _ (probe_site hs)).ne')).mpr (d.lower _ _ (probe_site hs))

/-! ## Proving exact overlap -/

lemma strand (p s) (hs : s ∈ y.room p) : y.strand p s ≠ 0 :=
  norm_ne_zero_iff.mp (left_ne_zero_of_mul ((h.thick hs).trans_ne one_ne_zero))

variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]
open InteriorSeam.Seam

omit [FarApart] in
lemma scalar_reg : RegularOn y.scalar y.slab.full :=
  (h.regular_k.comp RegularOn.id.fst.snd (mapsTo_univ _ _)).mul
    ((thread_masked.reg.comp (RegularOn.id.snd.apply 2) (fun _ hs => hs.2)).pow 2)

private lemma junction : Junction y.window y.graph y.layer y.force bulky where
  toSound := h.sound
  joined := h.joined
  caps := h.caps_layer
  force_reg p := by
    have ho := y.room_open p
    have hw := (RegularOn.const (0 : 𝓡 × 𝓡)).prod (h.line.atPin p)
    have hy := h.place_reg p
    have ht : RegularOn (y.strand p) (y.room p) := hy.dir hw ho
    have hn : RegularOn (PhysicalLayer.unitVec ∘ y.strand p) (y.room p) :=
      ((ht.clen (h.strand p)).inv (fun s hs => (clen_pos.mpr (h.strand p s hs)).ne')).smul ht
    exact (h.scalar_reg.mono (fun _ hs => ⟨hs.1, ribbon_sub p hs.2⟩)).smul (hn.dir hw ho)
  motion _ _ hs _ := h.motion hs

/-- Exact overlap for both spools.

Apply the dynamic seam theorem in a uniform collar about each junction.
The load scalar is higher order (vanishes at zero stress), since the
stress-force coefficient is. The seam theorem needs only regularity of
the scalar, not quantitative bounds on it. -/
lemma overlap : y.layer.Overlap y.window ∧ y.line.Overlap y.window := by
  obtain ⟨δ, hd, prep⟩ := h.junction.prepare
  suffices pair : ∀ p p' : StripGridPoint, p.Adj p' → ∀ s : Spot, s.1 ∈ y.window.base →
      ‖s.2 2 - p'.offset‖ ≤ δ →
      y.layer.strip p s = y.layer.strip p' s ∧ y.string p s = y.string p' s from
    ⟨⟨δ, hd, fun _ _ hp _ hs hq => (pair _ _ hp _ hs hq).1⟩,
     ⟨δ, hd, fun _ _ hp _ hs hq => (pair _ _ hp _ hs hq).2⟩⟩
  intro p p' hp s hs hq
  obtain ⟨c, S, ew, eg, ec, x, u, tr, hm, hd'⟩ := prep hp hs hq
  have mem {z} (hz : z ∈ c.dom) : z.1 ∈ y.window.base := by rw [← ew]; exact hz.1
  let L : Load c := {
    factor := fun x => (csqrt x)⁻¹
    regular := regularOn_csqrt.inv (fun _ h => (csqrt_pos.mpr h).ne')
    coeff := y.scalar
    reg := h.scalar_reg.mono fun _ hz => ⟨mem hz, ribbon_sub p (x.sub hz.2)⟩
    higher := fun z hz => by
      rw [scalar, hz.2.1, h.zero, zero_mul]
  }
  have attach (p) (a : Junction.Side y.layer y.force S p) :
      ∃ t : Thread a.face L, t.w = y.string p := by
    have sub : c.dom ⊆ y.room p := fun _ hz => ⟨mem hz, a.sub hz.2⟩
    refine ⟨{
      w := y.string p
      reg := (h.line.atPin p).mono sub
      jet := fun z hz => by rw [ec, ew]; exact h.caps_line p z (sub hz)
      start := fun z hz e =>
        (h.symmetric ⟨⟨by rw [e, ew]; exact h.start, (mem hz).2⟩, (sub hz).2⟩).1
      transported := fun _ hz => (h.acts (sub hz)).transport
      strand := fun z hz => by rw [eg]; exact h.strand p z (sub hz)
      force := fun _ _ => by rw [eg]; rfl
    }, rfl⟩
  obtain ⟨tx, ex⟩ := attach p x
  obtain ⟨ty, ey⟩ := attach p' u
  rw [← ex, ← ey]
  exact tx.overlap ty tr hm hd'

end Good
end Yarn

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
