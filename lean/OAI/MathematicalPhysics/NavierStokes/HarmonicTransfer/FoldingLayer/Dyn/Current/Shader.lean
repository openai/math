module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Current.PhysicalEstimatesOnFoldingPiece
public import OAI.Analysis.AsymptoticField.Material
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Stress.Direction
import OAI.Analysis.AsymptoticField.Stress.Bounds

/-!
# Physical evolution on a folding piece

## The material coordinate change

On a step path the charts change in time, both from the driver and from
the registration rate. Hence a modified label velocity. Here we check
the velocities correspond (on the entire clear zone of interest), and
check material identities there for scalar fields.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current.StepPath
open Analysis.AsymptoticField Set Filter Material Function
open scoped FastCol Matrix Topology

variable [Scale] [Params] [Setup]

section
variable (r : StepPath)

/-- Physical and label velocities. -/
def vel (t : 𝓡) := (raw (r.atTime t)).vel ((play r.i).cmd t) μ
def base (t : 𝓡) (x : Lab) := r.clock • drift (r.atTime t) x

/-- Material derivative on labels. -/
def material {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (t : 𝓡) (f : Sheet Y) :=
  rate t (r.base t) (r.track f)

def deep (x : Lab) := 20 < route.level r.i x

variable {r}
lemma deep.clear {x} (hx : r.deep x) {t} : 1 ≤ level (r.atTime t) x :=
  (le_trans (by norm_num) hx.le)

end

namespace Runs
variable {r : StepPath} (h : r.Runs) {t} (ht : t ∈ times)
include h ht
local notation "S" => r.atTime t

lemma deep_near {x} (hx : r.deep x) : ∀ᶠ z in 𝓝 x, r.deep z :=
  near_gt (h.ready ht) hx

lemma patch {x} (hx : r.deep x) :
    ∀ᶠ p in 𝓝 (t, x), p.1 ∈ times ∧ r.deep p.2 :=
  (continuousAt_fst.eventually (times_open.mem_nhds ht)).and
    (continuousAt_snd.eventually (h.deep_near ht hx))

lemma time_var (k x) :
    dirDerivWithin univ 1 (fun u => readVar k (r.atTime u) x) t =
      r.clock * rhs S x k :=
  dirDerivWithin_of_hasDerivAt (hasDerivAt_pi.mp (h.deriv ht x) k)

lemma regular_T : Regular (T S) :=
  ((h.ready ht).frame.fields leaf_mem).reg

lemma joint_place (x) :
    RegularAt (uncurry (r.track Scene.place)) (t, x) := by
  let hs := h.ready ht
  rw [show r.track Scene.place = fun u y => (play r.i).f u (route.place r.i y) from
    funext fun u => funext (r.place u)]
  exact (hs.wave.joint.regAt (arena_near ht _)).comp (p := (t, x)) (f := fun p : 𝓡 × Lab =>
    (p.1, route.place r.i p.2))
    (RegularAt.id.fst.prod ((hs.data.regular_place.regAt univ_mem).comp RegularAt.id.snd))

lemma time_place (x) :
    dirDerivWithin univ 1 (fun u => (r.atTime u).place x) t =
      (play r.i).cmd t ((S).place x) := by
  simp only [r.place]
  exact dirDerivWithin_of_hasDerivAt ((h.ready ht).wave.ode ht x)

variable [FarApart]

lemma time_Z (x) :
    dirDerivWithin univ 1 (fun u => Z (r.atTime u) x) t =
      (play r.i).cmd t (Z S x) + r.clock • (rise S x • up S x) := by
  have de : HasRegularDerivAlongAt t 1 (fun u => eta (r.atTime u) x) (r.clock * rise S x) :=
    ⟨(silk_eta.tested.localReg h ht x).comp (f := fun u => (u, x)) (RegularAt.id.prod (.const x)),
      h.time_var ht .eta x⟩
  have dx : HasRegularDerivAlongAt t 1 (fun u => slideAt (r.atTime u) x)
      ((r.clock * rise S x) • asymptoticUnitVec 2) := by
    simpa only [slideAt, slide, zero_add] using
      (HasRegularDerivAlongAt.const x).add (de.smul_const (asymptoticUnitVec 2))
  have hr := h.joint_place ht (slideAt S x)
  refine ((HasRegularDerivAlongAt.id.prod dx).after _ hr).eqn.trans ?_
  rw [hr.dirDerivWithin_pair, dirDerivWithin_smul_dir, mul_smul,
    up_eq (h.ready ht)]
  exact congrArg₂ (· + ·) (h.time_place ht _) (by rw [dirDerivWithin_univ]; rfl)

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [Fabric Y]

lemma material_dc {f : Sheet Y} {p A} (hf : Silk f p A) (x) :
    HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry (r.track f)) (r.material t f x) :=
  ⟨hf.tested.localReg h ht x, rfl⟩

lemma material_eq {f : Sheet Y} {p A} (hf : Silk f p A) (x) :
    r.material t f x = dirDerivWithin univ 1 (fun u => f (r.atTime u) x) t +
      r.clock • along speedX speedY f S x := by
  rw [material, rate_eq (hf.tested.localReg h ht x), base, dirDerivWithin_smul_dir]
  exact congrArg (_ + r.clock • ·) (hf.dc_along (h.ready ht) _ _ x).eqn

lemma material_var (k x) :
    r.material t (readVar k) x =
      r.clock * (rhs S x k + along speedX speedY (readVar k) S x) := by
  rw [h.material_eq ht (silk_readVar k), h.time_var ht, mul_add, smul_eq_mul]

end

lemma pigment_rate (p x) : r.material t (pigment p) x = 0 := by
  rw [pigment, h.material_var ht, rhs]
  exact (congrArg (r.clock * ·) (neg_add_cancel _)).trans (mul_zero _)

lemma offset_rate (x) : r.material t offset x = -(r.clock * speedY S x) := by
  rw [offset, h.material_var ht, rhs, ← mul_neg]
  unfold offset
  rw [sub_add_eq_add_sub, neg_add_cancel, zero_sub]

lemma angle_dc (x) :
    HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry (r.track geoAngle)) 0 := by
  have e : r.base t x 1 = r.clock * speedY S x := by
    simp [base, drift, span, T, leaf_eq, asymptoticUnitVec]
  rw [show (0 : 𝓡) = r.base t x 1 + r.material t offset x by
    rw [e, h.offset_rate ht, add_neg_cancel]]
  exact (HasRegularDerivAlongAt.id.snd.apply 1).add (h.material_dc ht silk_offset x)

lemma pigment_dc (p x) :
    HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry (r.track (pigment p))) 0 := by
  rw [← h.pigment_rate ht p x]
  exact h.material_dc ht (silk_pigment p) x

lemma tagged_dc (x) :
    HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry (r.track tagged)) 0 := by
  have d := (h.angle_dc ht x).after circle (regular_circle.regAt univ_mem)
  have D := ((h.pigment_dc ht .radius x).smul d).add
    ((h.pigment_dc ht .height x).smul_const (asymptoticUnitVec 2))
  rw [dirDerivWithin_zero_dir, zero_smul, smul_zero, zero_smul, add_zero, add_zero] at D
  exact D

omit [FarApart] in
lemma resolve {x} (hx : r.deep x) :
    along speedX speedY Z S x + rise S x • up S x = wind S (Z S x) := by
  have c₆ : cut 6 S x = 1 := cut_one (le_trans (by norm_num) hx.le)
  have c : cut 10 S x = 1 := cut_one (le_trans (by norm_num) hx.le)
  rw [along, rise, speedX, speedY, c, one_mul, one_mul, one_mul, localWind, c₆, one_smul]
  exact ((pairs (h.ready ht) hx.clear).split _).symm

variable [NearlyInternal.ColKernelTheory]

lemma vel_eq (y) :
    r.vel t y = (play r.i).cmd t y + r.clock • wind S y := by
  rw [vel, Raw.vel, wind_eq (h.ready ht), smul_smul, clock, div_eq_mul_inv]
  rfl

lemma drives {x} (hx : r.deep x) :
    rate t (r.base t) (r.track Z) x = r.vel t (Z S x) := by
  change r.material t Z x = _
  rw [h.vel_eq ht, h.material_eq ht silk_Z, h.time_Z ht, ← h.resolve ht hx,
    add_assoc, ← smul_add, add_comm (rise S x • _)]

omit [NearlyInternal.ColKernelTheory] in
lemma chartReg (x) :
    RegularAt (uncurry (r.track Z)) (t, x) :=
  silk_Z.tested.localReg h ht x

lemma regular_vel : Regular (r.vel t) := by
  rw [funext (h.vel_eq ht)]
  exact ((h.ready ht).wave.reg ht).add ((RegularOn.const _).smul (regular_wind (h.ready ht)))

lemma tag_rate {x} (hx : r.deep x) :
    rate t (r.vel t) (r.track tag) (Z S x) = 0 := by
  change rate t _ _ (r.track Z t x) = 0
  rw [← rate_change (h.chartReg ht x) (h.drives ht hx) (tested_tag.localReg h ht _)]
  refine (rate_congr (g := r.track (fun s y => (pigment .flag s y, tagged s y))) ?_).trans
    ((h.pigment_dc ht .flag x).prod (h.tagged_dc ht x)).eqn
  exact (h.patch ht hx).mono fun _ hq => eval_tag (h.ready hq.1) hq.2.clear

lemma regular_base : Regular (r.base t) :=
  (RegularOn.const _).smul
    (((silk_speedX.reg (h.ready ht)).smul (h.regular_T ht)).add
      ((silk_speedY.reg (h.ready ht)).smul (RegularOn.const _)))

lemma change_chart {x} (hx : r.deep x) :
    Change t (r.base t) (r.vel t) (r.track Z) x :=
  ⟨(h.regular_base ht).regAt univ_mem, (h.regular_vel ht).regAt univ_mem, h.chartReg ht x,
    (h.deep_near ht hx).mono fun _ hy => h.drives ht hy⟩

end Runs

/-!
## The material tangent

It remains to verify vector transport of the tangent reconstructed
from the encoded variables `tilt`, `offset`. For this:

* The transport defect is horizontal since the horizontal fields close
  under bracket: in particular the angular and leaf fields commute.
* The tilt equation kills one component of the defect.
* The remaining angular component is killed by the angle. Indeed,
  both the encoded angle and its derivative (one) in the tangent
  direction are advected. Thus the defect applied to the angle vanishes,
  and this detects the angular component.

We also match the label-scaled stress formula to the physical force.
-/

namespace Runs
variable {r : StepPath} (h : r.Runs) {t} (ht : t ∈ times)
include h ht
local notation "S" => r.atTime t

/-- Any transport defect is angular. First, angular differentiation
doesn't see the leaf field. -/
lemma angular_leaf (x) :
    dirDerivWithin univ (asymptoticUnitVec 1) (T S) x = 0 := by
  have ha : Axisym (T S) := fun y a => by
    rw [T, leaf, slope, (h.ready ht).frame.axis]; rfl
  rw [dirDerivWithin_univ]; exact ha.dv_angle (h.regular_T ht) x

lemma dirDerivWithin_T (a b x) :
    dirDerivWithin univ (span a b S x) (T S) x = a S x • dirDerivWithin univ (T S x) (T S) x := by
  rw [span, dirDerivWithin_add_dir, dirDerivWithin_smul_dir,
    dirDerivWithin_smul_dir, h.angular_leaf ht, smul_zero, add_zero]

lemma T_dc (x) :
    HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry (r.track T))
      (r.clock • speedX S x • dirDerivWithin univ (T S x) (T S) x) := by
  rw [← h.dirDerivWithin_T ht speedX speedY, ← dirDerivWithin_smul_dir]
  exact HasRegularDerivAlongAt.id.snd.after (T S) ((h.regular_T ht).regAt univ_mem)

variable [FarApart]

lemma tilt_rate (x) :
    r.material t tilt x = r.clock * along tilt azimuth speedX S x := by
  rw [tilt, h.material_var ht, rhs]
  unfold tilt
  rw [add_right_comm, neg_add_cancel, zero_add]

lemma tangent_dc (x) :
    HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry (r.track tangent))
      ((r.clock * along tilt azimuth speedX S x) • T S x +
        tilt S x • r.clock • speedX S x • dirDerivWithin univ (T S x) (T S) x +
        r.material t azimuth x • asymptoticUnitVec 1) := by
  have d := ((h.material_dc ht silk_tilt x).smul (h.T_dc ht x)).add
    ((h.material_dc ht silk_azimuth x).smul_const (asymptoticUnitVec 1))
  rw [h.tilt_rate ht] at d
  exact d

section Vector
variable [NearlyInternal.ColKernelTheory]

lemma tangent_defect (x) :
    ∃ d : 𝓡,
      rate t (r.base t) (r.track tangent) x -
        dirDerivWithin univ (tangent S x) (r.base t) x = d • asymptoticUnitVec 1 := by
  have dt : HasRegularDerivAlongAt x (tangent S x) (T S)
      (tilt S x • dirDerivWithin univ (T S x) (T S) x) :=
    ⟨(h.regular_T ht).regAt univ_mem, h.dirDerivWithin_T ht tilt azimuth x⟩
  have hs := h.ready ht
  have db := ((((silk_speedX.dc_along hs tilt azimuth x).smul dt).add
      ((silk_speedY.dc_along hs tilt azimuth x).smul_const
        (asymptoticUnitVec 1))).const_smul r.clock).eqn
  change dirDerivWithin univ (tangent S x) (r.base t) x = _ at db
  rw [smul_add, smul_add,
    smul_comm (speedX _ _) (tilt _ _), smul_comm r.clock (tilt _ _)] at db
  refine ⟨r.material t azimuth x - r.clock * along tilt azimuth speedY S x, ?_⟩
  rw [rate, (h.tangent_dc ht x).eqn, db, mul_smul, add_sub_add_left_eq_sub,
    sub_smul, mul_smul]

/-- Testing on a material angle kills the angular component too. -/
lemma tangent_moves (x) :
    moves t (r.base t) (r.track tangent) x := by
  obtain ⟨d, hd⟩ := h.tangent_defect ht x
  let A := r.track geoAngle
  let W := r.track tangent
  have e : rate t (r.base t) (fun u y => dirDerivWithin univ (W u y) (A u) y) x = 0 := by
    refine (rate_congr (g := fun _ _ => 1) ?_).trans
      (show dirDerivWithin univ (1, r.base t x) (fun _ => (1 : 𝓡))
        (t, x) = 0 from dirDerivWithin_const ..)
    exact (eventually_mem_set.mpr (arena_near ht x)).mono fun _ hp => angle_tangent (h.ready hp.1) _
  have a : rate t (r.base t) A = fun _ => 0 := funext fun y => (h.angle_dc ht y).eqn
  change rate t (r.base t) W x - dirDerivWithin univ (W t x) (r.base t) x = _ at hd
  rw [rate_dirDerivWithin (f := A) (W := W) ((h.regular_base ht).regAt univ_mem)
    (h.angle_dc ht x).reg (h.tangent_dc ht x).reg,
    a, dirDerivWithin_const, zero_add, hd, dirDerivWithin_smul_dir, smul_eq_mul] at e
  have z := (mul_eq_zero.mp e).resolve_right (side_angle_ne (h.ready ht) x)
  rw [z, zero_smul] at hd
  exact sub_eq_zero.mp hd

end Vector

/-! ### Stress -/

section Active
variable {x} (hx : r.deep x) (ha : pigment .a (r.atTime t) x ≠ 0)
include hx ha

lemma active_dir : Raw.dir ((raw S).W (Z S x)) = strandDir S x := by
  have hx' : 8 < level S x := lt_trans (by norm_num) hx
  rw [read_W (h.ready ht) (h.full ht) hx.clear ha, strandDir, normSq_layer hx']
  rfl

lemma active_dirDerivWithin :
    dirDerivWithin univ ((raw S).W (Z S x)) (fun y => Raw.dir ((raw S).W y)) (Z S x) =
      radian • along tilt azimuth strandDir S x := by
  have hs := h.ready ht
  have hW := read_W hs (h.full ht) hx.clear ha
  have hn := ((silk_pigment .a).germ hs x).diff.continuousAt.eventually_ne ha
  have he : (fun z => Raw.dir ((raw S).W (Z S z))) =ᶠ[𝓝 x] strandDir S :=
    ((h.deep_near ht hx).and hn).mono fun _ hz => h.active_dir ht hz.1 hz.2
  have w : RegularAt (raw S).W (Z S x) :=
    ((tested_raw.slice h ht).regAt univ_mem).snd.fst
  have hr : RegularAt (fun y => Raw.dir ((raw S).W y)) (Z S x) := by
    refine (Raw.reg_dir ?_).comp w
    rw [hW]
    exact norm_pos_iff.mp ((norm_strand hs hx.clear).symm ▸ one_pos)
  have e := ((silk_Z.dc_along hs tilt azimuth x).after _ hr).eqn
  rw [hW, strand, dirDerivWithin_smul_dir, ← e,
    ← (silk_strandDir.dc_along hs tilt azimuth x).eqn,
    dirDerivWithin_univ, dirDerivWithin_univ, he.fderiv_eq]

end Active

lemma stress_eq {x} (hx : r.deep x) :
    stress S x = (r.factor ^ 2 * r.tension) • (raw S).force (Z S x) := by
  rw [stress, Raw.force, eval_a (h.ready ht) hx.clear]
  rcases eq_or_ne (pigment .a S x) 0 with ha | ha
  · simp [ha]
  · rw [h.active_dirDerivWithin ht hx ha, smul_smul, smul_smul]
    rfl

end Runs

/-!
## Physical evolution in a piece

Taking the curl of the kinetic identity gives the vorticity equation
in material coordinates. From this and local pushforward we obtain
the physical equation. We then assemble the pieces of the physical
verification.
-/

omit [Params] [Setup] in
/-- Cartan formula, allowing a constant scaling of both potential
and gauge. -/
lemma vort_curl {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {t x}
    (h : RegularAt (uncurry A) (t, x))
    (c d : 𝓡) {u F : AsymptoticVector3 → AsymptoticVector3} {g} (hg : RegularAt g x)
    (he : ∀ y, u y ⨯₃ (c • ccurl univ (A t) y) + F y =
      c • dirDerivWithin univ 1 (fun s => A s y) t - d • cgrad univ g y) :
    vort t u (fun s y => c • ccurl univ (A s) y) F x := by
  have hr : RegularAt (fun y => dirDerivWithin univ 1 (fun s => A s y) t) x :=
    (h.reg_cds_left [1]).comp ((RegularAt.const t).prod RegularAt.id)
  have time : HasRegularDerivAlongAt t 1 (fun s => ccurl univ (A s) x)
      (ccurl univ (fun y => dirDerivWithin univ 1 (fun s => A s y) t) x) :=
    h.cdat_ccurl 1
  rw [vort, funext he, ((RegularAt.const c).smul hr).ccurl_sub
    ((RegularAt.const d).smul hg.cgrad), ccurl_smul_post, ccurl_smul_post,
    hg.ccurl_cgrad, smul_zero, sub_zero,
    (time.const_smul c).eqn]

section
variable (r : StepPath)

/-- Forcing term, in both frames. -/
def forcing (t : 𝓡) (y : AsymptoticVector3) := (μ * r.tension) • (raw (r.atTime t)).force y
def loading (t : 𝓡) (x : Lab) :=
  (r.factor⁻¹ * r.clock) • ((DZ (r.atTime t) x)ᵀ *ᵥ stress (r.atTime t) x)

def whirl (t : 𝓡) (x : Lab) := r.factor⁻¹ • curl (r.atTime t) x

end

namespace Runs
variable {r : StepPath} (h : r.Runs) {t} (ht : t ∈ times)
include h ht
local notation "S" => r.atTime t

lemma factor_ne : r.factor ≠ 0 := q_ne (h.ready ht)

variable [FarApart]

lemma alphaReg (x) : RegularAt (uncurry (r.track alpha)) (t, x) := by
  apply RegularAt.pi
  intro i; fin_cases i
  · exact silk_mer.tested.localReg h ht x
  · exact silk_ang.tested.localReg h ht x
  · exact RegularAt.const 0

lemma alphaTime (x) :
    dirDerivWithin univ 1 (fun s => alpha (r.atTime s) x) t =
      r.clock • (rhs S).alpha x := by
  have ha : RegularAt (fun s => alpha (r.atTime s) x) t :=
    (h.alphaReg ht x).comp (f := fun s => (s, x)) (RegularAt.id.prod (.const _))
  ext i
  rw [← ha.cdr.dirDerivWithin_apply]
  fin_cases i
  · exact h.time_var ht .mer x
  · exact h.time_var ht .ang x
  · exact (dirDerivWithin_const 0 _).trans (mul_zero r.clock).symm

lemma vort_base [NearlyInternal.ColKernelTheory] (x) :
    vort t (r.base t) r.whirl (r.loading t) x := by
  let hs := h.ready ht
  refine vort_curl (h.alphaReg ht x) _ (r.factor⁻¹ * r.clock)
    ((regular_gauge hs).regAt univ_mem) ?_
  intro y
  change _ = r.factor⁻¹ • dirDerivWithin univ 1 (fun s => alpha (r.atTime s) y) t - _
  rw [h.alphaTime ht, cartan hs, smul_smul, smul_add, smul_add, add_right_comm,
    add_sub_cancel_right, base, map_smul, cross_smul_left, smul_smul]
  rfl

lemma pull_whirl {x} (hx : r.deep x) :
    r.whirl t x = (DZ S x).adjugate *ᵥ (raw S).ω (Z S x) := by
  rw [raw_vort, Matrix.mulVec_smul, pull_Omega (h.ready ht) hx.clear]
  rfl

lemma pull_load {x} (hx : r.deep x) :
    r.loading t x = (DZ S x)ᵀ *ᵥ r.forcing t (Z S x) := by
  have e : (r.factor⁻¹ * r.clock) * (r.factor ^ 2 * r.tension) = μ * r.tension := by
    rw [clock]
    field_simp [h.factor_ne ht]
  rw [loading, h.stress_eq ht hx, forcing, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, e]

variable [NearlyInternal.ColKernelTheory]

lemma at_site {x} (hx : r.deep x) :
    Raw.Local ((play r.i).cmd t) μ r.tension t (r.track raw) (Z S x) := by
  let A := fun u y => pigment .g (r.atTime u) y * radian
  let W := r.track tangent
  have ha : HasRegularDerivAlongAt (t, x) (1, r.base t x) (uncurry A) 0 := by
    exact ((h.pigment_dc ht .g x).mul_const radian).of_eq (zero_mul _)
  have hw : RegularAt (uncurry W) (t, x) := (h.tangent_dc ht x).reg
  refine Raw.Local.push (P := r.track Z) (Z := fun u y => A u y • W u y)
    (m := r.track (pigment .a)) (h.change_chart ht hx) (h.window ht)
    (tested_raw.localReg h ht _) (det_DZ_ne (h.ready ht) hx.clear)
    (h.vort_base ht x) ?_ (h.pigment_rate ht .a x) (ha.reg.smul hw) ?_
    ((h.deep_near ht hx).mono fun _ => h.pull_load ht)
  · rw [moves, rate_smul ha.reg hw, h.tangent_moves ht, dirDerivWithin_smul_dir]
    rw [show rate t (r.base t) A x = 0 from ha.eqn, zero_smul, zero_add]
  · refine (h.patch ht hx).mono ?_
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    refine ⟨h.pull_whirl hu hy, ?_, eval_a (h.ready hu) hy.clear⟩
    change (raw (r.atTime u)).W (Z (r.atTime u) y) =
      DZ (r.atTime u) y *ᵥ (A u y • tangent (r.atTime u) y)
    rw [eval_W (h.ready hu) hy.clear, masked, strand,
      Matrix.mulVec_smul, tangent, DZ_span, smul_smul]

lemma point (y) :
    Raw.Local ((play r.i).cmd t) μ r.tension t (r.track raw) y ∧
    rate t (r.vel t) (r.track tag) y = 0 := by
  rcases far_split (h.ready ht) y with ⟨x, hx, rfl⟩ | hy
  · exact ⟨h.at_site ht hx, h.tag_rate ht hx⟩
  · have e := h.far_zero ht hy
    refine ⟨.off (e.mono fun _ hp => congrArg Prod.fst hp), ?_⟩
    rw [rate_congr (f := r.track tag) (g := fun _ _ => 0) (e.mono fun _ hp => congrArg Prod.snd hp)]
    exact dirDerivWithin_const ..

lemma shader :
    Raw.Shader ((play r.i).cmd t) μ r.tension t (r.track raw) :=
  Raw.shader_of_local (tested_raw.localReg h ht) (fun y => (h.point ht y).1)

omit ht

public lemma good :
    r.piece.Good route (play r.i) r.i μ r.tension where
  picture := ⟨tested_raw.regOn h, fun _ => h.window, fun _ ht => h.shader ht⟩
  confined _ ht := support_raw (h.ready ht)
  jet ht := (tested_raw.mono rough_le_coarse).jet h ht
  tag_support ht := support_tag (h.ready ht)
  tag_reg := tested_tag.regOn h
  tag_jet ht := tested_tag.jet h ht
  advects ht y := (h.point ht y).2
  calm ht := calm_b (h.ready ht)
  calm_deriv ht := calm_jac (h.ready ht)
  vacuum ht _ hx :=
    congrArg Prod.fst (far_vacuum (h.ready ht) (far_weaken
      (far_pose (h.ready ht) (r.far hx)) (by norm_num)))
  far ht _ hx := h.far_jet ht (far_pose (h.ready ht) (r.far hx))

end Runs
end HarmonicTransfer.FoldingLayer.Dyn.Current.StepPath

end

end OAI.MathematicalPhysics.NavierStokes
