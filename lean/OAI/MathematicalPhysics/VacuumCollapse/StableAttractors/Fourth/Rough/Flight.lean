module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Calm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysActionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.BridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Pointwise ray identities in a corridor

We use phase points in the covering spacetime of the tile setup.
On the sky region relevant to ray pricing, we also map them to
regular coordinates of the corridor.

Here we calculate two sorts of ray costs:

* A frequency, formed using a slightly tilted generator. The
  derivative identity uses the null frame bracket coefficients.
* The action block forms from the regular chart. Pullback gives
  the action estimate up to an endpoint scalar factor.

The frame parameter used throughout has base velocity `flux`,
the metric dual of the ray covector. This is for representative `g`
in tiles (box metric); `θ` is the rate of tile time per frame
parameter. When computing rates, `Tiles.along` is per tile time.

The working region is the `Sky`; we compute here and take care
to match the tiles quantities (defined using extended coefficients).
See `speed`, `bmat_meta`.

Our certificate sufficient for pricing is `Ticket`:
see `ticket_rays`. Here we prepare conditions for
this; getting the ticket is the business of Airfare.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Price

open scoped Accelerate Matrix Matrix.Norms.Elementwise
open Filter Topology
open Patch Wave Scan

/-- A point in the region of phase space needed for pricing. -/
structure Sky (p : Patch) (x : Node) : Prop extends p.Ok where
  freq : x.ok
  field : x.pt ∈ p.field

namespace Patch
variable (p : Patch)

abbrev princ (y) := wpOf (p.g y)
def ω (x : Node) := Wave.cov (p.princ x.pt) true x.p

/-- Ray covector including time frequency, in tile coordinates. -/
def full (x : Node) : Ray.Phase 4 := (x.pt, p.ω x)

/-- Pass to regular coordinates. -/
def chart := Ray.lift p.φ ∘ p.full
abbrev ζ (x : Node) := (p.chart x).2

/-- Rate of regular time per tile time. -/
def clock (x : Node) := Wave.rayClock p.princ p.φ (p.full x)

/-- Endpoint log density price incurred by the coordinate change. -/
def seam (x : Node) := Real.log ((jac p.φ x.pt).det / p.clock x)

/-- Covector in null frame. -/
def comp (x : Node) := (p.frame x.pt).tp.mv (p.ω x)

/-- Corresponding null direction in that frame. -/
def dir (x : Node) := Box.η.mv (p.comp x)

/-- Position velocity per frame parameter. -/
def flux (x : Node) := (p.g x.pt).inv.mv (p.ω x)
def θ (x : Node) := p.flux x 0

/-- Phase velocity per time. -/
def speed (x : Node) : Node :=
  (1, Ray.hamil (Wave.ham p.princ true x.t) x.z)

/-- Phase velocity per frame parameter. -/
def step (x : Node) : Node := p.θ x • p.speed x

/-- Rate per frame parameter of a node observable. -/
abbrev Rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Node) (f : Node → E) (r : E) : Prop :=
  Moves f x (p.step x) (f x) r

end Patch

namespace Sky
variable {p : Patch} {x : Node} (h : Sky p x)
include h

lemma mem : x.pt ∈ p.land := h.toOk.field_sub h.field

lemma near : ∀ᶠ y in 𝓝 x.pt, y ∈ p.land :=
  h.toOk.field_open h.field

lemma φ_cat : CAt ⊤ p.φ x.pt := (h.toOk.φ_cat h.mem)

lemma φ_det : (jac p.φ x.pt).det ≠ 0 := by
  exact h.toOk.φ_det h.mem

lemma temp : Temporal (p.g x.pt) := h.toOk.temp h.mem

lemma G_cat : CAt ⊤ p.g x.pt := (h.toOk.g_cat h.mem)

lemma good : (p.princ x.pt).Good := h.temp.wpOf_good

lemma princ_cat : CAt ⊤ p.princ x.pt := h.temp.cAt_wpOf.chain h.G_cat

lemma wave_map (s) :
    WaveMapAt (p.coeff s) (p.c.B.wave s) p.φ (p.factor) x.pt where
  dg := h.princ_cat.diff le_top
  dh := (h.toOk.regular_cat h.mem s).diff le_top |>.fst
  good := h.good
  good' := by
    rw [LinearEq.prin, p.regular_p]
    exact (h.toOk.temp_reg h.mem).wpOf_good
  c2 := h.φ_cat.lower le_top
  det := h.φ_det
  diff := (h.toOk.factor_cat h.mem).diff le_top
  ne := (h.toOk.factor_pos h.mem).ne'
  principal := by
    exact h.near.mono fun _ m => h.toOk.lift_principal m s
  first i := by
    apply eq_sub_of_add_eq
    exact (h.toOk.lift_first h.mem s i).symm

/-! ## Basepoint velocity -/

lemma p_ne : x.p ≠ 0 := Ray.freq_pos.mp h.freq

omit h in
lemma ω_eq_of (t : Temporal (p.g x.pt)) : p.ω x = Ray.cov (p.g x.pt) 0 x.p := by
  rw [Patch.ω, Wave.cov, princ, t.root_wpOf]; rfl

lemma ω_eq : p.ω x = Ray.cov (p.g x.pt) 0 x.p := ω_eq_of h.temp

lemma flux_eq : p.flux x = Ray.vel (p.g x.pt) 0 x.p := by rw [flux, h.ω_eq]; rfl

lemma flux_future : Future (p.g x.pt) dtCov (p.flux x) := by
  rw [h.flux_eq]; exact Ray.future_vel h.temp le_rfl _

lemma θ_pos : 0 < p.θ x := by
  rw [θ, h.flux_eq]; exact Ray.vel_pos h.temp ((Ray.radicand_zero_pos h.temp).mpr h.p_ne)

lemma flux_frame : p.flux x = (p.frame x.pt).mv (p.dir x) := by
  rw [flux, h.toOk.g_inv h.mem, Mat.pull]
  simp only [Mat.mm_mv, Mat.tp_tp]
  rfl

lemma θ_dir : p.θ x = p.dir x 0 + p.lt x.pt * p.dir x 1 := by
  rw [θ, h.flux_frame]; exact h.toOk.time_mv h.mem _

lemma cone_dir : 0 ≤ p.dir x 0 ∧ 0 ≤ p.dir x 1 ∧
    p.dir x 2 ^ 2 + p.dir x 3 ^ 2 ≤ 2 * p.dir x 0 * p.dir x 1 :=
  h.toOk.future_frame h.mem (h.flux_frame ▸ h.flux_future)

omit h in
lemma ell_mv (t : Temporal (p.g x.pt)) :
    (p.princ x.pt).ell.mv (p.ω x) = ((p.g x.pt).inv 0 0)⁻¹ • p.flux x := by
  rw [princ, t.ell_wpOf, Mat.smul_mv]; rfl

omit h in
lemma clock_eq_of (t : Temporal (p.g x.pt)) :
    p.clock x = (jac p.φ x.pt).mv (p.flux x) 0 / p.θ x := by
  simp only [clock, full, rayClock, ell_mv t, Mat.mv_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero t.inv_zero_neg.ne)

lemma clock_eq : p.clock x = (jac p.φ x.pt).mv (p.flux x) 0 / p.θ x :=
  clock_eq_of h.temp

lemma regular_future :
    Future (ER.tensor p.c.B.g (p.φ x.pt)) dtCov ((jac p.φ x.pt).mv (p.flux x)) := by
  exact (h.toOk.φ_future h.mem _).mpr h.flux_future

lemma light : (p.g x.pt).inv.bil (p.ω x) (p.ω x) = 0 := by
  rw [h.ω_eq, Ray.inv_bil_cov h.temp (Ray.radicand_nonneg h.temp le_rfl _), neg_zero]

lemma null : (p.princ x.pt).ell.bil (p.ω x) (p.ω x) = 0 :=
  h.good.null _ _

lemma ω_ne : p.ω x ≠ 0 := by
  intro e; apply h.p_ne
  simpa [Patch.ω, cov] using congrArg X.tail e

lemma regular_temp : Temporal (ER.tensor p.c.B.g (p.φ x.pt)) := h.toOk.temp_reg h.mem

lemma regular_cone : Action.Cone (p.c.B.g (p.φ x.pt)) (p.ζ x) := by
  obtain ⟨a, b⟩ := WaveMapAt.null_map (p := p.full x) (h.wave_map .red) h.null h.ω_ne
  refine Action.cone_iff.mpr ⟨h.regular_temp, ?_, b⟩
  change ((p.c.B.wave _ (p.φ x.pt)).p.ell.bil _ _) = 0 at a
  rw [p.regular_p, h.regular_temp.ell_wpOf, Mat.smul_bil] at a
  exact (mul_eq_zero.mp a).resolve_left (inv_ne_zero h.regular_temp.inv_zero_neg.ne)

omit h in
lemma princ_eq (p : Patch) (s) : LinearEq.prin (p.coeff s) = p.princ := rfl

lemma clock_pos : 0 < p.clock x := by
  refine lt_of_le_of_ne ?_ (Ne.symm ?_)
  · rw [h.clock_eq]
    exact div_nonneg (by simpa using h.regular_future.2) h.θ_pos.le
  have w := WaveMapAt.rayClock_ne (p := p.full x) (h.wave_map .red) h.null h.ω_ne
  rw [princ_eq] at w
  exact w

/-! ## Differential identities in node variables -/

lemma full_cat : CAt ⊤ p.full x :=
  cAt_liftCov (t := x.t) (z := x.z) h.princ_cat (h.good.2 _ h.p_ne) _

lemma tile_germ (s) : Tiles.eqn (p.setup s) =ᶠ[𝓝 x.pt] p.coeff s := h.toOk.base_eq s h.field

lemma speed (s) : Tiles.speed (p.setup s) x = p.speed x := by
  have c : ContinuousAt (Ray.event x.t) x.z :=
    X.continuous_cons.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_fst)
  have e : ham (Tiles.eqn (p.setup s)).prin true x.t =ᶠ[𝓝 x.z] ham p.princ true x.t := by
    filter_upwards [c.eventually (h.tile_germ s)] with z g
    rw [ham, LinearEq.prin, g]
    rfl
  simp only [Patch.speed, Tiles.speed, Ray.hamil, pd_congr _ e]

lemma bmat (s) :
    Wave.bmat (Tiles.eqn (p.setup s)) true x.t x.z =
      gen (p.coeff s) x.pt (p.ω x) := by
  have d (i) : ellDer (Tiles.eqn (p.setup s)).prin i x.pt =
      ellDer (LinearEq.prin (p.coeff s)) i x.pt :=
    pd_congr i ((h.tile_germ s).fun_comp fun q => q.p.ell)
  change gen _ x.pt (cov ((Tiles.eqn _ x.pt).p) _ _) = _
  simp only [gen, speedDer, d]
  simp only [LinearEq.prin, (h.tile_germ s).self_of_nhds]
  rfl

lemma full_moves : Moves p.full x (p.speed x) (p.full x) (hamVec p.princ x.pt (p.ω x)) :=
  ⟨h.full_cat.diff le_top, rfl,
    fderiv_liftCov (t := x.t) (z := x.z) (h.princ_cat.diff le_top) h.good h.p_ne true⟩

omit h in
lemma step_moves {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f} {r : E}
    (m : Moves f x (p.speed x) (f x) r) : p.Rate x f (p.θ x • r) :=
  ⟨m.diff, rfl, by rw [step, map_smul, m.velocity]⟩

lemma rate_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f} {r : E}
    (m : p.Rate x f r) (s) : p.θ x • Tiles.along (p.setup s) x f = r := by
  rw [Tiles.along, h.speed, ← map_smul]
  exact m.velocity

lemma velocity_base : p.Rate x (fun y => (p.full y).1) (p.flux x) := by
  refine (step_moves h.full_moves.fst).change rfl ?_
  rw [hamVec, ell_mv h.temp, Prod.smul_fst]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  convert one_smul ℝ (p.flux x) using 2
  have t : p.flux x 0 ≠ 0 := h.θ_pos.ne'
  have n := h.temp.inv_zero_neg.ne
  unfold θ
  field_simp

lemma jac_cat : CAt ⊤ (jac p.φ) x.pt :=
  jac_reg (h.φ_cat.lower le_top)

lemma lift_moves (s) :
    Moves p.chart x (p.speed x) (p.chart x)
      (p.clock x • hamVec (p.c.B.wave s).prin (p.φ x.pt) (p.ζ x)) := by
  have d : CAt ⊤ (Ray.lift p.φ) (p.full x) :=
    Ray.lift_reg (h.φ_cat.lower le_top) h.φ_det
  have v := WaveMapAt.ham_map (p := p.full x) (h.wave_map s) h.null h.ω_ne
  rw [princ_eq] at v
  exact h.full_moves.trans ⟨d.diff le_top, rfl, v⟩

def seamFn (p : Patch) (z : Ray.Phase 4) :=
  Real.log ((jac p.φ z.1).det / rayClock p.princ p.φ z)

def seamRate (p : Patch) (x : Node) :=
  fderiv ℝ (seamFn p) (p.full x) (hamVec p.princ x.pt (p.ω x))

lemma seam_moves : p.Rate x p.seam (p.θ x * seamRate p x) := by
  refine step_moves (h.full_moves.comp (g := seamFn p) (.of_diff ?_))
  have n : rayClock p.princ p.φ (p.full x) ≠ 0 := h.clock_pos.ne'
  have v := WaveMapAt.rayClock_diff (p := p.full x) (h.wave_map .red) h.null h.ω_ne
  rw [princ_eq] at v
  have d : DifferentiableAt ℝ (fun z : Ray.Phase 4 => (jac p.φ z.1).det) (p.full x) :=
    DifferentiableAt.comp (g := fun y => (jac p.φ y).det) (f := Prod.fst) _
      (h.jac_cat.det.diff le_top) differentiableAt_fst
  unfold seamFn; simp only [div_eq_mul_inv]
  exact (d.mul (v.inv n)).log (mul_ne_zero h.φ_det (inv_ne_zero n))

/-- Tile transport generator, by coordinate change. The last term is a derivative;
as such, we can pay it purely as an endpoint cost. -/
lemma bmat_meta (s : Shape) :
    Wave.bmat (Tiles.eqn (p.setup s)) true x.t x.z =
      p.clock x • gen (p.c.B.wave s) (p.φ x.pt) (p.ζ x) -
      (seamRate p x / 2) • (1 : Matrix s.Idx s.Idx ℝ) := by
  rw [h.bmat]
  have m := WaveMapAt.gen_map (p := p.full x) (h.wave_map s) h.null h.ω_ne
  rw [princ_eq] at m
  exact m

end Sky

/-! ## Change of conformal representative for the velocity -/
namespace Kinetic
open Mat Ray

/-- The quadratic form of a temporal metric. -/
def quad (g : X 4 → Mat 4) (z : Phase 4) := (g z.1).inv.bil z.2 z.2

structure Matches (q : X 4 → WP) (g : X 4 → Mat 4) (z : Phase 4) : Prop where
  cat : CAt ⊤ g z.1
  germ : ∀ᶠ y in 𝓝 z.1, Temporal (g y) ∧ q y = wpOf (g y)
  null : quad g z = 0
  ne : (g z.1).inv.mv z.2 0 ≠ 0

namespace Matches
variable {q : X 4 → WP} {g : X 4 → Mat 4} {z} (h : Matches q g z)
include h

lemma temp : Temporal (g z.1) := h.germ.self_of_nhds.1

lemma inv_cat : CAt ⊤ (fun w : Phase 4 => (g w.1).inv) z :=
  (h.cat.matInv h.temp.lorentz.det).chain contDiffAt_fst

lemma quad_cat : CAt ⊤ (quad g) z := h.inv_cat.bil contDiffAt_snd contDiffAt_snd

lemma speed_eq :
    (q z.1).ell.mv z.2 0 = ((g z.1).inv 0 0)⁻¹ * (g z.1).inv.mv z.2 0 := by
  rw [h.germ.self_of_nhds.2, h.temp.ell_wpOf, smul_mv]; rfl

lemma speed_ne : (q z.1).ell.mv z.2 0 ≠ 0 := by
  rw [h.speed_eq]; exact mul_ne_zero (inv_ne_zero h.temp.inv_zero_neg.ne) h.ne

lemma scalar_cat :
    CAt ⊤ (fun w => ((g w.1).inv 0 0)⁻¹) z :=
  (CAt.pi_iff.mp (CAt.pi_iff.mp h.inv_cat 0) 0).inv h.temp.inv_zero_neg.ne

lemma conform (u) :
    fderiv ℝ (fun w : Phase 4 => (q w.1).ell.bil w.2 w.2) z u =
      ((g z.1).inv 0 0)⁻¹ * fderiv ℝ (quad g) z u := by
  have a := (Moves.of_diff (v := u) (h.scalar_cat.diff le_top)).mul
    (Moves.of_diff (h.quad_cat.diff le_top))
  simp only [h.null, mul_zero, add_zero] at a
  refine (a.congr ?_).velocity
  filter_upwards [continuousAt_fst.eventually h.germ] with w m
  rw [m.2, m.1.ell_wpOf, smul_bil]
  rfl

lemma fderiv_quad (u) :
    fderiv ℝ (quad g) z u = 2 * (g z.1).inv.mv z.2 0 * Ray.omega u (hamVec q z.1 z.2) := by
  have d := ((h.temp.cAt_wpOf.chain h.cat).congr (h.germ.mono fun _ a => a.2)).diff le_top
  have a := fderiv_fullQuadratic d
    (by rw [h.germ.self_of_nhds.2]; exact h.temp.wpOf_good) h.speed_ne u
  unfold Wave.fullQuadratic at a
  rw [show (z.1, z.2) = z from rfl, h.conform, h.speed_eq] at a
  apply mul_left_cancel₀ (inv_ne_zero h.temp.inv_zero_neg.ne)
  refine a.trans ?_
  rw [mul_left_comm 2, mul_assoc]

lemma normalized :
    ((hamil (quad g) z).1 0)⁻¹ • (hamil (quad g) z) = hamVec q z.1 z.2 := by
  have e : hamil (quad g) z = (2 * (g z.1).inv.mv z.2 0) • hamVec q z.1 z.2 := by
    refine omega_ext fun u => ?_
    rw [omega_hamil, h.fderiv_quad]
    simp [omega, taut, mul_sub]
  have t : (hamVec q z.1 z.2).1 0 = 1 := inv_mul_cancel₀ h.speed_ne
  rw [e, Prod.smul_fst, Pi.smul_apply, t, smul_eq_mul, mul_one]
  exact inv_smul_smul₀ (mul_ne_zero (by norm_num) h.ne) _

end Matches
end Kinetic

open ER Kinetic

lemma cone_ne {g : Ten ℝ} {ξ} (h : Action.Cone g ξ) :
    (Mat.inv (unpack g)).mv ξ 0 ≠ 0 := by
  rw [←invTen_unpack]; exact h.time_ne

lemma freq_pos {g : Ten ℝ} {ξ} (h : Action.Cone g ξ) : 0 < Action.freq ξ := by
  obtain ⟨t, n, _⟩ := Action.cone_iff.mp h
  exact len_pos.mpr ((Ray.radicand_zero_pos t).mp (Ray.radicand_tail_pos t (by simpa) (cone_ne h)))

namespace Sky
variable {p : Patch} {x : Node} (h : Sky p x)
include h

lemma regular_cat : CAt ⊤ p.c.B.g (p.chart x).1 := h.box.smooth_g _ (h.toOk.at_patch h.mem)

lemma regular_matches (s) :
    Matches (p.c.B.wave s).prin (tensor p.c.B.g) (p.chart x) where
  cat := CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ => CAt.pi_iff.mp h.regular_cat _
  germ := (h.box.open_patch.eventually_mem (show (p.chart x).1 ∈ _ from h.toOk.at_patch h.mem)).mono
    fun _ m => ⟨box_temporal h.box m, p.regular_p _ _⟩
  null := (Action.cone_iff.mp h.regular_cone).2.1
  ne := cone_ne h.regular_cone

/-- Velocity in the form needed to pull back the regular action estimate. -/
lemma chart_moves :
    Moves p.chart x (p.speed x) (p.chart x)
      (p.clock x • Action.v p.c.B.g (p.chart x).1 (p.chart x).2) := by
  rw [Action.v_eq_hamil (h.regular_cat.lower le_top) h.regular_temp]
  have e := (h.regular_matches .red).normalized
  exact (h.lift_moves .red).change rfl (congrArg (p.clock x • ·) e.symm)

lemma air_matches : Matches p.princ p.g (p.full x) where
  cat := h.G_cat
  germ := h.near.mono fun _ m => ⟨h.toOk.temp m, rfl⟩
  null := h.light
  ne := h.θ_pos.ne'

end Sky

/-! ## Frame momentum transport -/

namespace Patch

variable (p : Patch)
def br (x : Node) (i j : Fin 4) : X 4 :=
  fun k => Axial.CF.br i j k p.c.B (p.lift x.pt)

lemma dir_eta (x : Node) : p.dir x = ![-p.comp x 1, -p.comp x 0, p.comp x 2, p.comp x 3] :=
  Box.eta_mv _

end Patch

namespace Sky
variable {p : Patch} {x : Node} (h : Sky p x)
include h

lemma sky_eye : p.lift x.pt ∈ p.c.B.dom := h.sub h.mem

lemma vec_cat (i) : CAt ⊤ (p.vec i) x.pt :=
  (((h.box.smooth_fr i _ h.sky_eye).chain (p.lift_cat _)).clm p.R.clm)

lemma vec_fderiv (i j) : fderiv ℝ (p.vec j) x.pt (p.vec i x.pt) =
    let z := p.lift x.pt
    p.R.mv (fderiv ℝ (p.c.B.fr j) z (p.c.B.fr i z)) := by
  have d := (h.box.smooth_fr j _ h.sky_eye).diff le_top
  have m := Moves.of_diff (v := p.vec i x.pt) ((p.lift_cat x.pt).diff le_top)
  rw [←jac_mv, p.lift_jac] at m
  simp only [vec, h.toOk.AR] at m
  exact ((m.trans (.of_diff d)).map p.R.clm).velocity

open Mat

omit h in
lemma fr_br {B : Box} (g : B.Valid) {z} (m : z ∈ B.dom) (i j) :
    (B.frame z).tp.mv (fun k => Axial.CF.br i j k B z) =
      fderiv ℝ (B.fr j) z (B.fr i z) - fderiv ℝ (B.fr i) z (B.fr j z) := by
  have d (a b k) : B.der a (fun y => B.fr b y k) z = fderiv ℝ (B.fr b) z (B.fr a z) k := by
    rw [Box.der, ←jac_mv]
    simp only [mv_apply, jac_apply, pd_apply _ ((g.smooth_fr b _ m).diff le_top),
      smul_eq_mul, mul_comm]
  simp only [Axial.CF.br, d]
  change (B.frame z).tp.mv ((B.frame z).inv.tp.mv
    (fderiv ℝ (B.fr j) z (B.fr i z) - fderiv ℝ (B.fr i) z (B.fr j z))) = _
  rw [tp_inv, mv_inv_mv]
  rw [det_tp]; exact g.det_fr _ m

lemma vec_br (i j) : (p.frame x.pt).mv (p.br x i j) =
    fderiv ℝ (p.vec j) x.pt (p.vec i x.pt) - fderiv ℝ (p.vec i) x.pt (p.vec j x.pt) := by
  rw [h.vec_fderiv, h.vec_fderiv, frame, mm_mv]
  unfold br
  rw [fr_br h.box h.sky_eye, mv_sub]

omit h in
lemma br_swap (p : Patch) (x : Node) (i j k) :
    p.br x i j k = -p.br x j i k := by
  rw [br, br, Axial.CF.br, Axial.CF.br, ←Finset.sum_neg_distrib]
  simp only [←mul_neg, neg_sub]

lemma br_soft (j : Fin 2) :
    p.br x 0 (screen j) 0 = 0 ∧ p.br x 0 (screen j) 1 = 0 :=
  Axial.bracket_screen h.box h.sky_eye (by decide) (screen.ne_one j)

open Ray

def mark (p : Patch) (z : Phase 4) := (p.frame z.1).tp.mv z.2

/-- Negative cotangent lift of the i-th frame vector. -/
def test (p : Patch) (x : Node) (i : Fin 4) : Phase 4 :=
  (-(p.vec i x.pt), (jac (p.vec i) x.pt).tp.mv (p.ω x))

lemma mark_moves (i v) :
    Moves (fun z => mark p z i) (p.full x) v (p.comp x i) (omega (test p x i) v) := by
  have m := Moves.id (p.full x) v
  have a := m.fst.trans (.of_diff ((h.vec_cat i).diff le_top))
  refine (a.dot m.snd).change rfl ?_
  simp only [test, omega, taut, dotProduct_neg, sub_neg_eq_add]
  rw [add_comm, dotProduct_comm v.2, dotProduct_comm _ v.1, dot_tp_mv, jac_mv,
    dotProduct_comm (p.ω x)]
  rfl

lemma mark_test (i) :
    Moves (mark p) (p.full x) (test p x i) (p.comp x) (fun j => p.br x j i ⬝ᵥ p.comp x) := by
  refine .pi fun j => (h.mark_moves j _).change rfl ?_
  rw [Patch.comp, dot_tp_mv, h.vec_br]
  simp only [omega, taut, test, dotProduct_neg, dotProduct_sub]
  rw [dotProduct_comm _ (p.vec i x.pt), dotProduct_comm _ (p.vec j x.pt),
    dot_tp_mv, dot_tp_mv, jac_mv, jac_mv]
  abel

/-- Covector transport in frame components, in terms of the brackets. -/
lemma component_rate (i) : p.Rate x (fun y => p.comp y i)
    (∑ j, p.dir x j * (p.br x j i ⬝ᵥ p.comp x)) := by
  -- Hamiltonian duality: transport of component i can be
  -- computed by testing the metric quadratic against its lift.
  refine (step_moves (h.full_moves.trans (h.mark_moves i _))).change rfl ?_
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [smul_eq_mul, ← mul_assoc]
  refine (h.air_matches.fderiv_quad (test p x i)).symm.trans ?_
  have e : Kinetic.quad p.g =ᶠ[𝓝 (p.full x)]
      fun z => mark p z ⬝ᵥ (Box.η.clm ∘ mark p) z := by
    filter_upwards [continuousAt_fst.eventually (show ∀ᶠ y in 𝓝 (p.full x).1, _ from h.near)]
      with z m
    rw [Kinetic.quad, h.toOk.g_inv m, pull_bil, bil_eq_dot]
    rfl
  have m := h.mark_test i
  rw [((m.dot (m.map Box.η.clm)).congr e).velocity, two_mul]
  have b := eta_lorentz.symm.bil (p.comp x) (fun j => p.br x j i ⬝ᵥ p.comp x)
  rw [bil_eq_dot, bil_eq_dot] at b
  have a := b.trans (dotProduct_comm _ (p.dir x))
  exact congrArg₂ (· + ·) a (dotProduct_comm _ (p.dir x))

end Sky

/-! ## A tilted frequency and the staircase -/

namespace Patch
variable (p : Patch)

lemma scaleMoves {x : Node} {f} {r : ℝ} (m : p.Rate x f r) (a : ℝ) :
    p.Rate x (fun y => a * f y) (a*r) :=
  ((Moves.const _ _ a).mul m).change rfl (by rw [zero_mul, add_zero])

def tilt := p.k⁻¹ ^ 8

/-- Staircase time (t + U up to additive constant). -/
def stair (x : Node) := x.pt 0 + p.period * x.pt 1

/-- Slightly tilt the generator toward the other null vector to
retain positive frequency all the way to parallel rays. -/
def cash (x : Node) := -(p.comp x 0 + p.tilt * p.comp x 1)

def cashRate (x : Node) :=
  -∑ j, p.dir x j * (p.br x j 0 ⬝ᵥ p.comp x + p.tilt * (p.br x j 1 ⬝ᵥ p.comp x))

/-- Rate of `stair`. -/
def rise (x : Node) := p.θ x +
  p.c.B.L (p.lift x.pt) 0 * p.dir x 1

lemma cash_eq (x) : p.cash x = p.dir x 1 + p.tilt * p.dir x 0 := by
  rw [cash, p.dir_eta]
  change -(p.comp x 0 + _) = -p.comp x 0 + p.tilt * -p.comp x 1
  rw [neg_add, mul_neg]

end Patch

namespace Sky
variable {p : Patch} {x : Node} (h : Sky p x)
include h

lemma rise_pos : 0 < p.rise x := by
  exact add_pos_of_pos_of_nonneg h.θ_pos (mul_nonneg (h.box.L_U _ h.sky_eye).le h.cone_dir.2.1)

lemma tilt_pos : 0 < p.tilt := pow_pos (inv_pos.mpr h.toOk.pos) _

lemma cash_pos : 0 < p.cash x := by
  rw [p.cash_eq]
  price only [h.tilt_pos, h.θ_pos, h.θ_dir, h.cone_dir.1, h.cone_dir.2.1]

lemma cash_rate : p.Rate x p.cash (p.cashRate x) := by
  refine ((h.component_rate 0).add (p.scaleMoves (h.component_rate 1) p.tilt)).neg.change rfl ?_
  rw [Finset.mul_sum, ←Finset.sum_add_distrib, cashRate]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm p.tilt, mul_add]

lemma stair_rate : p.Rate x p.stair (p.rise x) := by
  have r := h.velocity_base
  refine ((r.apply 0).add (p.scaleMoves (r.apply 1) _)).change rfl ?_
  refine congrArg (p.flux x 0 + ·) ?_
  rw [h.flux_frame, h.toOk.U_mv h.mem, mul_inv_cancel_left₀ h.toOk.period_pos.ne']

lemma freq_rate : p.Rate x (fun y => Real.log (Action.freq (p.ζ y)))
    (p.θ x * (p.clock x * Action.logRate p.c.B.g (p.chart x).1 (p.chart x).2)) := by
  have f := freq_pos h.regular_cone
  have d : CAt ⊤ Action.freq (p.ζ x) :=
    (contDiffAt_len (len_pos.mp f)).comp _ (X.tailL 3).contDiff.contDiffAt
  have a := (d.diff le_top).log f.ne'
  refine (step_moves (h.chart_moves.snd.trans (.of_diff a))).change rfl ?_
  rw [Prod.smul_snd, map_smul]; rfl

end Sky

/-! ## Action potential -/

def oneTen : Ten ℝ := pack (Mat.one 4)

/-- Use the identity for both auxiliary forms. -/
def unitNorm : Norms := (oneTen, oneTen)
abbrev flatNorm (_ : X 4) := unitNorm

lemma unpack_one : unpack oneTen = Mat.one 4 := unpack_pack_eq Mat.Symm.one

lemma unit_pos : Action.Positive unitNorm := by
  simp only [Action.Positive, unitNorm, unpack_one]; exact ⟨.one, .one⟩

open Action (Block)

lemma power_le (s b) : |Action.power s b| ≤ 2 := by
  unfold Action.power; split <;> norm_num

lemma damp_le (s b) {σ} (h : 0 ≤ σ) : |Action.damp s b σ| ≤ σ := by
  unfold Action.damp; split <;> simp [h, abs_of_nonneg h]

/-- The block form, as a function for the symbol calculus. -/
def ink (s : Shape) (b : Block) (z : Ten ℝ × Norms × X 4) : s.Idx → s.Idx → ℝ :=
  Action.form s b z.1 z.2.1 z.2.2

lemma ink_cat {g : Ten ℝ} {ξ} (h : Action.Cone g ξ) (s) (b) :
    CAt ⊤ (ink s b) (g, unitNorm, ξ) := Action.form_smooth s b h unitNorm

namespace Patch
variable (p : Patch)

/-- To control frequencies, make this nonincreasing. -/
def ticker (ρ : ℝ) (x : Node) := Real.log (p.cash x) - ρ * p.stair x

def panel (s : Shape) (b : Block) (z : Ray.Phase 4) : Matrix s.Idx s.Idx ℝ :=
  ink s b (p.c.B.g z.1, unitNorm, z.2)

/-- To control amplitudes, measure with the indicated forms and
use these block potentials to budget growth. The power of frequency appearing
in the action estimate is paired with the same power of the much calmer tilted
frequency; their pointwise ratio is a mere endpoint cost. -/
def heart (s : Shape) (ρ : ℝ) : Tiles.Heart s.Idx where
  form b := p.panel s b ∘ p.chart
  pot b x := Action.power s b * (Real.log (Action.freq (p.ζ x)) - Real.log (p.cash x)) -
    2⁻¹ * p.seam x + ρ * p.stair x

/-- Coupling factor of the off-diagonal blocks at a regular phase point. -/
def feed (z : Ray.Phase 4) (σ : ℝ) (C : ℝ) :=
  C * Action.cost p.c.B.frozen p.c.B.g flatNorm z.1 σ

def diag (s : Shape) (b : Block) (z : Ray.Phase 4) (σ : ℝ) :=
  Action.rate s b p.c.B.frozen p.c.B.g z.1 z.2 σ + 1

def Q (s : Shape) (b : Block) (z : Ray.Phase 4) (u : s.Idx → ℝ) :=
  u ⬝ᵥ (p.panel s b z *ᵥ u)

/-- Action drift inequality at a regular phase point. -/
def Trend (s : Shape) (z : Ray.Phase 4) (σ C : ℝ) :=
  ∀ (b) (u : s.Idx → ℝ),
    u ⬝ᵥ (fderiv ℝ (p.panel s b) z (Action.v p.c.B.g z.1 z.2) *ᵥ u) +
      2 * (u ⬝ᵥ (p.panel s b z *ᵥ (gen (p.c.B.wave s) z.1 z.2 *ᵥ u))) ≤
      2 * p.diag s b z σ * p.Q s b z u +
        p.feed z σ C * (∑ j, if b < j then p.Q s j z u else 0)

/-- Log rate of tilted frequency. -/
def cashLog (x) := (p.cash x)⁻¹ * p.cashRate x

/-- Part of the action rate not priced as endpoint cost. -/
def tax (s : Shape) (b : Block) (x : Node) (σ : ℝ) :=
  Action.scaleRate p.c.B.frozen p.c.B.g (p.chart x).1 (p.chart x).2 + Action.damp s b σ + 1

/-- Enough room in the staircase price for this block. -/
def Room (s : Shape) (b : Block) (x : Node) (σ ρ : ℝ) :=
  (p.θ x * p.clock x) * p.tax s b x σ + Action.power s b * p.cashLog x ≤ ρ * p.rise x

end Patch

namespace Sky
variable {p : Patch} {x : Node} (h : Sky p x)
  {s : Shape} {b : Block} {σ ρ : ℝ}
include h

lemma Q_nonneg (s b u) : 0 ≤ p.Q s b (p.chart x) u :=
  Action.q_nonneg s b h.regular_cone unit_pos u

lemma panel_cat (s b) : CAt ⊤ (p.panel s b) (p.chart x) :=
  (ink_cat h.regular_cone s b).comp (p.chart x) (f := fun z => (p.c.B.g z.1, unitNorm, z.2))
    ((h.regular_cat.chain contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma form_along (s ρ b) :
    Tiles.along (p.setup s) x ((p.heart s ρ).form b) =
      p.clock x • fderiv ℝ (p.panel s b) (p.chart x)
        (Action.v p.c.B.g (p.chart x).1 (p.chart x).2) := by
  rw [Tiles.along, h.speed]
  exact (h.chart_moves.comp (.of_diff ((h.panel_cat s b).diff le_top))).velocity.trans (map_smul ..)

lemma cashLog_rate : p.Rate x (fun y => Real.log (p.cash y)) (p.cashLog x) :=
  (h.cash_rate.deriv (Real.hasDerivAt_log h.cash_pos.ne')).change rfl (mul_comm _ _)

lemma ticker_drop (s) (r : p.cashLog x ≤ ρ * p.rise x) :
    Tiles.along (p.setup s) x (p.ticker ρ) ≤ 0 := by
  have d : p.Rate x (p.ticker ρ) _ := h.cashLog_rate.sub (p.scaleMoves h.stair_rate ρ)
  exact nonpos_of_mul_nonpos_right ((h.rate_along d s).trans_le (sub_nonpos.mpr r)) h.θ_pos

lemma pot_rate : p.Rate x ((p.heart s ρ).pot b)
    (Action.power s b *
      (p.θ x * (p.clock x * Action.logRate p.c.B.g (p.chart x).1 (p.chart x).2) - p.cashLog x)
      - 2⁻¹ * (p.θ x * seamRate p x) + ρ * p.rise x) :=
  ((p.scaleMoves (h.freq_rate.sub h.cashLog_rate) _).sub (p.scaleMoves h.seam_moves _)).add
    (p.scaleMoves h.stair_rate ρ)

omit h in
lemma budget_transfer {t c z f d n a w r : ℝ}
    (pay : t*c*(z+d+1) + w*a ≤ r) :
    t*(c*(z+w*f+d+1) - n/2) ≤ w*(t*(c*f)-a) - 2⁻¹*(t*n) + r := by
  linear_combination pay

/-- Cover the diagonal action rate. -/
lemma paid (r : p.Room s b x σ ρ) :
    p.clock x * p.diag s b (p.chart x) σ - seamRate p x / 2 ≤
      Tiles.along (p.setup s) x ((p.heart s ρ).pot b) := by
  apply le_of_mul_le_mul_left _ h.θ_pos
  rw [← smul_eq_mul _ (Tiles.along ..), h.rate_along h.pot_rate]
  exact budget_transfer r

omit h in
lemma tri_transfer {d e c a q r g f g' f' m : ℝ}
    (base : d + 2 * e ≤ 2 * g * q + f * r)
    (hc : 0 < c) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (diag : c*g-a ≤ g') (feed : c*f ≤ f') (hm : 0 ≤ m) :
    c*d + 2*(c*e - a*q) ≤ 2*g'*q + f'*r + m := by
  linear_combination c * base + 2*q * diag + r * feed + hm

/-- Hence triangular drift in tile coordinates. -/
lemma tile_drift {K C} (pos : 0 < K)
    (t : p.Trend s (p.chart x) σ C) (r : p.Room s b x σ ρ)
    (pay : p.clock x * p.feed (p.chart x) σ C ≤ K ^ (0.2 : ℝ)) (u) :
    Tiles.Drift K (p.setup s) (p.heart s ρ) b x u := by
  unfold Tiles.Drift
  rw [h.form_along, h.bmat_meta, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_sub]
  simp only [dotProduct_smul, smul_eq_mul]
  refine tri_transfer (t b u) h.clock_pos (h.Q_nonneg ..)
    (Finset.sum_nonneg fun j _ => ?_) (h.paid r) pay (mul_nonneg (by positivity) ?_)
  · split; exact h.Q_nonneg ..; exact le_rfl
  · rw [←len_sq_dot]; positivity

end Sky

/-! ## Compact allowance

Form norm, coercivity and off-block costs use constants obtained
by compactness at unit regular momentum. Here we package sufficient
bounds; this will let us diagonalize later even if conditioning is
not uniformly bounded across the diagonal.
-/

namespace Patch

/-- Arguments of `ink` for a node in the sky. -/
def canvas (p : Patch) (x : Node) := (p.c.B.g (p.φ x.pt), unitNorm, p.ζ x)

structure Allowance (p : Patch) (s : Shape) : Prop where
  ink (x : Node) : Sky p x → ‖p.ζ x‖ = 1 →
    ((Action.freq (p.ζ x))⁻¹ ≤ p.k ∧
      ∀ b, ‖fderiv ℝ (ink s b) (p.canvas x)‖ ≤ p.k)
  size (x : Node) : Sky p x → ∀ b, ‖p.panel s b (p.chart x)‖ ≤ p.k
  cover (x : Node) : Sky p x → ∀ u, u ⬝ᵥ u ≤ p.k * ∑ b, p.Q s b (p.chart x) u
  trend (x : Node) : Sky p x → ∀ σ,
    Action.Decay p.c.B.frozen p.c.B.g flatNorm (p.φ x.pt) σ →
    ∃ C ∈ Set.Ioc 0 p.k, p.Trend s (p.chart x) σ C

open Set

lemma compact_ink (s : Shape) (A : ℝ) :
    ∃ C, ∀ (g : Ten ℝ) ξ, Action.Cone g ξ → temporalSize (unpack g) ≤ A → ‖ξ‖ = 1 →
      ((Action.freq ξ)⁻¹ ≤ C ∧ ∀ b, ‖fderiv ℝ (ink s b) (g, unitNorm, ξ)‖ ≤ C) := by
  let L := {g : Mat 4 | Temporal g ∧ temporalSize g ≤ A} ×ˢ Metric.sphere (0 : X 4) 1
  have c : IsCompact L := (isCompact_temporal 3 A).prod (isCompact_sphere ..)
  let q := fun z : Mat 4 × X 4 => z.1.inv.bil z.2 z.2
  have cq : ContinuousOn q L := by
    intro z h
    have : CAt ⊤ q z :=
      (CAt.matInv contDiffAt_fst h.1.1.lorentz.det).bil contDiffAt_snd contDiffAt_snd
    exact this.continuousAt.continuousWithinAt
  let T := L ∩ q ⁻¹' {0}
  have t : IsCompact T := c.of_isClosed_subset
    (cq.preimage_isClosed_of_isClosed c.isClosed isClosed_singleton) inter_subset_left
  have cone (z) (m : z ∈ T) : Action.Cone (pack z.1) z.2 := by
    rw [Action.cone_iff, unpack_pack_eq m.1.1.1.lorentz.symm]
    exact ⟨m.1.1.1, m.2, fun e => by simpa [e] using m.1.2⟩
  let F := fun z : Mat 4 × X 4 =>
    ((Action.freq z.2)⁻¹, fun b => fderiv ℝ (ink s b) (pack z.1, unitNorm, z.2))

  have cf : ContinuousOn F T := by
    intro z m
    have f : Continuous Action.freq := continuous_len.comp (X.tailL 3).continuous
    refine ContinuousAt.continuousWithinAt ((((f.comp continuous_snd).continuousAt).inv₀
      (freq_pos (cone z m)).ne').prodMk (continuousAt_pi.mpr fun b => ?_))
    exact ((ink_cat (cone z m) s b).continuousAt_fderiv (by simp)).comp
      (f := fun z : Mat 4 × X 4 => (pack z.1, unitNorm, z.2))
      (((packCLM.continuous.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)).continuousAt)
  obtain ⟨C, h⟩ := t.exists_bound_of_continuousOn cf
  refine ⟨C, fun g ξ a b n => ?_⟩
  obtain ⟨v, d, _⟩ := Action.cone_iff.mp a
  have k := h (unpack g, ξ) ⟨⟨⟨v, b⟩, by simpa⟩, d⟩
  simp only [F, pack_unpack, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at k
  exact ⟨(le_abs_self _).trans k.1, fun i => (norm_le_pi_norm _ i).trans k.2⟩

lemma compact_allowance (s : Shape) (A : ℝ) :
    ∃ C, ∀ p : Patch, C ≤ p.k →
      (∀ z ∈ p.land, temporalSize (ER.tensor p.c.B.g (p.φ z)) ≤ A) → p.Allowance s := by
  obtain ⟨C, ink_rate⟩ := compact_ink s A
  let U := A + ‖unitNorm‖ + ‖invTen unitNorm.1‖ + ‖invTen unitNorm.2‖
  obtain ⟨M, _, forms⟩ := Action.form_bounds s U
  obtain ⟨B, pos, drift⟩ := Action.drift s U

  refine ⟨max C (max M B), fun p cost reg => ?_⟩
  obtain ⟨kc, w⟩ := max_le_iff.mp cost
  obtain ⟨km, kb⟩ := max_le_iff.mp w
  have cond (x) (h : Sky p x) :
      Action.conditioning (p.c.B.g (p.φ x.pt)) unitNorm ≤ U :=
    add_le_add_left (add_le_add_left (add_le_add_left (reg _ h.mem) _) _) _
  constructor
  · intro x h n
    have b := ink_rate _ _ h.regular_cone (reg _ h.mem) n
    exact ⟨b.1.trans kc, fun i => (b.2 i).trans kc⟩
  · intro x h b
    exact ((forms h.regular_cone unit_pos (cond x h)).1 b).trans km
  · intro x h u
    refine ((forms h.regular_cone unit_pos (cond x h)).2 u).trans ?_
    exact mul_le_mul_of_nonneg_right km (Finset.sum_nonneg fun _ _ => h.Q_nonneg ..)
  · intro x h σ decay
    refine ⟨B, ⟨pos, kb⟩, fun b u => ?_⟩
    have e := drift _ _ flatNorm _ _ _ 1 h.regular_cone decay (cond x h)
      (h.regular_cat.lower le_top)
      ((h.box.smooth_a _ (h.toOk.at_patch h.mem)).lower le_top)
      contDiffAt_const ⟨zero_lt_one, le_rfl⟩ b u
    rw [div_one] at e
    exact e

end Patch

/-! ## Dilation

The pricing conditions involving derivatives and endpoint magnitudes
need only be checked at unit regular momentum norm.
-/

def dil (r : ℝ) : Node →L[ℝ] Node :=
  let id := ContinuousLinearMap.id ℝ
  (id ℝ).prodMap ((id (X 3)).prodMap (r • id (X 3)))

lemma dil_freq (x) {r} (a : 0 < r) : (dil r x).freq = r * x.freq := Ray.freq_dil a.le x.z

lemma dil_pt (x) (r) : (dil r x).pt = x.pt := rfl

lemma freq_smul {r : ℝ} (a : 0 < r) (ξ : X 4) :
    Action.freq (r • ξ) = r * Action.freq ξ := by
  change len (r • X.tail ξ) = _
  rw [len_smul, abs_of_pos a]; rfl

namespace Patch
variable (p : Patch) {r : ℝ} (a : 0 < r)
include a

lemma ω_dil (x) : p.ω (dil r x) = r • p.ω x := by
  change cov (p.princ x.pt) true (r • x.p) = _
  rw [cov, root_smul _ _ _ a.le, ←mul_neg, X.cons_smul]; rfl

lemma ζ_dil (x) : p.ζ (dil r x) = r • p.ζ x := by
  change (jac p.φ x.pt).inv.tp.mv (p.ω (dil r x)) = _
  rw [p.ω_dil a, Mat.mv_smul]; rfl

lemma seam_dil (x) : p.seam (dil r x) = p.seam x := by
  simp only [seam, Patch.clock, rayClock, full, dil_pt, p.ω_dil a,
    Mat.mv_smul, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a.ne']

lemma cash_dil (x) : p.cash (dil r x) = r * p.cash x := by
  simp only [cash, comp, dil_pt, p.ω_dil a, Mat.mv_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma form_dil (s ρ b x) :
    (p.heart s ρ).form b (dil r x) = (p.heart s ρ).form b x := by
  change Action.form s b (p.c.B.g (p.φ x.pt)) unitNorm (p.ζ (dil r x)) = _
  rw [p.ζ_dil a, Action.form_smul _ _ _ _ _ a.ne']; rfl

end Patch

/-- Small Lipschitz cost at point x, tested relative to momentum frequency. -/
def CheapAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ) (x : Node) (f : Node → E) : Prop :=
  DifferentiableAt ℝ f x ∧
    ∀ v : Node, ‖v‖ ≤ 1 → ‖fderiv ℝ f x (dil x.freq v)‖ ≤ K^(0.1 : ℝ)

lemma cheap_dil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K r : ℝ} {x} {f : Node → E} {c : E} (a : 0 < r)
    (e : ∀ᶠ y in 𝓝 x, f (dil r y) = f y + c)
    (t : CheapAt K (dil r x) f) : CheapAt K x f := by
  have m (v) : Moves f x (dil x.freq v) (f (dil r x) - c)
      (fderiv ℝ f (dil r x) (dil (dil r x).freq v)) := by
    have d := Moves.clm (x := x) (v := dil x.freq v) (dil r)
    have l := (d.trans (.of_diff t.1)).sub (.const _ _ c)
    rw [sub_zero] at l
    have g : dil r (dil x.freq v) = dil (dil r x).freq v := by
      rw [dil_freq _ a]; exact Prod.ext rfl (Ray.dil_mul r x.freq v.2).symm
    rw [g] at l
    exact l.congr (e.mono fun _ w => (eq_sub_of_add_eq w.symm))
  exact ⟨(m 0).diff, fun v b => by rw [(m v).velocity]; exact t.2 _ b⟩

namespace Sky
variable {p : Patch} {x : Node} (h : Sky p x)
include h

lemma cash_nhds : ∀ᶠ y in 𝓝 x, p.cash y ≠ 0 :=
  h.cash_rate.diff.continuousAt.eventually_ne h.cash_pos.ne'

lemma ticker_dil (ρ) {r} (b : 0 < r) :
    ∀ᶠ y in 𝓝 x, p.ticker ρ (dil r y) = p.ticker ρ y + Real.log r := by
  filter_upwards [h.cash_nhds] with y m
  rw [ticker, ticker, p.cash_dil b, Real.log_mul b.ne' m]
  rw [stair, dil_pt, ←stair]
  abel

lemma pot_dil (s ρ j) {r} (b : 0 < r) :
    ∀ᶠ y in 𝓝 x, (p.heart s ρ).pot j (dil r y) = (p.heart s ρ).pot j y + 0 := by
  have c : Continuous Action.freq := continuous_len.comp (X.tailL 3).continuous
  have f : ContinuousAt (fun y => Action.freq (p.ζ y)) x :=
    c.continuousAt.comp (f := p.ζ) h.chart_moves.diff.continuousAt.snd
  filter_upwards [h.cash_nhds, f.eventually_ne (freq_pos h.regular_cone).ne'] with y m n
  simp only [Patch.heart, p.cash_dil b, p.seam_dil b, p.ζ_dil b, freq_smul b,
    Real.log_mul b.ne' m, Real.log_mul b.ne' n, stair, dil_pt, add_zero, add_sub_add_left_eq_sub]

end Sky

/-! ## The pointwise certificate we will prove -/

namespace Patch

/-- Derivative and endpoint costs. -/
structure Light (p : Patch) (s : Shape) (K ρ : ℝ) (x : Node) : Prop where
  form (b) : CheapAt K x ((p.heart s ρ).form b)
  pot (b) : CheapAt K x ((p.heart s ρ).pot b)
  ticker : CheapAt K x (p.ticker ρ)
  fare (b) : |(p.heart s ρ).pot b x| ≤ Real.log K / 4
  travel : |p.ticker ρ x - x.lf| ≤ Real.log K / 4

/-- Pointwise pricing on a corridor, at tile scale K and staircase price ρ. -/
structure Ticket (p : Patch) (s : Shape) (K ρ : ℝ) : Prop where
  ok : p.Ok
  allowance : p.Allowance s
  large : p.k ^ 20 ≤ K
  light (x) : Sky p x → ‖p.ζ x‖ = 1 → p.Light s K ρ x
  drift (x) : Sky p x → ∀ b u, Tiles.Drift K (p.setup s) (p.heart s ρ) b x u
  drop (x) : Sky p x → Tiles.along (p.setup s) x (p.ticker ρ) ≤ 0

namespace Ticket
variable {p : Patch} {s : Shape} {K ρ : ℝ} (t : p.Ticket s K ρ) {x : Node}
include t

lemma size : p.k ≤ K := (le_self_pow₀ t.ok.one (by decide)).trans t.large

lemma big : 1 < K := by price only [t.ok.big, t.size]

lemma in_sky (a : x.ok) (b : Tiles.Buffer K (p.setup s) x.pt) : Sky p x := by
  obtain ⟨y, h, d⟩ := b
  refine ⟨t.ok, a, t.ok.in_near (z := y.pt) ?_ ?_ ?_⟩
  · rw [central, Node.pt, Ray.event, X.tail_cons]; exact h.2.1
  · exact lt_of_lt_of_le (neg_lt_neg (Real.rpow_lt_one_of_one_lt_of_neg t.big (by norm_num))) h.2.2.2
  · exact d.trans (by price +logs only [t.big, t.large, t.ok.one])

lemma legal (m : Tiles.Legal K (p.setup s) x) : Sky p x :=
  t.in_sky m.1 ⟨x, m, by rw [dist_self]; exact Real.rpow_nonneg (by price only [t.big]) _⟩

lemma lights (h : Sky p x) : p.Light s K ρ x := by
  let r := ‖p.ζ x‖⁻¹
  have n := norm_pos_iff.mpr h.regular_cone.ne
  have a : 0 < r := inv_pos.mpr n
  have f := dil_freq x a
  have g : Sky p (dil r x) :=
    ⟨h.toOk, (mul_pos a h.freq).trans_eq f.symm, h.field⟩
  have u := t.light _ g (by
    rw [p.ζ_dil a, norm_smul, Real.norm_of_nonneg a.le, inv_mul_cancel₀ n.ne'])
  have d := h.ticker_dil ρ a
  have e b := h.pot_dil s ρ b a
  exact {
    ticker := cheap_dil a d u.ticker
    pot b := cheap_dil a (e b) (u.pot b)
    form b := cheap_dil (c := 0) a
      (.of_forall fun _ => by rw [p.form_dil a, add_zero]) (u.form b)
    fare b := by simpa only [(e b).self_of_nhds, add_zero] using u.fare b
    travel := by
      have ne := ne_of_gt h.freq
      have v := u.travel
      rw [d.self_of_nhds, Node.lf, f, Real.log_mul a.ne' ne,
        add_comm (Real.log r), add_sub_add_right_eq_sub] at v
      exact v }

lemma form_size (h : Sky p x) (b) :
    ‖(p.heart s ρ).form b x‖ ≤ K ∧
    ((p.heart s ρ).form b x).transpose = (p.heart s ρ).form b x :=
  ⟨(t.allowance.size x h b).trans t.size, Action.transpose_form ..⟩

lemma cover (h : Sky p x) (u) :
    u ⬝ᵥ u ≤ K * ∑ b, (p.heart s ρ).q b x u :=
  (t.allowance.cover x h u).trans
    (mul_le_mul_of_nonneg_right t.size (Finset.sum_nonneg fun _ _ => h.Q_nonneg ..))

end Ticket
end Patch

section
open Tiles hiding Node
variable {K : Scale} {p : ℋ Patch} {s : Shape} {ρ : ℋ ℝ}
  (t : Ev (p.Ticket s K.val ρ))
include t

lemma ticket_lips {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Node → E)}
    (d : Ev (∀ x, p.Light s K.val ρ x → CheapAt K.val x f)) :
    Lips K (p.setup s) f := by
  intro x a b
  have e : Ev (CheapAt K.val x f) := by
    evt [t, d, a, b]; exact d _ (t.lights (t.in_sky a b))
  refine ⟨e.mono fun h => h.1, fun v m => ?_⟩
  exact Scale.Bd.of_le (by evt [e, m]; exact e.2 _ m)

lemma ticket_ok : HeartOk K (p.setup s) (p.heart s ρ) where
  form b := ticket_lips t (Ev.all (fun _ h => h.form b))
  pot b := ticket_lips t (Ev.all (fun _ h => h.pot b))
  size x b m := by evt [t, m]; exact t.form_size (t.legal m) b
  pos x u b m := by evt [t, m]; exact (t.legal m).Q_nonneg ..
  cover x u m := by evt [t, m]; exact t.cover (t.legal m) _
  drift x u b m := by evt [t, m]; exact t.drift _ (t.legal m) b _

/-- Pricing via the bridge from infinitesimal estimates to
`Ultra.Rays`. For amplitudes, use `heart`. For frequencies,
`ticker` is nonincreasing along rays (up to small costs of jumps);
replacing by log frequency only costs endpoint powers. -/
lemma ticket_rays (m : Ultra.Mild K Tiles.light (p.setup s)) :
    Ultra.Rays K (p.setup s) lane false := by
  apply rays_of_heart m (ticket_ok t)
  intro x y h
  have r : Lips K (p.setup s) (p.ticker ρ) := ticket_lips t (Ev.all (fun _ l => l.ticker))
  have d := monotone m h r (fun z l => by evt [t, l]; exact t.drop _ (t.legal l))
  have a (z : ℋ Node) (u : Ev (Legal K.val (p.setup s) z)) :
      Ev (p.Light s K.val ρ z) := by evt [t, u]; exact t.lights (t.legal u)
  have l := a x h.left
  have q := a y h.right
  have big : Ev (Real.exp 10 ≤ K.val) := K.large _
  refine ⟨fun b => Scale.Bd.of_le ?_, Scale.Bd.of_le ?_, by simp⟩
  · evt [l, q, big]; simp only [lane]; price +logs only [l.fare b, q.fare b, big]
  · evt [l, q, big, d]; simp only [lane]; price +logs only [l.travel, q.travel, big, d]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
