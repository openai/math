module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksShooterSeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed.Solver
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Metric and gas columns holomorphic in amplitude

Fits the analytic trails of `Solver` back to the full primary system,
and computes derivatives of the gas via the same interior formulas.
Provides `Primaries`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Filter Set MeasureTheory Function
open scoped Topology FastInstances FastInstances.Normed

section
open Sphere Sphere.Shooting

/-- A holomorphic metric trial family. -/
structure Data where
  d : ℝ
  pos : 0 < d
  small : d ≤ 1
  v : ℝ
  m : ℝ
  A : Domain
  g : ℂ → Trail
  hol : Hol A g

namespace Data
open scoped RealArith

variable (s : Data)

abbrev X := Ioi s.d
abbrev P := ℝ × ℝ
abbrev W := s.X ×ˢ (univ : Set ℝ)

structure Fits (a : ℝ) (r : Run) : Prop where
  mem : (a : ℂ) ∈ s.A
  tracks : Tracks r s.d (s.g a)
  eqn : r.p = (s.v, s.m*a)

def Z (p : P) := max p.2 (s.d/4)
def E (p : P) := ene p.1 (s.Z p)
def U (p : P) := s.Z p - s.E p
def H := Primary.H (s.v, s.m)

def base (a : ℂ) (p : P) := a^2 * s.H (s.E p)
def fac (a : ℂ) (p : P) := factor (s.g a) p.1 (s.E p) (s.U p)
def F (a : ℂ) (p : P) := s.base a p * s.fac a p

variable {x z a : ℝ} {r : Run}

lemma lower (hx : x ∈ s.X) : s.d < x := hx
lemma xp (hx : x ∈ s.X) : 0 < x := s.pos.trans hx
lemma quarter : 0 < s.d/4 := by rarith [s.pos]

lemma Zp (p : P) : 0 < s.Z p := s.quarter.trans_le (le_max_right ..)
lemma live (p : P) (hp : p ∈ s.W) : Live (s.E p) (s.U p) := ene_live (s.xp hp.1) (s.Zp p)

lemma cZ : ContinuousOn s.Z s.W := continuousOn_snd.sup continuousOn_const
lemma cE : ContinuousOn s.E s.W :=
  (((s.cZ.pow 2).div_const _).add continuousOn_fst).div s.cZ (fun _ _ => (s.Zp _).ne')
lemma cU : ContinuousOn s.U s.W := s.cZ.sub s.cE
lemma smooth : ContDiff ℝ 1 s.H := smooth_H _

lemma fam_base : Fam s.A s.W s.base :=
  (Fam.over differentiableOn_id).sq.mul (.real (s.smooth.continuous.comp_continuousOn s.cE))

lemma fam_fac : Fam s.A s.W s.fac :=
  s.hol.factor continuousOn_fst s.cE s.cU s.live

lemma fam_F : Fam s.A s.W s.F := s.fam_base.mul s.fam_fac

lemma clamp (hx : x ∈ s.X) :
    (r.atX x).f (s.Z (x,z)) = (r.atX x).f z := by
  have zero (t : ℝ) (ht : t ≤ s.d/4) : (r.atX x).f t = 0 := by
    by_contra hn
    rarith [(r.cut (s.xp hx).le hn).1, s.lower hx, ht]
  change (r.atX x).f (max z _) = _
  rcases le_total z (s.d/4) with h|h
  · rw [max_eq_right h, zero _ le_rfl, zero _ h]
  rw [max_eq_left h]

lemma Fits.F {s : Data} (h : s.Fits a r) (hx : x ∈ s.X) :
    s.F a (x,z) = (r.atX x).f z := by
  rw [← s.clamp hx, h.tracks.gas (s.lower hx).le (s.Zp _), h.eqn, H_scale]
  push_cast
  rfl

/-! ## Metric columns -/

def R (a : ℂ) (x : ℝ) := Complex.exp (radius (s.g a) x)

def mom (w : ℝ → ℝ) (a : ℂ) (x : ℝ) :=
  ∫ z in s.d/4..5, (w z : ℂ) *
    (s.R a x ^ 2 * s.F a (x,z)^2 * ((z^3)⁻¹ : ℝ))

def dk (a : ℂ) (x : ℝ) :=
  -2 + 3*geom (s.g a) x + 3*s.mom (·^2) a x

def dl (a : ℂ) (x : ℝ) :=
  (s.g a x).2^2 - s.mom (fun _ => 1) a x

def met (a : ℂ) (x : ℝ) : M :=
  ((time (s.g a) x, (s.g a x).1), (radius (s.g a) x, (s.g a x).2), s.dk a x, s.dl a x)

lemma fam_mom {w : ℝ → ℝ} (hw : Continuous w) : Fam s.A s.X (s.mom w) := by
  unfold mom
  exact Fam.integral (by rarith [s.small])
    ((Fam.real (hw.comp_continuousOn continuousOn_snd)).mul
      (((s.hol.radius.eval continuousOn_fst).exp.sq.mul
        (s.fam_F.comp continuousOn_id (fun _ h => ⟨h.1, trivial⟩)).sq).mul
        (.real ((continuousOn_snd.pow 3).inv₀ fun _ h =>
          pow_ne_zero _ (s.quarter.trans_le h.2.1).ne'))))

lemma fam_dk : Fam s.A s.X s.dk :=
  (Fam.const.add (.mul .const (s.hol.geom.eval continuousOn_id))).add
    (.mul .const (s.fam_mom (continuous_id.pow 2)))

lemma fam_met : Fam s.A s.X s.met :=
  let v := s.hol.fam.eval (s := s.X) continuousOn_id
  ((s.hol.time.eval continuousOn_id).prod v.fst).prod
    (((s.hol.radius.eval continuousOn_id).prod v.snd).prod
      (s.fam_dk.prod (v.snd.sq.sub (s.fam_mom continuous_const))))

namespace Fits

variable {s : Data} (h : s.Fits a r)
include h

lemma mom (hx : x ∈ s.X) (w : ℝ → ℝ) :
    s.mom w a x = (r.atX x).moment w := by
  rw [r.moment s.pos s.small (s.lower hx).le, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun z _ => ?_
  rw [h.F hx, R, h.tracks.radius (s.lower hx).le, Point.den, Point.R, div_eq_mul_inv]
  push_cast
  rfl

lemma dk (hx : x ∈ s.X) : s.dk a x = (r.atX x).dk := by
  rw [Data.dk, h.mom hx, Point.moment_C, h.tracks.geom (s.lower hx).le, Point.dk]
  push_cast
  rfl

lemma met (hx : x ∈ s.X) : s.met a x = column (r.y x) (r.atX x) := by
  have u := (s.lower hx).le
  rw [Data.met, dl, h.tracks.time u, h.tracks.radius u, h.tracks.eqn _ u, h.dk hx,
    h.mom hx, Point.moment_D, column, Point.dl]
  push_cast
  rfl

end Fits

/-! ## Gas derivatives

The transported expression differentiates in x without moving angular
cuts. Write the derivative explicitly with the dk formula; we only
assert that it *is* the derivative on the realized shots.
-/

def V (p : P) := 1 / s.Z p
def rx (p : P) := rayX p.1 (s.U p)
def rz (p : P) := rayZ (s.E p) (s.U p)
def C (p : P) := coeff (s.E p) (s.U p)
def dx (p : P) (t : ℝ) := 1 + (-s.V p * s.U p) * (t^2 * (2-t^2))
def dz (p : P) (t : ℝ) := s.V p + (1-t^2) * (-s.V p)
def dC (p : P) (t : ℝ) :=
  (-(2*t*(-s.V p)) * s.rz p t - (-(2*t*s.U p)) * s.dz p t) / s.rz p t ^ 2
def i (a : ℂ) (x : ℝ) := (s.g a x).1⁻¹
def di (a : ℂ) (x : ℝ) := -(s.dk a x * s.i a x) * s.i a x^2

def log (a : ℂ) (p : P) := clock (s.g a) p.1 (s.E p) (s.U p)

def dlog (a : ℂ) (p : P) (t : ℝ) :=
  s.dC p t * s.i a (s.rx p t) +
    s.C p t * (s.dx p t * s.di a (s.rx p t))

def dfac (a : ℂ) (p : P) := s.fac a p * ∫ t in (0:ℝ)..1, s.dlog a p t

def dbase (a : ℂ) (p : P) := a^2 * ((deriv s.H (s.E p) * s.V p : ℝ) : ℂ)
def dF (a : ℂ) (p : P) :=
  s.dbase a p * s.fac a p + s.base a p * s.dfac a p

abbrev T := s.W ×ˢ unit

lemma rx_mem {p : P} {t : ℝ} (hp : p ∈ s.W) (ht : t ∈ unit) : s.rx p t ∈ s.X :=
  (s.lower hp.1).trans_le (rayX_ge ht)

lemma rz_pos {p : P} {t : ℝ} (hp : p ∈ s.W) (ht : t ∈ unit) : 0 < s.rz p t :=
  (s.live _ hp).pos ht

lemma fam_log : Fam s.A s.T (fun a => uncurry (s.log a)) :=
  s.hol.clock continuousOn_fst.fst (front s.cE) (front s.cU) continuousOn_snd
    (fun _ h => s.rz_pos h.1 h.2)

lemma cV : ContinuousOn s.V s.W :=
  continuousOn_const.div s.cZ (fun _ _ => (s.Zp _).ne')

lemma cdC : ContinuousOn (uncurry s.dC) s.T := by
  have t : ContinuousOn Prod.snd s.T := continuousOn_snd
  have t2 := (continuousOn_const (c := (2:ℝ))).mul t
  have z : ContinuousOn (uncurry s.rz) s.T :=
    cont_rayZ (front s.cE) (front s.cU) t
  have v := front (q := unit) s.cV
  have d : ContinuousOn (uncurry s.dz) s.T :=
    v.add ((continuousOn_const.sub (t.pow 2)).mul v.neg)
  exact (((t2.mul v.neg).neg.mul z).sub ((t2.mul (front s.cU)).neg.mul d)).div (z.pow 2)
    (fun _ h => pow_ne_zero _ (s.rz_pos h.1 h.2).ne')

lemma fam_dlog : Fam s.A s.T (fun a => uncurry (s.dlog a)) := by
  have t : ContinuousOn Prod.snd s.T := continuousOn_snd
  have x : ContinuousOn (uncurry s.rx) s.T :=
    cont_rayX continuousOn_fst.fst (front s.cU) t
  have c : ContinuousOn (uncurry s.C) s.T :=
    cont_coeff (front s.cE) (front s.cU) t (fun _ h => s.rz_pos h.1 h.2)
  have d : ContinuousOn (uncurry s.dx) s.T :=
    continuousOn_const.add (((front s.cV).neg.mul (front s.cU)).mul
      ((t.pow 2).mul (continuousOn_const.sub (t.pow 2))))
  have k := s.fam_dk.comp x (fun _ h => s.rx_mem h.1 h.2)
  have u := s.hol.inv x
  exact ((Fam.real s.cdC).mul u).add ((Fam.real c).mul
    ((Fam.real d).mul ((k.mul u).neg.mul u.sq)))

lemma fam_dF : Fam s.A s.W s.dF := by
  have b : Fam s.A s.W s.dbase :=
    (Fam.over differentiableOn_id).sq.mul (.real
      (((s.smooth.continuous_deriv le_rfl).comp_continuousOn s.cE).mul s.cV))
  have f : Fam s.A s.W s.dfac :=
    s.fam_fac.mul (Fam.integral zero_le_one (k := s.dlog) s.fam_dlog)
  exact (b.mul s.fam_fac).add (s.fam_base.mul f)

variable {t : ℝ}

lemma dE : HasDerivAt (fun w => s.E (w,z)) (s.V (x,z)) x :=
  ((hasDerivAt_id' x).const_add (s.Z (x,z)^2/2)).div_const (s.Z (x,z))

lemma dU : HasDerivAt (fun w => s.U (w,z)) (-s.V (x,z)) x :=
  s.dE.const_sub (s.Z (x,z))

lemma d_rx : HasDerivAt (fun w => s.rx (w,z) t) (s.dx (x,z) t) x :=
  ((hasDerivAt_id' x).add (((s.dU.pow 2).mul_const _).div_const _)).congr_deriv (by
    unfold dx; norm_num; rarith)

lemma d_rz : HasDerivAt (fun w => s.rz (w,z) t) (s.dz (x,z) t) x :=
  s.dE.add (s.dU.const_mul _)

lemma d_C (hx : x ∈ s.X) (ht : t ∈ unit) :
    HasDerivAt (fun w => s.C (w,z) t) (s.dC (x,z) t) x :=
  (s.dU.const_mul _).neg.div s.d_rz (s.rz_pos ⟨hx, trivial⟩ ht).ne'

lemma d_base {u : ℂ} :
    HasDerivAt (fun w => s.base u (w,z)) (s.dbase u (x,z)) x :=
  (((s.smooth.differentiable (by simp) _).hasDerivAt.comp _ s.dE).ofReal_comp).const_mul _

private lemma under {Y : Set ℝ} (hY : IsOpen Y) {f g : ℝ → ℝ → ℂ}
    (cf : ContinuousOn (uncurry f) (Y ×ˢ unit))
    (cg : ContinuousOn (uncurry g) (Y ×ˢ unit))
    (d : ∀ w ∈ Y, ∀ t ∈ unit, HasDerivAt (fun u => f u t) (g w t) w) (hx : x ∈ Y) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..1, f u t) (∫ t in (0:ℝ)..1, g x t) x := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  obtain ⟨K, ck, hk, sub⟩ := exists_compact_subset hY hx
  obtain ⟨C, hC⟩ := (ck.prod isCompact_Icc).exists_bound_of_continuousOn
    (cg.mono (prod_mono sub Subset.rfl))
  have i (w) (hw : w ∈ Y) : IntegrableOn (f w) unit :=
    (cf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hw, ht⟩)).integrableOn_Icc
  have c : ContinuousOn (g x) unit :=
    cg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)
  have t := ae_restrict_mem (μ := volume) (s := unit) measurableSet_Icc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (mem_interior_iff_mem_nhds.mp hk)
    ((hY.eventually_mem hx).mono (fun _ hw => (i _ hw).aestronglyMeasurable))
    (i _ hx) (c.aestronglyMeasurable measurableSet_Icc)
    (t.mono (fun t ht w hw => hC (w,t) ⟨hw, ht⟩))
    (integrable_const C) (t.mono (fun _ ht _ hw => d _ (sub hw) _ ht))).2

namespace Fits

variable {s : Data} (h : s.Fits a r)
include h

lemma inv (hx : x ∈ s.X) : HasDerivAt (s.i a) (s.di a x) x := by
  let k (w) := (s.g a w).1
  have eq (w) (hw : w ∈ s.X) : k w = (r.atX w).k := by
    unfold k
    rw [h.tracks.eqn _ (s.lower hw).le]
    rfl
  have d : HasDerivAt k (s.dk a x * (k x)⁻¹) x := by
    rw [h.dk hx, eq x hx, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact (r.dK (s.xp hx)).ofReal_comp.congr_of_eventuallyEq
      ((isOpen_Ioi.eventually_mem hx).mono eq)
  exact (d.inv (s.hol.ne _ h.mem x)).congr_deriv (by rw [div_eq_mul_inv, ← inv_pow]; rfl)

lemma log (hx : x ∈ s.X) (ht : t ∈ unit) :
    HasDerivAt (fun w => s.log a (w,z) t) (s.dlog a (x,z) t) x := by
  have u := (h.inv (s.rx_mem (p := (x,z)) ⟨hx, trivial⟩ ht)).scomp x s.d_rx
  rw [Complex.real_smul] at u
  exact (s.d_C hx ht).ofReal_comp.mul u

omit h in
private lemma slice {f : P → ℝ → ℂ} (hf : ContinuousOn (uncurry f) s.T) :
    ContinuousOn (uncurry (fun w => f (w,z))) (s.X ×ˢ unit) :=
  hf.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
    (fun _ h => ⟨⟨h.1, trivial⟩, h.2⟩)
lemma fac (hx : x ∈ s.X) :
    HasDerivAt (fun w => s.fac a (w,z)) (s.dfac a (x,z)) x := by
  exact (under (f := fun w => s.log a (w,z)) (g := fun w => s.dlog a (w,z)) isOpen_Ioi
    (slice (s.fam_log.row h.mem)) (slice (s.fam_dlog.row h.mem))
    (fun _ hw _ ht => h.log hw ht) hx).cexp

lemma dF (hx : x ∈ s.X) :
    HasDerivAt (fun w => ((r.atX w).f z : ℂ)) (s.dF a (x,z)) x :=
  (s.d_base.mul (h.fac hx)).congr_of_eventuallyEq
    ((isOpen_Ioi.eventually_mem hx).mono (fun _ hw => (h.F hw).symm))

end Fits

lemma ray (r : Run) (hx : 0 < x) (z : ℝ) :
    let f := fun p : P => (r.P p.1).f p.2
    DifferentiableAt ℝ f (r.y x, z) ∧
      fderiv ℝ f (r.y x, z) (z^2/2 + (r.atX x).q, -(r.atX x).k * z) = f (r.y x, z) := by
  intro f
  have h := r.run hx.le
  rcases lt_or_ge 0 z with hz|hz
  · exact ⟨h.ray.diff _ hz, h.ray.trans _ hz⟩
  have q : Tendsto (fun p : P => -(r.P p.1).q) (𝓝 (r.y x, z)) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (-(r.atX x).q) by rw [r.q hx.le, neg_neg]]
    exact h.dq.continuousAt.neg.tendsto.comp continuousAt_fst
  have e : f =ᶠ[𝓝 (r.y x, z)] fun _ => 0 := by
    filter_upwards [q (Ioi_mem_nhds hx),
      continuousAt_fst (Iic_mem_nhds (r.ok.yin_lt hx)),
      continuousAt_snd.tendsto.eventually_lt (q.div_const 4) (by rarith [hx, hz])]
      with p hp hc hz
    by_contra hn
    exact hz.asymm (r.cut (show 0 < -(r.P p.1).q from hp).le (by
      rw [Run.atX, Run.y, r.ok.yin_q hc]
      exact hn)).1
  have d := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (r.y x, z)).congr_of_eventuallyEq e
  exact ⟨d.differentiableAt, by rw [d.fderiv]; exact e.self_of_nhds.symm⟩

abbrev fy (r : Run) (x z : ℝ) := Pair.fy (Point.radial r.P) (r.y x) z
abbrev zfz (r : Run) (x z : ℝ) := z * Pair.fz (Point.radial r.P) (r.y x) z

lemma via_y (r : Run) (hx : 0 < x) (z : ℝ) :
    HasDerivAt (fun w => (r.atX w).f z) ((r.atX x).k⁻¹ * fy r x z) x :=
  (dir_pair (ray r hx z).1 (r.dy hx) (hasDerivAt_const x z)).congr_deriv (by
    rw [dir_split, zero_mul, add_zero]; rfl)

lemma via_z (r : Run) (hx : 0 < x) (z : ℝ) :
    ((z^2/2-x) * fy r x z - (r.atX x).f z) * (r.atX x).k⁻¹ = zfz r x z := by
  rw [mul_inv_eq_iff_eq_mul₀ (r.point hx.le).k.ne]
  have t := (ray r hx z).2
  rw [dir_split, r.q hx.le] at t
  change (z^2/2 + -x) * fy r x z + _ * Pair.fz (Point.radial r.P) (r.y x) z = (r.atX x).f z at t
  unfold zfz
  rarith [t]

def FY (a : ℂ) (p : P) := (s.g a p.1).1 * s.dF a p

def FZ (a : ℂ) (p : P) :=
  (((p.2^2/2-p.1 : ℝ) : ℂ) * s.FY a p - s.F a p) * s.i a p.1

def packet (a : ℂ) (p : P) : G := (s.F a p, s.FY a p, s.FZ a p)

lemma fam_packet : Fam s.A s.W s.packet := by
  have y : Fam s.A s.W s.FY := (s.hol.fam.fst.eval continuousOn_fst).mul s.fam_dF
  exact s.fam_F.prod (y.prod
    ((((Fam.real (((continuousOn_snd.pow 2).div_const _).sub continuousOn_fst)).mul y).sub
      s.fam_F).mul (s.hol.inv continuousOn_fst)))

lemma Fits.packet {s : Data} (h : s.Fits a r) (hx : x ∈ s.X) :
    s.packet a (x,z) = gas r.P (r.y x) z := by
  have k : (s.g a x).1 = (r.atX x).k := by rw [h.tracks.eqn _ (s.lower hx).le]; rfl
  have y : s.FY a (x,z) = fy r x z := by
    rw [FY, k, (h.dF hx).unique (via_y r (s.xp hx) z).ofReal_comp,
      ← Complex.ofReal_mul, mul_inv_cancel_left₀ (r.point (s.xp hx).le).k.ne]
  have u : s.FZ a (x,z) = zfz r x z := by
    rw [FZ, y, h.F hx, i, k, ← via_z r (s.xp hx) z]
    push_cast
    rfl
  rw [Data.packet, h.F hx, y, u]
  rfl

/-! ## Analytic sheet -/

def sheet : Sheet := ⟨s.met, fun a x z => s.packet a (x,z)⟩

theorem good {U : Set ℂ} {Y : Set ℝ} (u : U ⊆ s.A) (y : Y ⊆ s.X) :
    s.sheet.Good U Y where
  met _ ha _ hx :=
    let h := s.A.isOpen.mem_nhds (u ha)
    ⟨(s.fam_met.diff _ (y hx)).differentiableAt h,
      s.fam_met.cont.continuousAt (prod_mem_nhds h (Ioi_mem_nhds (y hx))),
      s.hol.ne _ (u ha) _⟩
  packet _ ha x hx z :=
    let h := s.A.isOpen.mem_nhds (u ha)
    ⟨(s.fam_packet.diff (x,z) ⟨y hx, trivial⟩).differentiableAt h,
      s.fam_packet.cont.continuousAt
        (prod_mem_nhds h (prod_mem_nhds (Ioi_mem_nhds (y hx)) univ_mem))⟩

theorem Fits.realizes {s : Data} {Y : Set ℝ} (h : s.Fits a r) (y : Y ⊆ s.X) :
    s.sheet.Realizes Y r.L r.p a :=
  fun _ hx => ⟨h.met (y hx), fun _ => h.packet (y hx)⟩

end Data

public theorem makePrimaries : Primaries := by
  refine ⟨unique, limit, ?_⟩
  intro L v m a h d hd
  have dp : 0 < min d 1 := lt_min hd one_pos
  obtain ⟨A, g, ha, hg, ev⟩ := analytic_trial h dp (min_le_right ..)
  let s : Data := ⟨_, dp, min_le_right .., v, m, A, g, hg⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (A.isOpen.mem_nhds ha)
  obtain ⟨t, ht, good⟩ := Metric.eventually_nhds_iff.mp ev
  have u : Metric.ball (a : ℂ) (min r t) ⊆ s.A :=
    (Metric.ball_subset_ball (min_le_left ..)).trans sub
  have y : Ioi d ⊆ s.X := Ioi_subset_Ioi (min_le_left ..)
  refine ⟨_, lt_min hr ht, s.sheet, s.good u y, fun b hb => ?_⟩
  have lt := (lt_min_iff.mp (Metric.mem_ball.mp hb)).2
  rw [Complex.isometry_ofReal.dist_eq] at lt
  obtain ⟨b', ok⟩ := good lt
  have fits : s.Fits b ⟨_, _, b'⟩ := ⟨u hb, ok, rfl⟩
  exact fits.realizes y

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Shooter.Seed.makePrimaries

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed
