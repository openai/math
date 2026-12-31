module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactFrame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Conormal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.CapUnit
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStokes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBase

/-!
# Compact energy setting and costs

Radial localization, the abstract curvature scene and energy budgets,
the stationary geometric fields, hypotheses and stages for the
abstract energy argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open SmoothBranching

/-!
## Compact-part probes

Package a restriction of the probe filter to points on the compact part
(the limiting radial coordinate is positive).
-/

/-- Limiting radial coordinate. -/
def Probe.rad {z : Zone} (p : Probe z) : ℝ := stdlim (Kerr.x p.x.val)

/-- Probe filter restricted to the compact part. -/
def Test.compact {z : Zone} (μ : Test z) : Filter (Probe z) :=
  μ.probes ⊓ 𝓟 {p | 0 < p.rad}

theorem Test.compact_iff {z : Zone} {μ : Test z} {P : Probe z → Prop} :
    (∀ᶠ p in μ.compact, P p) ↔ ∀ᶠ p in μ.probes, 0 < p.rad → P p :=
  eventually_inf_principal

theorem Test.compact_le {z : Zone} (μ : Test z) : μ.compact ≤ μ.probes :=
  inf_le_left

theorem Test.compact_rad {z : Zone} (μ : Test z) : ∀ᶠ p in μ.compact, 0 < p.rad :=
  Test.compact_iff.mpr (Eventually.of_forall fun _ => id)

instance {z : Zone} (μ : Test z) : CountableInterFilter μ.compact := by
  unfold Test.compact
  infer_instance

namespace Probe
section

variable {d : Drum} (p : Probe d.zone)

theorem near_rad : Near (𝓝 p.rad) (Kerr.x p.x.val) := by
  refine near_stdlim _ (bound_one_iff.mpr ⟨2, Ev.of_forall ?_⟩)
  intro i
  rw [abs_norm, Real.norm_eq_abs, abs_of_pos (d.good.x_pos p.x.property)]
  exact (d.good.x_lt p.x.property).le

theorem rad_nonneg : 0 ≤ p.rad :=
  (Near.const 0).le p.near_rad
    (Ev.of_forall (fun [_] => (d.good.x_pos p.x.property).le))

theorem rad_pos : 0 < p.rad ↔ 1 ≲ Kerr.x p.x.val := by
  constructor
  · intro h
    have h2 := half_pos h
    refine Bound.of_at ((p.rad/2)⁻¹)
      (((Near.const _).ev_lt p.near_rad (half_lt_self h)).mono ?_)
    intro i hi
    rw [abs_one, ← div_eq_inv_mul, one_le_div h2]
    exact hi.le.trans (le_abs_self _)
  · rintro ⟨C, -, hC⟩
    apply lt_of_le_of_ne p.rad_nonneg
    intro h
    have le := (Near.const |(1:ℝ)|).le
      (p.near_rad.map_nhds (f := fun x => C * |x|) (continuous_const.mul continuous_abs).continuousAt)
      hC
    simp [← h] at le
    exact not_le_of_gt zero_lt_one le

end

/-! ## Spatial limit of a probe -/

def pole {z : Zone} (p : Probe z) : V 4 :=
  stdlim (tx 0 (sp p.x.val))

variable {d : Drum} (p : Probe d.zone)

theorem near_pole : Near (𝓝 p.pole) (tx 0 (sp p.x.val)) :=
  d.near_baseLim p.x

theorem x_pole : Kerr.x p.pole = p.rad := by
  have h := p.near_pole.map_nhds continuous_x.continuousAt
  simp only [x_tx] at h
  exact (stdlim_eq h).symm

theorem rad_le : p.rad ≤ 0.66 :=
  p.near_rad.le (Near.const _) (Ev.of_forall fun [_] =>
    p.x.property.2.2.trans d.good.inner.2)

end Probe

/-!
## Radial cutoff multipliers

Multipliers localizing by the limiting radial coordinate. Explicit formulas
for directional derivatives, near their standard parts at a probe (for
limiting vector fields).
-/

namespace Drum

variable (d : Drum)

def radial (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Jet d.zone ℝ :=
  d.jx.post f fun _ => hf.contDiffAt

variable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)

lemma D_jx [UIdx] (Z : Jet d.zone (V 4)) (z : d.zone.Loc) :
    Z.D d.jx z = covX z.val ⬝ᵥ Z z := by
  have h : Zone.Represents d.jx.run x := Jet.represents_of _
  rw [covX_dot, h.eq_D]

lemma D_radial [UIdx] (Z : Jet d.zone (V 4)) (z : d.zone.Loc) :
    Z.D (d.radial f hf) z = deriv f (x z.val) * (covX z.val ⬝ᵥ Z z) := by
  rw [radial, Jet.D_post, Jet.run_ap, Jet.run_post, D_jx, fderiv_eq_smul_deriv,
    jx_apply, smul_eq_mul, mul_comm]

lemma P_radial [UIdx] (i : Fin 4) (z : d.zone.Loc) :
    (d.radial f hf).P i z = deriv f (x z.val) * covX z.val i := by
  rw [Jet.P, D_radial]
  change _ * (covX z.val ⬝ᵥ Pi.single i 1) = _
  rw [dotProduct_single, mul_one]

end Drum

namespace Probe

variable {d : Drum} (p : Probe d.zone)

lemma near_covX : Near (𝓝 (covX p.pole)) (covX p.x.val) := by
  have h : Kerr.x p.pole < 2 :=
    p.x_pole ▸ lt_of_le_of_lt p.rad_le (by norm_num)
  have e := p.near_pole.map_nhds (contDiffAt_covX (k := ∞) h).continuousAt
  refine e.congr (Ev.of_forall ?_)
  intro i
  have hz := d.good.x_lt p.x.property
  have hw : Kerr.x (tx 0 (sp p.x.val)) < 2 := by rw [x_tx]; exact hz
  rw [covX_eq hw, covX_eq hz, ang_tx]
  rfl

variable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)

lemma near_radial : Near (𝓝 (f p.rad)) (d.radial f hf p.x) :=
  p.near_rad.map_nhds hf.continuous.continuousAt

lemma near_D_radial {Z : Jet d.zone (V 4)} {v : V 4} (h : Near (𝓝 v) (Z p.x)) :
    Near (𝓝 (deriv f p.rad * (covX p.pole ⬝ᵥ v))) (Z.D (d.radial f hf) p.x) := by
  simp only [Drum.D_radial]
  exact (p.near_rad.map_nhds (hf.continuous_deriv (by simp)).continuousAt).mul
    ((p.near_covX.prodMk h).map_nhds (continuous_fst.dotProduct continuous_snd).continuousAt)

lemma near_P_radial (i : Fin 4) :
    Near (𝓝 (deriv f p.rad * covX p.pole i)) ((d.radial f hf).P i p.x) := by
  simp only [Drum.P_radial]
  exact (p.near_rad.map_nhds (hf.continuous_deriv (by simp)).continuousAt).mul
    (p.near_covX.map_nhds (continuous_apply i).continuousAt)

lemma radial_zero (hp : p.rad ∉ tsupport f) : Ev (d.radial f hf p.x = 0) :=
  p.near_rad.ev (notMem_tsupport_iff_eventuallyEq.mp hp)

end Probe

/-- Test a.e. statement locally in the limiting variables. -/
theorem eventually_local {α X : Type*} {l : Filter α} [CountableInterFilter l]
    [TopologicalSpace X] [HereditarilyLindelofSpace X]
    {S : Set X} {r : α → X} {P : α → Prop}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᶠ p in l, r p ∈ U → P p) :
    ∀ᶠ p in l, r p ∈ S → P p := by
  choose U hU hP using h
  obtain ⟨t, c, sub⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have : ∀ᶠ p in l, ∀ i ∈ t, r p ∈ U i.val i.property → P p :=
    (eventually_countable_ball c).mpr fun _ _ => hP _ _
  refine this.mono fun p hp hS => ?_
  obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.mp (sub hS)
  exact hp i hi hu

lemma exists_radial_cutoff {I : Set ℝ} {x : ℝ} (hx : I ∈ 𝓝 x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ I ∧ f =ᶠ[𝓝 x] 1 := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let f : ContDiffBump x := ⟨_, _, half_pos hr, half_lt_self hr⟩
  exact ⟨f, f.contDiff, f.tsupport_eq.symm ▸ hs, f.eventuallyEq_one⟩

/-- Remove an auxiliary radial cutoff from a probe estimate on an open region. -/
theorem eventually_radial {z : Zone} {l : Filter (Probe z)} [CountableInterFilter l]
    {I : Set ℝ} {P : Probe z → Prop} (hI : IsOpen I)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ I →
      ∀ᶠ p in l, p.rad ∈ I → f p.rad = 1 → P p) :
    ∀ᶠ p in l, p.rad ∈ I → P p := by
  refine eventually_local fun x hx => ?_
  obtain ⟨f, hf, hs, e⟩ := exists_radial_cutoff (hI.mem_nhds hx)
  exact ⟨I ∩ {x | f x = 1}, inter_mem (hI.mem_nhds hx) e,
    (h f hf hs).mono fun _ hp he => hp he.1 he.2⟩

/-!
## Setting for compact high-energy improvement

One step of the order induction inside a bootstrap rung. Rather than working
with the connection fields directly, we take just an abstract tower F of
curvature jets, already time-weighted and normalized by the bootstrap size.
In the application F involves four towers of curvature jets, first taking
differences vs. instantaneous moving Kerr solutions, then taking the difference
of the two errors.

The drum is the spacetime domain, with `wallTiny` saying its outer boundary
stays away from all the compact regions of interest here. Geometric hypotheses
on the frame etc. and approximate vacuum identities for the tower will be
imposed only up to a prefix time and only on compact parts of space.
-/

namespace C

structure Scene where
  d : Drum
  wallTiny : d.tube.b d.top ≺ 1
  /-- One less than the number of differentiations of curvature. -/
  m : ℕ
  large : 999 ≤ m
  F : ∀ j, Jet d.zone (Tensor j)
  fr : FrameFields d.zone
  /-- Logarithmic derivative of time weight, covector in frame components. -/
  wt : Jet d.zone (V 4)
  /-- The two escape vector fields and time translation,
  in frame components. The escape fields are used only on
  the exterior (x bounded away from 0 and 1/2). -/
  X : Jet d.zone (V 4)
  Y : Jet d.zone (V 4)
  L : Jet d.zone (V 4)
  /-- Fields giving the strains of X, Y. -/
  A : Jet d.zone (V 4)
  B : Jet d.zone (V 4)
  α : Jet d.zone ℝ
  /-- L ≈ κinv [X,Y]. -/
  κinv : Jet d.zone ℝ
  /-- Scalars: Y ≈ f L; B ≈ b L. -/
  f : Jet d.zone ℝ
  b : Jet d.zone ℝ

/-- Top jet order. -/
abbrev Scene.n (s : Scene) : ℕ := s.m + 1

end C

/-! ## Walls avoid the compact exterior -/

section

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Drum.WallPt (d : Drum) [UIdx] (p : d.zone.Loc) : Prop :=
  x p.val = d.tube.a ∨ x p.val = d.tube.b (p.val 0)

/-- Exact vanishing at both walls. -/
def Jet.WallsZero (J : Jet d.zone E) : Prop :=
  Ev (∀ p : d.zone.Loc, d.WallPt p → J p = 0)

open MeasureTheory in
theorem Drum.Time.stokes_local (t : d.Time) (J : Jet d.zone (V 4)) (wall : J.WallsZero) :
    Ev (t.bulk.total J.div =
      t.slice.total (J.get 0) - (0 : d.Time).slice.total (J.get 0)) := by
  refine Ev.mono wall ?_
  intro idx hw
  have i : t.innerWall.total J.innerFlux = 0 := by
    unfold Test.total
    refine Eq.trans ?_ (integral_zero _ _ (μ := t.innerWall.m))
    refine integral_congr_ae (t.good.ae_innerWall.mono fun w hy => ?_)
    let p : d.zone.Loc := ⟨w, t.dom_sub hy.1⟩
    refine (J.innerFlux.out_val p).trans ?_
    rw [Jet.run_innerFlux, hw p (.inl hy.2), dotProduct_zero]
  have o : t.outerWall.total J.outerFlux = 0 := by
    unfold Test.total
    refine Eq.trans ?_ (integral_zero _ _ (μ := t.outerWall.m))
    refine integral_congr_ae (t.good.ae_outerWall.mono fun w hy => ?_)
    let p : d.zone.Loc := ⟨w, t.dom_sub hy.1⟩
    refine (J.outerFlux.out_val p).trans ?_
    rw [Jet.run_outerFlux, hw p (.inr hy.2), dotProduct_zero]
  rw [t.stokes, i, o, add_zero, add_zero]

namespace C.Scene

variable (s : Scene)

lemma outer_zero (p : Probe s.d.zone)
    (hp : Ev (x p.x.val = s.d.tube.b (p.x.val 0))) : p.rad = 0 := by
  have bd : x p.x.val ≲ s.d.tube.b s.d.top :=
    .of_le (.of_forall (s.d.good.x_pos p.x.property).le)
      (hp.mono fun h => h.trans_le (s.d.good.b_mono p.x.property.1.2))
  exact (not_lt.mp (mt p.rad_pos.mp (bd.trans_strict s.wallTiny))).antisymm p.rad_nonneg

lemma outer_rad (t : s.d.Time) : ∀ᶠ p in t.outerWall.probes, p.rad = 0 :=
  t.outerWall_mem.mono fun p h => s.outer_zero p (h.mono fun h => h.2)

lemma wall {J : Jet s.d.zone E}
    (h : ∀ p : Probe s.d.zone, p.rad ∉ Set.Ioo 0 (1/2) → Ev (J p.x = 0)) : J.WallsZero := by
  have : ∀ [UIdx], Nonempty s.d.zone.Loc := ⟨s.d.zone.loc 0⟩
  refine ev_forall'.mpr fun q => ev_imp.mpr fun hq => ?_
  let p : Probe s.d.zone := ⟨q, 1, .of_forall one_pos⟩
  refine h p fun he => ?_
  rcases ev_or.mp hq with inr | out
  · exact he.2.not_ge ((Near.const _).le p.near_rad (inr.mono fun e =>
      e.symm ▸ le_trans (by norm_num) s.d.good.inner.1))
  · exact he.1.ne' (s.outer_zero p out)

end C.Scene
end

/-!
## Cost predicates for the compact energy estimates

Pointwise predicates on probes in `Test.compact`.
At top order, in spacetime L² we have only degenerate control near trapping:
only the jets with a derivative slot contracted with X or Y.
-/

namespace C.Scene
section

variable (s : Scene)

/-- The error is negligible even paired against the top jet squared. -/
def Loss (p : Probe s.d.zone) (e : Hy ℝ) : Prop :=
  e * ‖s.F s.n p.x‖ ^ 2 ≺₀ p.A ^ 2

def Subtop (p : Probe s.d.zone) (β : Bool) : Prop :=
  ∀ j, j ≤ s.m → ‖s.F j p.x‖ ≲{β} p.A

def Full (p : Probe s.d.zone) (β : Bool) : Prop :=
  ‖s.F s.n p.x‖ ≲{β} p.A

structure Mixed (p : Probe s.d.zone) (β : Bool) : Prop where
  x : p.rad < 1/2 → ‖evalSlot (s.X p.x) (s.F s.n p.x)‖ ≲{β} p.A
  y : p.rad < 1/2 → ‖evalSlot (s.Y p.x) (s.F s.n p.x)‖ ≲{β} p.A

end

/-!
## The extra quantity in the first-exit detector

We detect the top-order frame curvature jets, using only the X/Y
contractions in the trapping region of the bulk. Use fixed radial cutoffs
here so all the costs can be detected together by one norm. The compact
proof uses bootstrap hypotheses of a slightly softer form.
-/

structure High (s : Scene) (a : Hy ℝ) (β : Bool) (t : s.d.Time) : Prop where
  outer : ∀ᶠ p in t.bulk.probes, Ev (1/8 ≤ x p.x.val ∧ x p.x.val ≤ 0.3) →
    ‖s.F s.n p.x‖ ≲{β} a * p.A
  inner : ∀ᶠ p in t.bulk.probes, Ev (0.4 ≤ x p.x.val) →
    ‖s.F s.n p.x‖ ≲{β} a * p.A
  escape : ∀ᶠ p in t.bulk.probes, Ev (0.3 ≤ x p.x.val ∧ x p.x.val ≤ 0.4) →
    ‖evalSlot (s.X p.x) (s.F s.n p.x)‖ ≲{β} a * p.A ∧
    ‖evalSlot (s.Y p.x) (s.F s.n p.x)‖ ≲{β} a * p.A
  flux : ∀ t' : s.d.Time, t' ≤ t → ∀ᶠ p in t'.slice.probes, Ev (1/8 ≤ x p.x.val) →
    ‖s.F s.n p.x‖ ≲{β} a * p.A

end C.Scene

/-!
## Slab control from the compact estimate

After the highest-order bulk gains, we also have tiny energy cost on
each slice with summability across slabs. At top order this is only
off trapping. Needed for the gauge estimates.
-/

namespace C

/-- Tiny slice energies through order m, with ℓ² summability over slabs.
Below order n this holds on the whole compact region; otherwise off trapping. -/
def Slabs {d : Drum} (F : ∀ j, Jet d.zone (Tensor j)) (t : d.Time) (m n : ℕ) : Prop :=
  Often fun k a => ∀ t' : d.Time, Ev (t'.val ∈ slab t.val k) →
    ∀ᶠ p in t'.slice.compact, ∀ j ≤ m, j < n ∨ p.rad ≠ 1/3 → ‖F j p.x‖ ≺₀ a * p.A

/-! ## Physical frame point functions -/

namespace Phy
open scoped SmoothBranching.PolyFamily

def theta (r : Raw) : Mat 4 4 :=
  r.I.Ω⁻¹ • r.cof

def frame (r : Raw) : Mat 4 4 :=
  (theta r)⁻¹

def gamma (r : Raw) : Frm LorAlg :=
  pconn r

def dens (r : Raw) : ℝ :=
  vol (theta r)

lemma theta_col (r : Raw) (i : Fin 4) :
    (theta r).col i = pcof r i := rfl

structure Reg (r : Raw) : Prop where
  det : r.cof.det ≠ 0
  omega : r.I.Ω ≠ 0

variable {r : Raw}

lemma Reg.theta_det (h : Reg r) : (theta r).det ≠ 0 := by
  rw [theta, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.omega)) h.det

lemma Reg.inv (h : Reg r) : theta r * frame r = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.theta_det)

lemma theta_cd (h : Reg r) : ContDiffAt ℝ ∞ theta r := by
  unfold theta
  poly_fam
  exact h.omega

lemma frame_cd (h : Reg r) : ContDiffAt ℝ ∞ frame r := by
  unfold frame theta
  poly_fam
  exact h.omega
  exact h.theta_det

lemma gamma_cd (h : Reg r) : ContDiffAt ℝ ∞ gamma r := by
  unfold gamma
  poly_fam
  exact h.omega

lemma vol_cd (A : Mat 4 4) (h : A.det ≠ 0) : ContDiffAt ℝ ∞ vol A := by
  have cd : ContDiffAt ℝ ∞ Matrix.det A := by poly_fam
  exact cd.abs h

lemma dens_cd (h : Reg r) : ContDiffAt ℝ ∞ dens r :=
  (vol_cd _ h.theta_det).comp r (theta_cd h)

lemma torsionFree [CartanAPI] {u : V 4 → Raw} {z : V 4} (h : RawVac u z)
    (ho : (u z).I.Ω ≠ 0) :
    TorsionFree (theta (u z)) (gamma (u z)) (fun i => pd i (theta ∘ u) z) := by
  have d : DifferentiableAt ℝ (theta ∘ u) z :=
    ((theta_cd ⟨h.det, ho⟩).differentiableAt (by simp)).comp z h.diff
  have col (i j) :
      (pd i (theta ∘ u) z).col j = pd i (fun y => pcof (u y) j) z := by
    let c : Mat 4 4 →L[ℝ] V 4 :=
      toCL (fun M => M.col j) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact (pd_clm_comp c d).symm
  refine (torsionFree_iff ..).mpr fun i j => ?_
  rw [col, col, theta_col, theta_col]
  exact CartanAPI.ptorsion h ho i j

lemma pweyl_cd (h : Reg r) : ContDiffAt ℝ ∞ pweyl r := by
  poly_fam
  exact h.det

def θLin (I : Tcr) : Frm TAlg →L[ℝ] Mat 4 4 :=
  (plin% (fun a : Frm TAlg => I.Ω⁻¹ • legsMat (legs a))).mk' _ |>.toContinuousLinearMap

def ΓLin (I : Tcr) : Frm TAlg →L[ℝ] Frm LorAlg :=
  (plin% (fun (a : Frm TAlg) i => (a i).γ - skew (I.Ω⁻¹ • (a i).e) I.n)).mk' _ |>.toContinuousLinearMap

lemma theta_eq (r : Raw) : theta r = θLin r.I r.A := rfl
lemma gamma_eq (r : Raw) : gamma r = ΓLin r.I r.A := rfl

lemma θLin_cd {I : Tcr} (h : I.Ω ≠ 0) : ContDiffAt ℝ ∞ θLin I := by
  have c : Continuous Tcr.Ω := by poly_fam
  apply ContDiffOn.contDiffAt _ (c.continuousAt.eventually_ne h)
  refine contDiffOn_clm_apply.mpr fun a r hr => ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ ∞ (fun I => theta (I,a,0)) r
  unfold theta
  poly_fam
  exact hr

lemma ΓLin_cd {I : Tcr} (h : I.Ω ≠ 0) : ContDiffAt ℝ ∞ ΓLin I := by
  have c : Continuous Tcr.Ω := by poly_fam
  apply ContDiffOn.contDiffAt _ (c.continuousAt.eventually_ne h)
  refine contDiffOn_clm_apply.mpr fun a r hr => ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ ∞ (fun I => gamma (I,a,0)) r
  unfold gamma
  poly_fam
  exact hr

end Phy

/-!
## Trapping commutants on the exact Kerr exterior

In our Cartesian compactified coordinates; arguments p parameter, z point.
Use on x ∈ (0,.9), ‖p‖ < 1/100, Δ > 0.
-/

namespace Geo
section

variable (p z : V 4)

/-- Boyer-Lindquist radius. -/
def r : ℝ := (x z)⁻¹

def R : ℝ := r z ^ 2 + Model.spinSq p
def sigma : ℝ := r z ^ 2 + Model.μ p z ^ 2
def Δ : ℝ := R p z - 2 * Model.mass p * r z
def root : ℝ := √(Δ p z)

/-- Exterior scalar changing sign at Schwarzschild trapping. -/
def f : ℝ := 2 * r z * Δ p z / (r z - Model.mass p) - R p z

def f' : ℝ := 2 * r z - 2 * Model.mass p * Δ p z / (r z - Model.mass p)^2

/-- Commutator coefficient [X,Y] = κL. -/
def κ : ℝ := root p z * f' p z

/-- Gradient coefficient ∇f = bX. -/
def b : ℝ := κ p z / sigma p z

def L : V 4 := e4 0

/-- Partial r in our slicing. -/
def Rv : V 4 := dpolar z 0 (-(x z ^ 2)) 0

/-- Axial field (scaled by spin magnitude). -/
def J : V 4 := dpolar z 0 0 (Model.v p z)

def P : V 4 := R p z • L + J p z

/-- Escape commutant in the spacelike radial direction. -/
def X : V 4 := root p z • Rv z - (Model.s p (x z) / root p z) • P p z

def Y : V 4 := f p z • L - J p z

/-- Deformation coefficient for X (conformal part). -/
def α : ℝ := r z * root p z / sigma p z

/-- Deformation coefficient for X (mixed with Y). -/
def A : V 4 := ((r z - Model.mass p) / (sigma p z * root p z ^ 3)) • P p z

/-- Deformation coefficient for Y (mixed with X). -/
def B : V 4 := b p z • L

end

/-! ## Physical frame fields for the stationary metric -/

section

/-- Working region of the stationary metric. -/
structure Here (p z : V 4) : Prop where
  hp : ‖p‖ < 1/100
  hx : 0 < x z
  hx' : x z < 9/10

/-- Working exterior. -/
structure Ext (p z : V 4) : Prop extends Here p z where
  pos : 0 < Δ p z

variable (p z : V 4)

def θ : Mat 4 4 := Phy.theta (Model.raw p z)
def e : Mat 4 4 := Phy.frame (Model.raw p z)
def Γ : Frm LorAlg := Phy.gamma (Model.raw p z)

def Li : V 4 := θ p z *ᵥ L
def Xi : V 4 := θ p z *ᵥ X p z
def Yi : V 4 := θ p z *ᵥ Y p z
def Ai : V 4 := θ p z *ᵥ A p z
def Bi : V 4 := θ p z *ᵥ B p z

def Tor : Prop := TorsionFree (θ p z) (Γ p z) (fun i => pd i (θ p) z)

/-- Physical covariant derivative of an internal vector. -/
def nabla (U : V 4 → V 4) : Frm (V 4) :=
  cov LorAlg.act (e p z) (Γ p z) (U z) (fun i => pd i U z)

end

/-!
## Interface for a redshift field

The strain positivity criterion is dual: test on any functional positive
on the future cone products. This keeps it independent of any particular
superenergy construction.
-/

/-- Ingoing null direction in advanced Eddington-Finkelstein coordinates
(near the Schwarzschild horizon), `-∂r` at fixed `v=t-x`. -/
def N (z : V 4) : V 4 := x z ^ 2 • L - Rv z

/-- Redshift field. -/
def Z (z : V 4) : V 4 := Real.exp (64 * r z) • (L + N z)

def Zi (z : V 4) : V 4 := θ 0 z *ᵥ Z z

/-- Strict positivity criterion for a strain. -/
def Strict (D : Frm (V 4)) : Prop :=
  ∀ q : Frm (V 4) →ₗ[ℝ] ℝ,
    (∀ a b, Causal a → Causal b → 0 ≤ q (symPart (rankOne a b))) →
    (∀ a, Timelike a → 0 < q (symPart (rankOne a a))) →
    0 < q (symPart D)

end Geo

/-!
## Approximate commutants

A vector field `Z` with ∇Z equal, modulo a Lorentz action, to a scalar
and a rank one. The residual in this identity will be treated as an error.

The vector field has frame components; the endomorphism ∇Z has the
derivative index first (covector).
-/

/-- Data for a deformation

∇Z = m + a I + P♭ ⊗ W

with m skew, modulo errors. -/
structure Commutant (z : Zone) where
  Z : Jet z (V 4)
  a : Jet z ℝ
  P : Jet z (V 4)
  W : Jet z (V 4)

namespace Commutant

variable {z : Zone} (c : Commutant z) (fr : FrameFields z)

def remainder : Jet z (Frm (V 4)) :=
  fr.cov lor c.Z - (c.a • Jet.const z e4 +
    ((Jet.const z (rankOne (E := V 4))).ap c.P).ap c.W)

def skew : Jet z LorAlg :=
  (Jet.const z skewPart).ap (c.remainder fr)

def error : Jet z (Frm (V 4)) :=
  (Jet.const z symPart).ap (c.remainder fr)

end Commutant

namespace Scene
section

variable (s : Scene)

def cX : Commutant s.d.zone := ⟨s.X, s.α, s.A, s.Y⟩
def cY : Commutant s.d.zone := ⟨s.Y, 0, s.B, s.X⟩
def cL : Commutant s.d.zone := ⟨s.L, 0, 0, 0⟩

/-- Naive commuted quantity, contracting the top jet. -/
def slot (Z : Jet s.d.zone (V 4)) : Jet s.d.zone (Tensor s.m) :=
  ((Jet.const _ evalSlot).ap Z).ap (s.F s.n)

/-- Corrected commuted quantity, using also the jet one order lower.
Its covariant derivative is isolated modulo good jets.

For a true Killing field this correction corresponds to Lie differentiation:
subtract the infinitesimal Lorentz action of the gradient. -/
def vField (c : Commutant s.d.zone) : Jet s.d.zone (Tensor s.m) :=
  s.slot c.Z - ((Jet.const _ (action s.m)).ap (c.skew s.fr)).ap (s.F s.m)

/-!
## Geometric hypotheses for compact energy estimates

At any compact point we need limits and derivative bounds (`GeoOK`).
On bulk probes we also need a loss condition for the weight derivative,
and for the errors in the deformation identities (`GeoLoss`).
-/

/-- Coordinate Lie bracket. -/
def bracket : Jet s.d.zone (V 4) :=
  Jet.D (s.fr.lower s.X) (s.fr.lower s.Y) - Jet.D (s.fr.lower s.Y) (s.fr.lower s.X)

/-- Limits and bounds. The trapping fields are used only in
the limiting Schwarzschild exterior. -/
structure GeoOK (p : Probe s.d.zone) : Prop where
  rad_pos : 0 < p.rad
  wt_bd : ‖s.wt p.x‖ ≲ 1
  θ_lim : Near (𝓝 (Geo.θ 0 p.pole)) (s.fr.θ p.x)
  e_lim : Near (𝓝 (Geo.e 0 p.pole)) (s.fr.e p.x)
  Γ_lim : Near (𝓝 (Geo.Γ 0 p.pole)) (s.fr.Γ p.x)
  dens_lim : Near (𝓝 (vol (Geo.θ 0 p.pole))) (s.fr.dens p.x)
  X_lim : p.rad < 1/2 → Near (𝓝 (Geo.Xi 0 p.pole)) (s.X p.x)
  Y_lim : p.rad < 1/2 → Near (𝓝 (Geo.Yi 0 p.pole)) (s.Y p.x)
  L_lim : p.rad < 1/2 → Near (𝓝 (Geo.Li 0 p.pole)) (s.L p.x)
  A_lim : p.rad < 1/2 → Near (𝓝 (Geo.Ai 0 p.pole)) (s.A p.x)
  B_lim : p.rad < 1/2 → Near (𝓝 (Geo.Bi 0 p.pole)) (s.B p.x)
  f_lim : p.rad < 1/2 → Near (𝓝 (Geo.f 0 p.pole)) (s.f p.x)
  b_lim : p.rad < 1/2 → Near (𝓝 (Geo.b 0 p.pole)) (s.b p.x)
  θ_cap : Jet.PCap p.x 3 false s.fr.θ 1
  e_cap : Jet.PCap p.x 3 false s.fr.e 1
  Γ_cap : Jet.PCap p.x 3 false s.fr.Γ 1
  dens_cap : Jet.PCap p.x 3 false s.fr.dens 1
  X_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.X 1
  Y_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.Y 1
  L_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.L 1
  A_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.A 1
  B_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.B 1
  α_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.α 1
  κinv_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.κinv 1
  f_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.f 1
  b_cap : p.rad < 1/2 → Jet.PCap p.x 3 false s.b 1

structure GeoLoss (p : Probe s.d.zone) : Prop where
  wt_loss : s.Loss p ‖s.wt p.x‖
  X_loss : p.rad < 1/2 → s.Loss p ‖s.cX.error s.fr p.x‖
  Y_loss : p.rad < 1/2 → s.Loss p ‖s.cY.error s.fr p.x‖
  L_loss : p.rad < 1/2 → s.Loss p ‖s.cL.error s.fr p.x‖
  grad_loss : p.rad < 1/2 → s.Loss p ‖s.fr.grad s.f p.x - s.b p.x • s.X p.x‖
  bracket_loss : p.rad < 1/2 → s.Loss p ‖s.κinv p.x • s.bracket p.x - s.fr.lower s.L p.x‖

lemma GeoOK.here {s : Scene} {p : Probe s.d.zone} (h : s.GeoOK p) :
    Geo.Here 0 p.pole :=
  ⟨by rw [norm_zero]; norm_num,
   p.x_pole.symm ▸ h.rad_pos,
   p.x_pole.symm ▸ p.rad_le.trans_lt (by norm_num)⟩

/-!
## Estimated vacuum identities for the tower

Through the top order, the tower approximately satisfies

* the covariant differentiation recurrence (including a weight term);
* the symbol condition, up to lower jets, with costs depending only on jets
  at least two orders below.

We quantify the latter using a projection that extracts an error of that size.
We need prices also for directional derivatives of the error; in particular,
our estimate for them still uses only lower jets and their derivatives *in
that direction*.
-/

def stepErr (j : ℕ) : Jet s.d.zone (Tensor (j+1)) :=
  s.fr.covJet (s.F j) - s.F (j+1) - ((Jet.const _ (prepend j)).ap s.wt).ap (s.F j)

def bad (j : ℕ) : Jet s.d.zone (Tensor (j+1)) :=
  (Jet.const _ (badProj j)).ap (s.F (j+1))

lemma sub_bad_mem (j : ℕ) [UIdx] (x : s.d.zone.Loc) :
    s.F (j+1) x - s.bad j x ∈ good j :=
  sub_badProj_mem _

structure JetsOK (p : Probe s.d.zone) : Prop where
  step {j : ℕ} : j ≤ s.n → ‖s.stepErr j p.x‖ ≺₀ p.A
  jac {j : ℕ} : j ≤ s.n → ‖(s.stepErr j).jac p.x‖ ≺₀ p.A
  bad {j : ℕ} {b : Bool} : j ≤ s.n →
    (∀ i < j, ‖s.F i p.x‖ ≲{b} p.A) → ‖s.bad j p.x‖ ≲{b} p.A
  D_bad {j : ℕ} {b : Bool} {Z : Jet s.d.zone (V 4)} :
    j ≤ s.n → ‖Z p.x‖ ≲ 1 →
    (∀ i < j, ‖s.F i p.x‖ ≲{b} p.A) →
    (∀ i < j, ‖Jet.D Z (s.F i) p.x‖ ≲{b} p.A) →
    ‖Jet.D Z (s.bad j) p.x‖ ≲{b} p.A

/-!
## Stages of the compact energy improvement

* `Start` combines geometric hypotheses, jet identities and cost hypotheses at a probe.
* After elliptic recovery we have `Ready`: top bounds everywhere off trapping; lower jets
  are tiny. The pointwise packages are `Bulk`, `Slice`.
* The exterior flux argument gives `Escape`.
* Elliptic recovery gives `Exterior`.
* Redshift gives `Vanish`, the full conclusion.
-/

structure Start (p : Probe s.d.zone) : Prop extends GeoOK s p, JetsOK s p where
  valid : s.fr.Valid
  tiny : Subtop s p true
  mixed : Mixed s p false

structure Bulk (p : Probe s.d.zone) : Prop extends Start s p, GeoLoss s p where
  off : p.rad ≠ 1/3 → Full s p false

structure Slice (p : Probe s.d.zone) : Prop extends Start s p where
  full : Full s p false

structure Ready (t : s.d.Time) : Prop where
  valid : s.fr.Valid
  geo (p : Probe s.d.zone) : 0 < p.rad → Ev (p.x.val 0 ≤ t.val) → GeoOK s p
  bulk : ∀ᶠ p in t.bulk.compact, Bulk s p
  init : ∀ᶠ p in (0 : s.d.Time).slice.compact, Slice s p ∧ Full s p true
  last : ∀ᶠ p in t.slice.compact, Slice s p

structure Escape (t : s.d.Time) : Prop where
  both : ∀ᶠ p in t.bulk.compact, Mixed s p true
  time : ∀ᶠ p in t.slice.compact,
    p.rad < 1/2 → ‖evalSlot (s.L p.x) (s.F s.n p.x)‖ ≺₀ p.A

structure Exterior (t : s.d.Time) : Prop extends Escape s t where
  off : ∀ᶠ p in t.bulk.compact, p.rad < 1/2 → p.rad ≠ 1/3 → Full s p true
  flux : ∀ᶠ p in t.slice.compact, p.rad < 1/2 → Full s p true

structure Vanish (t : s.d.Time) : Prop extends Ready s t where
  both : ∀ᶠ p in t.bulk.compact, Mixed s p true
  off : ∀ᶠ p in t.bulk.compact, p.rad ≠ 1/3 → Full s p true
  flux : ∀ᶠ p in t.slice.compact, Full s p true

end

/-! ## Directional form of the step estimate -/

open Jet

variable {s : Scene} {p : Probe s.d.zone}

lemma GeoOK.lower_bd (h : s.GeoOK p) {Z : Jet s.d.zone (V 4)}
    (hZ : ‖Z p.x‖ ≲ 1) :
    ‖s.fr.lower Z p.x‖ ≲ 1 :=
  Rel.norm_bilin (b := false) mvL (Rel.mul_unit h.e_cap.val hZ)

lemma GeoOK.cov_cap (h : s.GeoOK p)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : LorAlg →L[ℝ] E →L[ℝ] E) {f : Jet s.d.zone E}
    {k : ℕ} {b : Bool} {r : Hy ℝ} (hk : k ≤ 3)
    (hf : PCap p.x (k+1) b f r) :
    PCap p.x k b (s.fr.cov ρ f) r := by
  unfold FrameFields.cov
  exact (h.e_cap.mono hk).bilin_unit (changeFrm (E := E))
    ((Cap.pi hf.P).add ((h.Γ_cap.mono hk).bilin_unit (actFrm ρ)
      (hf.mono (Nat.le_succ k))))

private lemma direction_eq [UIdx] (Z : Jet s.d.zone (V 4)) (j : ℕ) (x : s.d.zone.Loc) :
    Jet.D (s.fr.lower Z) (s.F j) x - evalSlot (Z x) (s.F (j+1) x) =
      evalSlot (Z x) (s.stepErr j x + prepend j (s.wt x) (s.F j x)) -
      action j (evalFrm (s.fr.lower Z x) (s.fr.Γ x)) (s.F j x) := by
  have hc : evalSlot (Z x) (s.fr.covJet (s.F j) x) =
      Jet.D (s.fr.lower Z) (s.F j) x +
      action j (evalFrm (s.fr.lower Z x) (s.fr.Γ x)) (s.F j x) := by
    rw [evalSlot_apply]
    exact s.fr.eval_cov (action j) _ x (Z x)
  simp only [stepErr, run_sub, run_ap, run_const, sub_add_cancel, map_sub, hc]
  rw [add_sub_right_comm, add_sub_cancel_right]

lemma Start.direction (h : s.Start p) {Z : Jet s.d.zone (V 4)} {j : ℕ} {b : Bool}
    (hZ : ‖Z p.x‖ ≲ 1) (hj : j ≤ s.n) (hf : ‖s.F j p.x‖ ≲{b} p.A) :
    ‖Jet.D (s.fr.lower Z) (s.F j) p.x - evalSlot (Z p.x) (s.F (j+1) p.x)‖ ≲{b} p.A := by
  simp only [direction_eq]
  have he := Rel.norm_bilin evalFrm (Rel.mul_unit (h.lower_bd hZ) h.Γ_cap.val)
  exact Rel.norm_sub
    (Rel.norm_bilin _ (Rel.mul_unit hZ (Rel.norm_add (Rel.of_little (h.step hj))
      (Rel.norm_bilin _ (Rel.mul_unit h.wt_bd hf)))))
    (Rel.norm_bilin _ (Rel.mul_unit he hf))

end Scene

/-!
## Evaluating a tensor on frame vector fields

We test far-end flux errors against conormal potentials. This little
combinator is useful both for differential (jet conversion) and algebraic
(collar bound) estimates.
-/

/-- Fill all derivative slots; outermost is head of word. -/
def plug : (l : Word) → (Axis → V 4) → Tensor l.length →L[ℝ] Spin :=
  List.rec (fun _ => spin) (fun a _ f G => (f G).comp (evalSlot (G a)))

theorem plug_cons (G : Axis → V 4) (a : Axis) (l : Word) (u : Tensor (l.length + 1)) :
    plug (a :: l) G u = plug l G (evalSlot (G a) u) := rfl

theorem plug_smooth (l : Word) : ContDiff ℝ ∞ (plug l) := by
  induction l with
  | nil =>
    change ContDiff ℝ ∞ (fun _ : Axis → V 4 => spin)
    exact contDiff_const
  | cons a l ih =>
    change ContDiff ℝ ∞ (fun G => (plug l G).comp (evalSlot (G a)))
    exact ih.clm_comp (evalSlot.contDiff.comp (by apply contDiff_apply))

/-!
## Far input to the compact-region end flux argument

We need conormal bounds at top order with very generous weights. They
are supplied by a surrogate `r` per word, matching just the principal
part away from infinity, and having its own bound at
infinity. This is what gives a uniform total potential even as the
end collars exhaust infinity.
-/

def Scene.Rim (s : Scene) (μ : Test s.d.zone) : Prop :=
  ∀ l : Word, l.length = s.n →
    ∃ r : Jet s.d.zone Spin,
      ∀ᶠ p in μ.probes, (p.rad = 0 → ‖r p.x‖ ≲ p.A) ∧ (0 < p.rad →
          ‖x p.x.val ^ 11 •
            plug l (fun a => s.fr.θ p.x *ᵥ a.vec p.x.val) (s.F _ p.x) - r p.x‖ ≺₀ p.A)

end C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
