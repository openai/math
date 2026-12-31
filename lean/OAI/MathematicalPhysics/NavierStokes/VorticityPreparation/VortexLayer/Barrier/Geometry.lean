module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.BasicEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Chart.ThreadEquation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Parabolic
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.VectorCalculus.LieDerivative

/-!
# Pushing barriers from the label chart

Paper I: physical transport estimates in the unwinding regime. Two
barriers will be used: first a scalar exponential weight to bound tails
across strips, then a frame matrix adapted to the reference motion for
the sharp depth-weighted bound. Here are their derivative estimates,
including the essential cancellation in reference transport.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Barrier

open Set Filter
open scoped Topology ContDiff FastVector

open Chart (Thread)
open Parabolic
open scoped RealInnerProductSpace

local notation "J" => Icc (0 : ℝ) 1
local notation "D " => fderiv ℝ
local notation "End3" => Mat 3 3

/-!
## Weighting along the unwinding chart

For both covectors and two-forms (viewed as vectors since the drifts are
solenoidal), we use physical axes. Dynamics of frame matrices: the ambient
strain term will exactly cancel, and if we are on the chart and measure
covectors at weight `R²` (or more), vectors at weight `R` (or more),
the damping from unwinding is nonnegative.
-/

/-- The two kinds of transport. -/
inductive Form
  | cov
  | vec

namespace Form

/-- Matrix applied on pullback by a volume-preserving map.
(The argument is the differential.) -/
def pull : Form → End3 → End3
  | cov, L => transp L
  | vec, L => L.inverse

/-- Infinitesimal action. -/
def act : Form → End3 →L[ℝ] End3
  | cov => transpCLM ℝ
  | vec => -ContinuousLinearMap.id ℝ _

variable (k : Form)

lemma norm_act (A : End3) : ‖k.act A‖ = ‖A‖ := by
  cases k
  · exact norm_transp _
  · exact norm_neg _

theorem diff_pull {t : ℝ} {I : Set ℝ} {L : ℝ → End3} {A C : End3}
    (hu : (L t).IsInvertible) (h : Thread I t A C L) :
    Thread I t (-k.act C) (-k.act A) (fun s => k.pull (L s)) := by
  cases k
  · exact h.transpose
  · change Thread _ _ (- -C) (- -A) _
    rw [neg_neg, neg_neg]
    exact h.inverse hu

/-- Exponent required for nonnegative damping. -/
def threshold : Form → ℝ
  | cov => 2
  | vec => 1

/-- Damping rate on weighted components. -/
def damp (q γ : ℝ) : End3 :=
  (γ * q) • (1 : End3) + k.act (γ • vertScale (-2))

theorem inner_damp_nonneg {q γ : ℝ} (hq : k.threshold ≤ q) (hγ : 0 ≤ γ) (x : R3) :
    0 ≤ ⟪x, k.damp q γ x⟫ := by
  have hd : ⟪x, vertScale (-2) x⟫ = ‖hor x‖ ^ 2 - 2 * x 2 ^ 2 := by
    rw [vertScale_apply, ← dot_eq_inner]
    nth_rw 1 [← put_hor x]
    rw [dot_put, dot_eq_inner, real_inner_self_eq_norm_sq]
    ring
  suffices h : 0 ≤ q * ‖x‖ ^ 2 + ⟪x, k.act (vertScale (-2)) x⟫ by
    rw [damp, map_smul, add_apply, smul_apply, smul_apply,
      one_apply_eq_self, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right, mul_assoc, ← mul_add]
    exact mul_nonneg hγ h
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) le_rfl)
  rw [← norm_hor_add]
  cases k
  · change 0 ≤ 2 * _ + ⟪x, transp _ x⟫
    rw [real_inner_comm, ← dot_eq_inner, dot_transp, dot_eq_inner, hd]
    linarith only [sq_nonneg ‖hor x‖]
  · change 0 ≤ 1 * _ + ⟪x, -(vertScale (-2) x)⟫
    rw [inner_neg_right, hd]
    linarith only [sq_nonneg (x 2)]

lemma diff_weight (p : Param) (t q : ℝ) :
    HasDerivAt (fun s => p.R s ^ q) (-(p.gamma * q) * p.R t ^ q) t := by
  have h : Chart.Scaling Set.univ t (-p.gamma) p.R := (p.hasDerivAt_R t).hasDerivWithinAt
  rw [← hasDerivWithinAt_univ, ← neg_mul]
  exact h.power q (p.R_pos t).ne'

/-- Along a fixed label, the frame multiplier differentiates into the
ambient strain term and damping. -/
theorem hasDerivWithinAt_basis {c : Chart} {p : Param} (hr : c.R = p.R)
    {t : ℝ} {I : Set ℝ} {x : R3} {A : End3}
    (hu : (c.L t x).IsInvertible)
    (h : HasDerivWithinAt (fun s => fderiv ℝ (c.F s) x)
      (A * fderiv ℝ (c.F t) x) I t)
    (q : ℝ) :
    let B s := p.R s ^ q • k.pull (c.L s x)
    HasDerivWithinAt B (B t * k.act A - k.damp q p.gamma * B t) I t := by
  have m : Thread I t A (p.gamma • vertScale (-2)) (fun u => c.L u x) :=
    (Thread.from_zero h).mul (c.thread_ax (by rw [hr]; exact (p.R_pos t).ne')
      (by rw [hr]; exact p.hasDerivAt_R t))
  have w : Chart.Scaling I t (-(p.gamma * q)) (fun u => p.R u ^ q) :=
    (diff_weight p t q).hasDerivWithinAt
  have f := (k.diff_pull hu m).weight w
  rw [Thread, neg_smul, ← neg_add_rev, neg_mul, mul_neg, neg_sub_neg] at f
  exact f

end Form

/-! ## Transport formulation -/

/-- Unified formulation of impulse/vorticity transport. -/
def Transport (k : Form) (ν : ℝ) (v F u : Field) (a b : ℝ) : Prop :=
  ∀ t ∈ Ico a b, ∀ x, TransportAt ν (v t x) t x u (F t x - k.act (D (v t) x) (u t x))

variable {ν a b : ℝ} {v F u : Field}

private lemma via_trEq {B} {k : Form} (h : TransportEquation B (fun _ => ν) v F u (Icc a b))
    (he : ∀ t ∈ Icc a b, ∀ x,
      B (v t) (u t) x = advect (v t) (u t) x + k.act (D (v t) x) (u t x)) :
    Transport k ν v F u a b := by
  intro t ht x
  refine ((h x).right ht).congr_deriv ?_
  dsimp only
  rw [he t (Ico_subset_Icc_self ht), advect_eq_fderiv, ← sub_sub, sub_add_eq_add_sub,
    add_sub_assoc]

/-- `Impulses` as covector transport. -/
theorem transport_cov (h : Impulses (fun _ => ν) v F u (Icc a b)) :
    Transport .cov ν v F u a b := by
  refine via_trEq h.trEq (fun _ _ _ => ?_)
  rw [lieOne, jacobian_eq_fderiv]; rfl

/-- `VorticityEquation` under a solenoidal drift as vector transport. -/
theorem transport_vec (h : VorticityEquation (fun _ => ν) v F u (Icc a b))
    (hd : ∀ t ∈ Icc a b, coordDivergence (v t) = 0) :
    Transport .vec ν v F u a b := by
  refine via_trEq h.trEq (fun t ht x => ?_)
  rw [lieTwo_of_coordDivergence_zero (congrFun (hd t ht) x), lieBracket, advect_eq_fderiv _ (v t),
    sub_eq_add_neg]
  rfl

/-! ## Pointwise barrier test -/

/-- The inner product test for `frame_max` follows if the forcing,
drift derivative error and frame transport error are each small compared
with the weighted magnitude. `B` is the weighting matrix,
`A` is the derivative of reference velocity, `V` that of actual drift;
`E` is frame transport error from drift and diffusion. -/
theorem Form.frame_test (k : Form) {q γ : ℝ} (hq : k.threshold ≤ q) (hγ : 0 ≤ γ)
    (B A V E : End3) (u f : R3)
    (hf : ‖B‖ * ‖f‖ ≤ ‖B u‖)
    (hv : ‖B‖ * (‖V - A‖ * ‖u‖) ≤ ‖B u‖)
    (he : ‖E‖ * ‖u‖ ≤ ‖B u‖) :
    ⟪B u, (B * k.act A - k.damp q γ * B + E) u + B (f - k.act V u)⟫ ≤
      3 * ‖B u‖ ^ 2 := by
  have hr : (B * k.act A - k.damp q γ * B + E) u + B (f - k.act V u) =
      (B f - B (k.act (V - A) u) + E u) - k.damp q γ (B u) := by
    rw [map_sub, map_sub, sub_apply, map_sub, add_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]
    abel
  rw [hr, inner_sub_right]
  refine (sub_le_self _ (k.inner_damp_nonneg hq hγ _)).trans ?_
  rw [mul_comm 3, sq, mul_assoc, mul_comm ‖B u‖ 3]
  refine (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [show (3 : ℝ) = 2 + 1 by norm_num, add_mul, two_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((B.le_opNorm _).trans hf) ?_)) ((E.le_opNorm _).trans he))
  rw [← k.norm_act (V - A)] at hv
  exact (B.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    ((k.act _).le_opNorm u) (norm_nonneg B)).trans hv)

/-! ## Push the weights -/

variable {p : Param} {s : Schedule} {M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strip in physical space. -/
def core (p : Param) (s : Schedule) (t w : ℝ) : Set R3 :=
  s.c.inside s.L t (p.strip w)

theorem core_mono (p : Param) (s : Schedule) (t : ℝ) {a b : ℝ} (h : a ≤ b) :
    core p s t a ⊆ core p s t b := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x, p.strip_mono h hx, hxy⟩

/-- Derivative bounds needed for barrier transport. -/
structure Size (f : R3 → E) (x : R3) (a r : ℝ) : Prop where
  val : ‖f x‖ ≤ a
  der : ‖D f x‖ ≤ a * r
  lap : ‖coordLaplacian f x‖ ≤ a * r ^ 2

theorem Size.pd {f : R3 → E} {x : R3} {a r : ℝ} (h : Size f x a r) (i : Fin 3) :
    ‖partialDeriv i f x‖ ≤ a * r := by
  refine ((D f x).le_opNorm _).trans ?_
  rw [norm_unitVec, mul_one]
  exact h.der

/-- Material derivative along the reference velocity. -/
def Ref (s : Schedule) (f : ℝ → R3 → E) (t : ℝ) (y : R3) (a : E) : Prop :=
  HasDerivWithinAt (fun u => f u y) (a - D (f t) y (s.H t y)) J t

/-- Transport a time-dependent label function into physical space. -/
def push (s : Schedule) (g : ℝ → R3 → E) (t : ℝ) := s.c.push s.L t (g t)

/-- Common hypotheses for label data. -/
structure Segment (p : Param) (s : Schedule) (g : ℝ → R3 → E) (w : ℝ) : Prop where
  ok : s.Good p
  width : w < 100
  reg : SpatialContDiffOn ∞ g (J ×ˢ s.c.dom)
  desc : ∀ t ∈ J, s.c.Descends (g t)
  supp : ∀ t ∈ J, s.c.Supported (p.strip w) (g t)

namespace Segment

variable {w : ℝ} {g : ℝ → R3 → E} (hg : Segment p s g w)
variable {t : ℝ} {x y : R3}

include hg

private theorem cx : SpatialContDiffOn ∞ (push s g) (J ×ˢ univ) :=
  hg.ok.fits.cx_push (hg.ok.interior hg.width) le_rfl hg.reg hg.desc hg.supp

private theorem at_label (ht : t ∈ J) (hl : s.c.LabelAt s.L t y x) :
    push s g t y = g t x :=
  hg.ok.fits.push_labelAt ht (hg.desc t ht) hl

private theorem motion (ht : t ∈ J) (hl : s.c.LabelAt s.L t y x)
    {a : E} (ha : HasDerivWithinAt (fun u => g u x) a J t) :
    Ref s (push s g) t y a := by
  rcases hl with ⟨hx, k, rfl⟩
  unfold Ref
  rw [(hg.ok.H_reg.per t ht).perShift]
  have hm := (hg.ok.motion t ht x hx).add_const (perShift s.L k)
  refine ((hg.cx.of_le (by simp)).chain_iff ht univ_mem self_mem_nhdsWithin hm _).mp ?_
  rw [sub_add_cancel]
  exact ha.congr_of_mem (fun u hu => hg.at_label hu ⟨hx, k, rfl⟩) ht

private theorem motion_far (ht : t ∈ J) (hy : y ∉ core p s t w) :
    Ref s (push s g) t y 0 := by
  have h := hg.ok.interior hg.width
  unfold Ref push
  rw [(hg.ok.fits.push_outside_space h (hg.supp t ht) ht hy).fderiv_eq,
    fderiv_zero, Pi.zero_apply, zero_apply, sub_zero]
  exact (hasDerivWithinAt_const t J (0 : E)).congr_of_eventuallyEq_of_mem
    (hg.ok.fits.push_outside_time h hg.supp ht hy) ht

private theorem size [Rich p M] (ht : t ∈ J) {A : ℝ} (hA : 0 ≤ A)
    (hjet : ∀ x ∈ s.c.dom, JetBoundAt 2 2 ((p.G * p.R t)⁻¹)
      (fun z => g t (x + s.c.ax t z)) 0 (p.G ^ 50 * A)) (y : R3) :
    Size (push s g t) y (M * A) (p.R t) := by
  have hp := p.range ht
  let r := (p.G * p.R t)⁻¹ / (800 * p.geom ^ 11)
  have hj : JetBoundAt 2 2 r (push s g t) y (p.G ^ 50 * A) := by
    by_cases hy : y ∈ core p s t w
    · obtain ⟨x, -, hl⟩ := hy
      exact hg.ok.fits.jet_push hg.ok.chart ht (hg.desc t ht) hl le_rfl
        (by pay [hp]) (by pay [hp]) (hjet x hl.1)
    · exact (JetBoundAt.zero.weaken (by positivity)).congr
        (hg.ok.fits.push_outside_space (hg.ok.interior hg.width) (hg.supp t ht) ht hy)
  have hr : 0 < r := by unfold r; pay [hp]
  refine ⟨hj.norm_le.trans (by pay [hp, hA]),
    (hj.fderiv (k := 1) hr).norm_le.trans ?_, (hj.coordLaplacian (k := 0) hr).norm_le.trans ?_⟩
  · norm_num
    unfold r
    pay [hp, hA]
  · unfold lapCost pdCost
    norm_num
    unfold r
    pay [hp, hA]

end Segment

/-! ## Fence -/

/-- Scalar fence. We will exponentiate this nonpositive function: in
the interior this charges the least possible weight, and outside the
larger strip it charges full weight. -/
structure Fence (p : Param) (s : Schedule) (M w h : ℝ) (φ : ℝ → R3 → ℝ) : Prop where
  cx : SpatialContDiffOn 2 φ (J ×ˢ univ)
  size : ∀ t ∈ J, ∀ y, Size (φ t) y M (p.R t)
  nonpos : ∀ t ∈ J, ∀ y, φ t y ≤ 0
  inner : ∀ t ∈ J, ∀ y ∈ core p s t w, φ t y = -h
  outer : ∀ t ∈ J, ∀ y, y ∉ core p s t (w + 1) → φ t y = 0
  ref : ∀ t ∈ J, ∀ y, Ref s φ t y 0

variable [rich : Rich p M] {t : ℝ} {x y : R3}

include rich in
private theorem jet_cut (hs : s.Good p) {w : ℝ} (hw : 0 ≤ w) (ht : t ∈ J) :
    JetBoundAt 2 2 ((p.G * p.R t)⁻¹) (fun z => p.cut w (w + 1) (x + s.c.ax t z)) 0 36 :=
  (hs.jet_cut_ax hw le_rfl ht 2 x).mono le_rfl le_rfl (by pay [p.range ht])

theorem fence (hs : s.Good p) {w h : ℝ} (hw : 0 ≤ w) (hw' : w + 1 < 100)
    (hh : 0 ≤ h) (hh' : h ≤ p.G ^ 30) :
    ∃ φ, Fence p s M w h φ := by
  have hw1 : w < w + 1 := lt_add_one w
  let g (_ : ℝ) x := -h • p.cut w (w + 1) x
  have hg : Segment p s g (w + 1) := by
    refine ⟨hs, hw', cxOn_space (fun _ _ _ => ?_),
      fun _ _ => (p.cut_descends ..).post _, fun _ _ _ _ hx => ?_⟩
    · exact ((contDiff_const (c := -h)).smul (p.contDiff_cut ..)).contDiffAt
    · dsimp only [g]
      rw [p.cut_zero hw hw1 hx, smul_zero]
  have ho t (ht : t ∈ J) y (hy : y ∉ core p s t (w + 1)) : push s g t y = 0 :=
    Chart.push_zero (hg.supp t ht) hy
  refine ⟨push s g, hg.cx.of_le (by decide), ?_, ?_, ?_, ho, ?_⟩
  · intro t ht y
    rw [← mul_one M]
    refine hg.size ht zero_le_one (fun x _ => ((jet_cut hs hw ht).const_smul _).weaken ?_) y
    rw [norm_neg, Real.norm_of_nonneg hh]
    pay [hh']
  · intro t ht y
    by_cases hy : y ∈ core p s t (w + 1)
    · obtain ⟨x, -, hl⟩ := hy
      rw [hg.at_label ht hl]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (p.cut_nonneg ..)
    · exact (ho t ht y hy).le
  · rintro t ht y ⟨x, hx, hl⟩
    rw [hg.at_label ht hl]
    dsimp only [g]
    rw [p.cut_one hw1 hx, smul_eq_mul, mul_one]
  · intro t ht y
    by_cases hy : y ∈ core p s t (w + 1)
    · obtain ⟨x, -, hl⟩ := hy
      exact hg.motion ht hl (hasDerivWithinAt_const ..)
    · exact hg.motion_far ht hy

/-! ## Matrix weight -/

/-- Depth and moving-frame matrix. We only need dynamics and nondegeneracy
on the central region. -/
structure Basis (p : Param) (s : Schedule) (M : ℝ) (k : Form) (q : ℝ)
    (B : ℝ → R3 → End3) : Prop where
  cx : SpatialContDiffOn 2 B (J ×ˢ univ)
  size : ∀ t ∈ J, ∀ y, Size (B t) y (M * p.R t ^ q) (p.R t)
  invert : ∀ t ∈ J, ∀ y ∈ core p s t 80, ∀ z,
    p.R t ^ q * ‖z‖ ≤ M * ‖B t y z‖
  ref : ∀ t ∈ J, ∀ y ∈ core p s t 80,
    Ref s B t y (B t y * k.act (D (s.H t) y) - k.damp q p.gamma * B t y)

variable (k : Form)

private theorem cx_pull (hs : s.Good p) :
    SpatialContDiffOn ∞ (fun t x => k.pull (s.c.L t x)) (J ×ˢ s.c.dom) := by
  cases k with
  | cov => exact hs.chart.cx_L.postcomp (transpCLM ℝ) (transpCLM ℝ).contDiff
  | vec => exact hs.chart.cx_inverse_L

include rich

private theorem jet_pull (hs : s.Good p) (ht : t ∈ J) (hx : x ∈ s.c.dom) :
    JetBoundAt 2 2 ((p.G * p.R t)⁻¹)
      (fun z => k.pull (s.c.L t (x + s.c.ax t z))) 0 p.G := by
  apply JetBoundAt.mono (r := (4 * p.geom)⁻¹) _ le_rfl le_rfl (by pay [p.range ht])
  cases k with
  | cov =>
    exact JetBoundAt.map_of_le_one (transpCLM ℝ) norm_transpCLM_le
      ((hs.chart.jet_L ht hx _).weaken (by pay []))
  | vec => exact (hs.chart.jet_inverse_L ht hx _).weaken (by pay [])

private theorem pull_lower (hs : s.Good p) (ht : t ∈ J) (hx : x ∈ s.c.dom) (z : R3) :
    ‖z‖ ≤ M * ‖k.pull (s.c.L t x) z‖ := by
  have aux (T : End3) (ht : ‖T‖ ≤ M) (he : T * k.pull (s.c.L t x) = 1) :
      ‖z‖ ≤ M * ‖k.pull (s.c.L t x) z‖ := by
    simpa only [← mul_apply_eq_comp, he, one_apply_eq_self] using
      T.le_of_opNorm_le ht (k.pull (s.c.L t x) z)
  have he : s.c.L t x * (s.c.L t x).inverse = 1 :=
    (hs.chart.inv_L ht hx).self_comp_inverse
  cases k with
  | cov =>
    refine aux (transp (s.c.L t x).inverse) ?_ ?_
    · rw [norm_transp]
      pay [p.cash, hs.chart.norm_inverse_L ht hx]
    · rw [Form.pull, ← transp_mul, he, transp_one]
  | vec =>
    exact aux _ ((hs.chart.norm_L ht hx).trans (by pay [p.cash])) he

theorem basis (hs : s.Good p) (k : Form) (q : ℝ) :
    ∃ B, Basis p s M k q B := by
  let g t x := p.R t ^ q • p.cut 80 (80 + 1) x • k.pull (s.c.L t x)
  have h0 : (0 : ℝ) ≤ 80 := by norm_num
  have hq t := (Real.rpow_pos_of_pos (p.R_pos t) q).le
  have hg : Segment p s g (80 + 1) := by
    refine ⟨hs, by norm_num, ?_, ?_, ?_⟩
    · have hc : Continuous (fun t => p.R t ^ q) :=
        continuous_iff_continuousAt.mpr fun t => (Form.diff_weight p t q).continuousAt
      exact (cxOn_param (hc.comp continuous_fst).continuousOn).smul
        ((cxOn_space fun _ _ _ => (p.contDiff_cut ..).contDiffAt).smul (cx_pull k hs))
    · intro t ht x y hx hy hr
      dsimp only [g]
      rw [p.cut_descends _ _ _ hx hy hr, hs.chart.descends_L ht hx hy hr]
    · intro t _ x _ hx
      dsimp only [g]
      rw [p.cut_zero h0 (lt_add_one _) hx, zero_smul, smul_zero]
  have ge {x} (hx : x ∈ p.strip 80) t : g t x = p.R t ^ q • k.pull (s.c.L t x) := by
    dsimp only [g]
    rw [p.cut_one (lt_add_one _) hx, one_smul]
  refine ⟨push s g, hg.cx.of_le (by decide), ?_, ?_, ?_⟩
  · intro t ht
    refine hg.size ht (hq t) (fun x hx =>
      (((jet_cut hs h0 ht).smul (jet_pull k hs ht hx)).const_smul _).weaken ?_)
    rw [Real.norm_of_nonneg (hq t)]
    pay [hq t]
  · rintro t ht y ⟨x, hx, hl⟩ z
    rw [hg.at_label ht hl, ge hx, smul_apply, norm_smul, Real.norm_of_nonneg (hq t)]
    pay [hq t, rich.M_one, pull_lower k hs ht hl.1 z]
  · rintro t ht y ⟨x, hx, hl⟩
    apply hg.motion ht hl
    rw [hg.at_label ht hl]
    simp only [ge hx]
    rcases hl with ⟨hd, w, rfl⟩
    rw [(hs.H_reg.per t ht).fderiv.perShift]
    refine k.hasDerivWithinAt_basis hs.depth ?_ (hs.DF ht hd) q
    exact hs.chart.inv_L ht hd

end VorticityPreparation.VortexLayer.Barrier

end

end OAI.MathematicalPhysics.NavierStokes
