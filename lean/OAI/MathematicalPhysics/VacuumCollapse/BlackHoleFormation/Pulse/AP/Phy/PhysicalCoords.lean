module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalPoincare
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnAlgebra

/-!
# AP coordinates and metric

Cartesian coordinates of the physical and conformal metrics, in AP gauge.
See Defs for the formulas.

* `event` map from spin frames; `vrow` converts Cartesian vectors to the
  AP dyad convention.
* `Patch` and `sec`: local analytic sections (lifts of `event`), adapted to
  polar coordinates; used throughout the physical interpretation.
* `cofr`: matrix converting to orthonormal frame components. Lorentz
  signature when `State.Good`, and a converse nondegeneracy lemma.
* Dual quadratic form by lowering the index; metric descent via a patch;
  orientation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped CR VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Vector coordinates and local sections
-/

section Coords

open _root_.Filter Kerr
open scoped Topology

variable {p : Pt} {z : V 4}

lemma x_event (hu : p.u ≠ 0) (hw : p.w < 2) : x (event p) = p.w :=
  x_polar _ hw (rad_n hu)

lemma ang_event (hu : p.u ≠ 0) (hw : p.w < 2) : ang (event p) = n p.u :=
  ang_polar _ hw (rad_n hu)

lemma x_event_lt (hu : p.u ≠ 0) (hw : p.w < 2) : x (event p) < 2 := by rwa [x_event hu hw]

lemma event_turn {c : ℂ} (hc : c ≠ 0) : event (p.turn c) = event p :=
  congrArg (polar p.v p.w) (n_smul hc _)

lemma cd_event {k : ℕ∞ω} (hu : p.u ≠ 0) : ContDiffAt ℝ k event p :=
  contDiffAt_polar contDiffAt_fst.fst contDiffAt_fst.snd ((contDiffAt_n hu).comp p contDiffAt_snd)

lemma liftPt_spec (hz : x z < 2) : (liftPt z).u ≠ 0 ∧ n (liftPt z).u = ang z :=
  have h := x_lt_iff.mp hz
  Classical.epsilon_spec (show ∃ u, u ≠ 0 ∧ n u = ang z from
    ⟨_, spinor_ne_zero h, n_spinor h⟩)

lemma liftPt_ne (hz : x z < 2) : (liftPt z).u ≠ 0 := (liftPt_spec hz).1

lemma event_liftPt (hz : x z < 2) : event (liftPt z) = z :=
  (congrArg (polar _ _) (liftPt_spec hz).2).trans (polar_repr _)

lemma liftPt_event (hu : p.u ≠ 0) (hw : p.w < 2) :
    ∃ c, c ≠ 0 ∧ liftPt (event p) = p.turn c := by
  have h := liftPt_spec (x_event_lt hu hw)
  obtain ⟨c, hc, he⟩ := (n_eq_iff hu h.1).mp (h.2.trans (ang_event hu hw))
  exact ⟨c, hc, Prod.ext (Prod.ext rfl (x_event hu hw)) he⟩

lemma depthVec_eq (z : V 4) : depthVec z = dpolar z 0 1 0 := by
  rw [dpolar, smul_zero, one_smul, zero_sub, depthVec]

lemma fderiv_x_depthVec (hz : x z < 2) : fderiv ℝ x z (depthVec z) = 1 := by
  rw [depthVec_eq, fderiv_x_dpolar hz (dotProduct_zero _)]

lemma fderiv_ang_depthVec (hz : x z < 2) : fderiv ℝ ang z (depthVec z) = 0 := by
  rw [depthVec_eq, fderiv_ang_dpolar hz (dotProduct_zero _)]

lemma cd_depthVec {k : ℕ∞ω} (hz : x z < 2) : ContDiffAt ℝ k depthVec z :=
  contDiffAt_const.tx (contDiffAt_ang hz).neg

lemma fderiv_event (hu : p.u ≠ 0) (hw : p.w < 2) (d : Pt) :
    fderiv ℝ event p d = dpolar (event p) d.v d.w (fderiv ℝ n p.u d.u) := by
  rw [dpolar, ang_event hu hw, x_event hu hw,
    sub_eq_add_neg ((2 - p.w) • _), ← neg_smul]
  have hn := (differentiableAt_n hu).hasFDerivAt.comp p hasFDerivAt_snd
  have h := (txCLE 3).hasFDerivAt.comp p (hasFDerivAt_fst.fst.prodMk
    ((hasFDerivAt_fst.snd.const_sub (2 : ℝ)).smul hn))
  exact DFunLike.congr_fun h.fderiv d

lemma fderiv_event_dw (hu : p.u ≠ 0) (hw : p.w < 2) :
    fderiv ℝ event p dw = depthVec (event p) := by
  rw [fderiv_event hu hw, show dw.u = 0 from rfl, map_zero, depthVec_eq]; rfl

lemma dyad_linear (u : Q) : IsLinearMap ℝ (dyad u) :=
  ⟨dyad_add _, dyad_smul _⟩

lemma vrow_polar (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    let b := dyad p.u (fderiv ℝ ang (event p) ξ)
    vrow p ξ = quad (ξ 0 : ℂ) b (conj b) (fderiv ℝ x (event p) ξ) := by
  have h := x_event_lt hu hw
  dsimp only
  rw [fderiv_ang h, fderiv_x h, ang_event hu hw, x_event hu hw,
    dyad_smul, (dyad_linear _).map_sub, dyad_smul, dyad_n hu, smul_zero, sub_zero,
    Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul, Complex.ofReal_neg]
  rfl

lemma rc_vrow (p : Pt) (ξ : V 4) : rc (vrow p ξ) = vrow p ξ := by
  unfold vrow
  dsimp only
  generalize dyad p.u (sp ξ) / _ = z
  apring

lemma vrow_depthVec (hu : p.u ≠ 0) (hw : p.w < 2) :
    vrow p (depthVec (event p)) = X := by
  have h := x_event_lt hu hw
  rw [vrow_polar hu hw, fderiv_x_depthVec h, fderiv_ang_depthVec h,
    (dyad_linear _).map_zero, map_zero]
  rfl

lemma vrow_fderiv_event (hu : p.u ≠ 0) (hw : p.w < 2) (d : Pt) :
    vrow p (fderiv ℝ event p d) = Bundle.line p d := by
  have h := x_event_lt hu hw
  have h' : ang (event p) ⬝ᵥ fderiv ℝ n p.u d.u = 0 := by
    rw [ang_event hu hw, n_dot_fderiv_n hu]
  rw [vrow_polar hu hw, fderiv_event hu hw, fderiv_ang_dpolar h h', fderiv_x_dpolar h h',
    dyad_fderiv_n hu]
  rfl

lemma vrow_linear (p : Pt) : IsLinearMap ℝ (vrow p) := by
  unfold vrow
  constructor
  · intro u v; dsimp only
    rw [sp_add, dyad_add, add_div, dotProduct_add]
    generalize dyad p.u (sp u) / _ = a
    generalize dyad p.u (sp v) / _ = b
    apring
  · intro r u; dsimp only
    rw [sp_smul, dyad_smul, smul_div_assoc, dotProduct_smul]
    generalize dyad p.u (sp u) / _ = a
    apring

lemma dyad_ext {u : Q} (hu : u ≠ 0) {a b : V 3}
    (h : dyad u a = dyad u b) (hn : n u ⬝ᵥ a = n u ⬝ᵥ b) : a = b := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  have hm := dyad_metric hu (a - b) (a - b)
  rw [(dyad_linear _).map_sub, dotProduct_sub (n u), h, hn,
    sub_self, sub_self, zero_mul, mul_zero, add_zero,
    Complex.ofReal_zero, zero_mul, sub_zero] at hm
  exact Complex.ofReal_eq_zero.mp hm.symm

lemma vrow_inj (hu : p.u ≠ 0) (hw : p.w < 2) : Function.Injective (vrow p) := by
  intro ξ η h
  rw [vrow_polar hu hw, vrow_polar hu hw] at h
  have ht := x_event_lt hu hw
  apply polar_ext ht (Complex.ofReal_inj.mp (congrFun h 0)) (Complex.ofReal_inj.mp (congrFun h 3))
  apply dyad_ext hu (congrFun h 1)
  rw [← ang_event hu hw, ang_dot_fderiv ht, ang_dot_fderiv ht]

lemma row_ext (hu : p.u ≠ 0) (hw : p.w < 2) {r t : Row}
    (h : ∀ ξ, pair r (vrow p ξ) = pair t (vrow p ξ)) : r = t :=
  Bundle.row_ext hu fun d => by rw [← vrow_fderiv_event hu hw, h]

/-! ### Local transverse sections -/

/-- Local section: the spin variable depends only on angle. -/
def sec (f : V 3 → Q) (z : V 4) : Pt := ((z 0, x z), f (ang z))

variable {f : V 3 → Q}

/-- Admissibility: f is a local analytic lift from angles. -/
structure Patch (f : V 3 → Q) (z : V 4) : Prop where
  lt : x z < 2
  cdf : ContDiffAt ℝ ⊤ f (ang z)
  fiber : ∀ᶠ a in 𝓝 (ang z), f a ≠ 0 ∧ n (f a) = dir a

lemma exists_patch (hu : p.u ≠ 0) (hw : p.w < 2) :
    ∃ f, Patch f (event p) ∧ sec f (event p) = p := by
  have h := x_event_lt hu hw
  have ha := ang_event hu hw
  have hne : ang (event p) ≠ 0 := by rw [ha]; exact n_ne_zero hu
  obtain ⟨f, hcd, he, hf⟩ := exists_local_spinor_through hne hu
    (by rw [dir_eq (rad_ang h), ha])
  refine ⟨f, ⟨h, hcd, ?_⟩, Prod.ext (Prod.ext rfl (x_event hu hw)) he⟩
  exact (hcd.continuousAt.eventually_ne (by rwa [he])).and (hf.mono fun _ hx => hx.2)

namespace Patch

lemma hu (h : Patch f z) : (sec f z).u ≠ 0 := h.fiber.self_of_nhds.1
lemma hw (h : Patch f z) : (sec f z).w < 2 := h.lt

lemma ev (h : Patch f z) : event (sec f z) = z :=
  (congrArg (polar (z 0) (x z))
    (h.fiber.self_of_nhds.2.trans (dir_eq (rad_ang h.lt)))).trans (polar_repr z)

lemma change (h : Patch f z) {z' : V 4} (hz' : x z' < 2) (ha : ang z' = ang z) :
    Patch f z' :=
  ⟨hz', ha.symm ▸ h.cdf, ha.symm ▸ h.fiber⟩

lemma eventually (h : Patch f z) : ∀ᶠ y in 𝓝 z, Patch f y :=
  have hlt := continuous_x.continuousAt.eventually_lt continuousAt_const h.lt
  have ca := (differentiableAt_ang h.lt).continuousAt
  (hlt.and (ca.eventually ((h.cdf.eventually (by decide)).and
    h.fiber.eventually_nhds))).mono fun _ hh => ⟨hh.1, hh.2.1, hh.2.2⟩

lemma cd {k : ℕ∞ω} (h : Patch f z) : ContDiffAt ℝ k (sec f) z :=
  ((contDiffAt_apply ℝ ℝ 0 z).prodMk (contDiffAt_x h.lt)).prodMk
    ((h.cdf.of_le le_top).comp z (contDiffAt_ang h.lt))

lemma diff (h : Patch f z) : DifferentiableAt ℝ (sec f) z :=
  h.cd.differentiableAt one_ne_zero

lemma tendsto (h : Patch f z) : Tendsto (sec f) (𝓝 z) (𝓝 (sec f z)) :=
  h.diff.continuousAt

lemma fd_ev (h : Patch f z) (ξ : V 4) :
    fderiv ℝ event (sec f z) (fderiv ℝ (sec f) z ξ) = ξ := by
  have hi : event ∘ sec f =ᶠ[𝓝 z] id := h.eventually.mono fun _ hy => hy.ev
  have di := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((cd_event h.hu).differentiableAt one_ne_zero) h.diff, fderiv_id] at di
  exact DFunLike.congr_fun di ξ

lemma fd (h : Patch f z) (ξ : V 4) :
    fderiv ℝ (sec f) z ξ = ((ξ 0, fderiv ℝ x z ξ),
      fderiv ℝ f (ang z) (fderiv ℝ ang z ξ)) :=
  DFunLike.congr_fun (((hasFDerivAt_apply 0 z).prodMk
    (differentiableAt_x h.lt).hasFDerivAt).prodMk
      ((h.cdf.differentiableAt (by decide)).hasFDerivAt.comp z
        (differentiableAt_ang h.lt).hasFDerivAt)).fderiv ξ

lemma fd_dw (h : Patch f z) : fderiv ℝ (sec f) z (depthVec z) = dw := by
  rw [h.fd, fderiv_ang_depthVec h.lt, fderiv_x_depthVec h.lt, map_zero]
  rfl

lemma line (h : Patch f z) (ξ : V 4) :
    Bundle.line (sec f z) (fderiv ℝ (sec f) z ξ) = vrow (sec f z) ξ := by
  rw [← vrow_fderiv_event h.hu h.hw, h.fd_ev]

end Patch

lemma event_section (hu : p.u ≠ 0) (hw : p.w < 2) :
    ∃ g, ContDiffAt ℝ ∞ g (event p) ∧ g (event p) = p ∧
      ∀ᶠ z in 𝓝 (event p), event (g z) = z := by
  obtain ⟨_, h, rfl'⟩ := exists_patch hu hw
  exact ⟨_, h.cd, rfl', h.eventually.mono fun _ hy => hy.ev⟩

end Coords

/-!
## Metric algebra
-/

section Metric

variable (l : ℝ) (s : State) (p : Pt)

lemma pair_x (ξ : V 4) : pair (s.x p.w) (vrow p ξ) = xval s p ξ := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← pair_rc_rc, s.rc_x, rc_vrow]

lemma pair_y (ξ : V 4) : pair (y l) (vrow p ξ) = yval l ξ := by
  rw [pair_y_left, yval, Complex.ofReal_mul]
  rfl

lemma pair_rcz (ξ : V 4) :
    pair (rc (s.z p.w)) (vrow p ξ) = conj (zval s p ξ) := by
  rw [← rc_vrow, pair_rc_rc]
  rfl

/-- AP coframe in Hermitian matrix notation. -/
def hval (ξ : V 4) : Herm := (yval l ξ, zval s p ξ, xval s p ξ)

/-- Corresponding Lorentz coframe. -/
def cofr : Mat 4 4 := Matrix.of fun i j => pack (hval l s p (Pi.single j 1)) i

lemma hval_linear : IsLinearMap ℝ (hval l s p) := by
  constructor
  · intro u v
    unfold hval yval zval xval
    rw [(vrow_linear p).map_add, pair_add_right, pair_add_right, Pi.add_apply, mul_add]; rfl
  · intro r u
    unfold hval yval zval xval
    rw [(vrow_linear p).map_smul, pair_real_smul_right, pair_real_smul_right,
      Pi.smul_apply, smul_eq_mul, mul_left_comm l r, Complex.re_ofReal_mul]; rfl

lemma cofr_mulVec (ξ : V 4) : cofr l s p *ᵥ ξ = pack (hval l s p ξ) :=
  IsLinearMap.ext_single IsLinearMap.mulVec (packL.isLinear.comp (hval_linear ..))
    (fun _ => Matrix.mulVec_single_one ..) ξ

lemma gmat_eq : gmat l s p = pull (eta 4) (cofr l s p) := by
  ext i j
  rw [← bil_single (pull _ _), bil_pull, cofr_mulVec, cofr_mulVec, bil_pack]; rfl

lemma bil_gmat (ξ η : V 4) : bil (gmat l s p) ξ η = gval l s p ξ η := by
  rw [gmat_eq, bil_pull, cofr_mulVec, cofr_mulVec, bil_pack]; rfl

variable {p}

lemma bil_gmat_depthVec (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    bil (gmat l s p) (depthVec (event p)) ξ = -(l * ξ 0) := by
  rw [bil_gmat, gval, yval, xval, xval, zval, vrow_depthVec hu hw,
    pair_X_right, pair_X_right, s.x_3, s.z_3]
  simp [depthVec, yval]

variable {l s}

lemma expand_vrow (hg : s.Good p.w l) (ξ : V 4) :
    vrow p ξ =
      (yval l ξ : ℂ) • s.Y p.w l + zval s p ξ • s.Z p.w +
      conj (zval s p ξ) • rc (s.Z p.w) + (xval s p ξ : ℂ) • X := by
  rw [← pair_x, ← pair_rcz, ← pair_y l p]
  exact (hg.col_expand _).symm

lemma det_cofr (hu : p.u ≠ 0) (hw : p.w < 2) (hg : s.Good p.w l) :
    (cofr l s p).det ≠ 0 := by
  apply mulVec_injective_iff_det_ne.mp
  intro ξ η h
  rw [cofr_mulVec, cofr_mulVec] at h
  replace h := congrArg unpack h
  rw [unpack_pack, unpack_pack, hval, hval, Prod.mk.injEq, Prod.mk.injEq] at h
  apply vrow_inj hu hw
  rw [expand_vrow hg ξ, expand_vrow hg η, h.1, h.2.1, h.2.2]

lemma lorentz_gmat (hu : p.u ≠ 0) (hw : p.w < 2) (hg : s.Good p.w l) :
    Lorentz (gmat l s p) :=
  gmat_eq .. ▸ (lorentz_eta _).pull (det_cofr hu hw hg)

/-! ### Nondegeneracy, converse

Given a nonzero lapse and nondegenerate `gmat`, we show the angular
determinant `State.det` is nonzero. This does not by itself imply the
positivity in `State.Good`; for that we will also use normalization
and continuity along rays. -/

private lemma dyad_det (a b : ℂ) (h : ∀ z : ℂ, ∃ t, a * t + b * conj t = z) :
    Complex.normSq a - Complex.normSq b ≠ 0 := by
  obtain ⟨t, ht⟩ := h 1
  obtain ⟨u, hu⟩ := h Complex.I
  have he :
      (Complex.normSq a - Complex.normSq b) * (conj t * u).im =
        (conj (a * t + b * conj t) * (a * u + b * conj u)).im := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    apring
  intro h0
  rw [ht, hu, map_one, one_mul, h0, zero_mul] at he
  exact zero_ne_one he

lemma state_det_ne (hl : l ≠ 0) (hd : (gmat l s p).det ≠ 0) : s.det p.w ≠ 0 := by
  rw [gmat_eq, pull_det_ne_iff] at hd
  apply dyad_det
  intro z
  obtain ⟨ξ, hξ⟩ := mulVec_surjective_iff_det_ne.mpr hd.2 (pack (0, z, 0))
  replace hξ := congrArg unpack hξ
  rw [cofr_mulVec, unpack_pack, unpack_pack, hval, Prod.mk.injEq, Prod.mk.injEq] at hξ
  have h0 : vrow p ξ 0 = 0 :=
    Complex.ofReal_eq_zero.mpr ((mul_eq_zero.mp hξ.1).resolve_left hl)
  have h2 : conj (vrow p ξ 1) = vrow p ξ 2 := congrFun (rc_vrow p ξ) 2
  use vrow p ξ 1
  rw [h2, ← hξ.2.1, zval, pair, h0, s.z_3, mul_zero, zero_mul, zero_add, add_zero]

/-! ### Dual quadratic form -/

variable (l s p)

/-- AP row components for the index-lowered covector. -/
def lowRow (ξ : V 4) : Row :=
  - ((yval l ξ : ℂ) • s.x p.w + (xval s p ξ : ℂ) • y l) +
    zval s p ξ • rc (s.z p.w) + conj (zval s p ξ) • s.z p.w

private lemma lor_pair (a b c d : ℝ) (z w : ℂ) :
    -(a * (d : ℂ) + b * (c : ℂ)) + z * conj w + conj z * w =
      ((-(a * d + b * c) + 2 * (z * conj w).re : ℝ) : ℂ) := by apring

lemma pair_lower (ξ η : V 4) :
    pair (lowRow l s p ξ) (vrow p η) = bil (gmat l s p) ξ η := by
  simp only [lowRow, bil_gmat, pair_add_left, pair_neg_left, pair_smul_left,
    pair_y, pair_x, pair_rcz]
  exact lor_pair ..

variable {l s p}

lemma norm_lowRow (hg : s.Good p.w l) (ξ : V 4) :
    let r := lowRow l s p ξ
    bil (gmat l s p) ξ ξ =
      -2 * (r 3 * pair r (s.Y p.w l)).re + 2 * Complex.normSq (pair r (s.Z p.w)) := by
  dsimp only
  rw [← pair_X_right (lowRow l s p ξ)]
  simp only [lowRow, pair_add_left, pair_neg_left, pair_smul_left]
  simp only [pair_X_right, s.x_3, y_3, s.z_3, rc_3, hg.pair_y_Y, hg.pair_z_Y,
    hg.pair_rcz_Y, hg.pair_z_Z, s.pair_x_Y, s.pair_rcz_Z, s.pair_y_Z, s.pair_x_Z]
  simp only [mul_zero, mul_one, map_zero, neg_zero, add_zero, zero_add]
  rw [bil_gmat, gval, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_conj,
    neg_mul_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_comm (xval s p ξ), ← two_mul, neg_mul]

lemma bil_invgmat (hu : p.u ≠ 0) (hw : p.w < 2) (hg : s.Good p.w l)
    {α : V 4} {r : Row} (hr : ∀ ξ, pair r (vrow p ξ) = (α ⬝ᵥ ξ : ℝ)) :
    bil (gmat l s p)⁻¹ α α =
      -2 * (r 3 * pair r (s.Y p.w l)).re + 2 * Complex.normSq (pair r (s.Z p.w)) := by
  let η := (gmat l s p)⁻¹ *ᵥ α
  have hl := lorentz_gmat hu hw hg
  have h (ξ) : bil (gmat l s p) η ξ = α ⬝ᵥ ξ := by
    rw [bil_comm hl.isSymm, bil, Matrix.mulVec_mulVec, mat_mul_inv hl.det_ne,
      Matrix.one_mulVec, dotProduct_comm]
  have e : r = lowRow l s p η := row_ext hu hw fun ξ => by rw [hr, pair_lower, h]
  rw [e, bil, ← h η]
  exact norm_lowRow hg η

end Metric

/-!
## Metric descent and regularity
-/

section Descend
open scoped AP.Reg

open _root_.Filter
open scoped Topology

variable {p : Pt} {c : ℂ}

lemma vrow_turn (hu : p.u ≠ 0) (hc : c ≠ 0) (ξ : V 4) (i) :
    vrow (p.turn c) ξ i = rot c ^ (-wt i) * vrow p ξ i := by
  unfold vrow
  rw [Pt.turn_u, Pt.turn_w, dyad_smul_left hc hu, n_smul hc, mul_div_assoc]
  generalize dyad p.u (sp ξ) / _ = b
  fin_cases i <;> simp [conj_rot]

lemma gmat_turn (l : ℝ) (s : State) (hu : p.u ≠ 0) (hc : c ≠ 0) :
    gmat l (s.turn c) (p.turn c) = gmat l s p := by
  have hV (ξ) : (Grade.turn hc).Upper 0 (vrow p ξ) (vrow (p.turn c) ξ) := by
    intro i
    rw [zero_sub]
    exact Grade.W.of_eq (rot_ne_zero hc) (vrow_turn hu hc ξ i)
  have h := Grade.turn_rel hc s
  have hw := Grade.W.same (Grade.turn hc) p.w
  have hx (ξ) : xval (s.turn c) (p.turn c) ξ = xval s p ξ :=
    congrArg Complex.re (Grade.weigh_pair (h.x hw) (hV ξ)).eq_of_zero
  have hz (ξ) : zval (s.turn c) (p.turn c) ξ = rot c * zval s p ξ := by
    rw [← zpow_one (rot c)]
    exact (Grade.weigh_pair (h.z hw) (hV ξ)).eq
  apply bil_ext
  intro ξ η
  rw [bil_gmat, bil_gmat, gval, hx, hx, hz, hz, map_mul,
    mul_mul_mul_comm (rot c), conj_rot, mul_inv_cancel₀ (rot_ne_zero hc), one_mul]
  rfl

lemma cg_event (hu : p.u ≠ 0) (hw : p.w < 2)
    {l : Pt → ℝ} {s : Pt → State} (hl : InvAt l p) (hs : EquivAt s p) :
    cg l s (event p) = gmat (l p) (s p) p := by
  obtain ⟨c, hc, h⟩ := liftPt_event hu hw
  simp only [cg, h, hl c hc, hs c hc, gmat_turn _ _ hu hc]

/-! ### Smoothness -/

variable {k : ℕ∞ω}

lemma cd_vrow (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    ContDiffAt ℝ k (fun q => vrow q ξ) p := by
  have hd : ContDiffAt ℝ k (fun q => dyad q.u (sp ξ)) p :=
    (contDiffAt_dyad hu (sp ξ)).comp p (contDiffAt_snd.prodMk contDiffAt_const)
  have hz : ContDiffAt ℝ k (fun q => n q.u ⬝ᵥ sp ξ) p :=
    ((contDiffAt_n hu).comp p contDiffAt_snd).dotProduct contDiffAt_const
  have hn := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hw).ne'
  unfold vrow
  ap_reg
  exact hn

lemma cd_gmat (l : ℝ) (s : State) (hu : p.u ≠ 0) (hw : p.w < 2) :
    ContDiffAt ℝ k (fun z : ℝ × State × Pt => gmat z.1 z.2.1 z.2.2) (l, s, p) := by
  apply contDiffAt_matrix.mpr
  intro i j
  have h (ξ : V 4) : ContDiffAt ℝ k (fun z : ℝ × State × Pt => vrow z.2.2 ξ) (l, s, p) :=
    (cd_vrow hu hw ξ).comp (l, s, p) contDiffAt_snd.snd
  simp only [gmat, Matrix.of_apply, gval, yval, xval, zval]
  ap_reg

lemma cd_cg (hu : p.u ≠ 0) (hw : p.w < 2)
    {l : Pt → ℝ} {s : Pt → State}
    (hl : ContDiffAt ℝ k l p) (hs : ContDiffAt ℝ k s p)
    (he : ∀ᶠ q in 𝓝 p, InvAt l q ∧ EquivAt s q) :
    ContDiffAt ℝ k (cg l s) (event p) := by
  have hg : ContDiffAt ℝ k (fun q => gmat (l q) (s q) q) p :=
    (cd_gmat _ _ hu hw).comp (f := fun q => (l q, s q, q)) p (hl.prodMk (hs.prodMk contDiffAt_id))
  obtain ⟨f, hf, hs'⟩ := exists_patch hu hw
  rw [← hs'] at hg he
  apply (hg.comp _ hf.cd).congr_of_eventuallyEq
  exact (hf.eventually.and (hf.tendsto.eventually he)).mono fun z hz =>
    (congrArg (cg l s) hz.1.ev).symm.trans (cg_event hz.1.hu hz.1.hw hz.2.1 hz.2.2)

end Descend

/-!
## Orientation in AP coordinates
-/

section Orient

open _root_.Filter Kerr
open scoped Topology

variable {g : V 4 → Mat 4 4} {z : V 4}

lemma depthVec_ne (hz : x z < 2) : depthVec z ≠ 0 := by
  intro h0
  have h := fderiv_x_depthVec hz
  rw [h0, map_zero] at h
  exact zero_ne_one h

lemma good_oriented (hz : x z < 2) (hg : Lorentz (g z)) {l : ℝ} (hl : 0 < l)
    (cross : ∀ ξ, bil (g z) (depthVec z) ξ = -(l * ξ 0)) :
    ((oriented g).cone z).Good ∧ (oriented g).causal z (depthVec z) := by
  obtain ⟨u, hu, hv⟩ : ∃ u, bil (g z) u u < 0 ∧ bil (g z) u (depthVec z) ≤ 0 := by
    obtain ⟨w, hw⟩ := hg.exists_neg
    rcases le_total (bil (g z) w (depthVec z)) 0 with h|h
    · exact ⟨w, hw, h⟩
    · exact ⟨-w, by rwa [bil_neg_neg], by rwa [bil_neg_left, neg_nonpos]⟩
  have ht := hg.good_ofTime hu
  have hd : (Cone.ofTime (g z) u).causal (depthVec z) :=
    (Cone.ofTime_causal hg hu).mpr
      ⟨by rw [cross, show depthVec z 0 = 0 by rfl, mul_zero, neg_zero], hv⟩
  have he : (oriented g).cone z = Cone.ofTime (g z) u := Cone.eq rfl fun _ => by
    rw [ht.time_iff_of_causal hd (depthVec_ne hz), Cone.ofTime_g, cross,
      neg_lt_zero, mul_pos_iff_of_pos_left hl]
    rfl
  rw [Lor.causal, he]
  exact ⟨ht, hd⟩

lemma cont_oriented (good : ∀ᶠ y in 𝓝 z, ((oriented g).cone y).Good)
    (hg : ContinuousAt g z) : ContinuousAt (oriented g).cone z := by
  have hc := good.self_of_nhds
  obtain ⟨u, hu⟩ := hc.exists_time
  refine (hc.tendsto_iff hu).mpr ⟨hg, good, ?_⟩
  have hb : ContinuousAt (fun y => bil (g y) u u) z :=
    hg.bil continuousAt_const continuousAt_const
  exact (hb.eventually_lt continuousAt_const hu.1).mono fun _ h => ⟨h, hu.2⟩

end Orient

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy
