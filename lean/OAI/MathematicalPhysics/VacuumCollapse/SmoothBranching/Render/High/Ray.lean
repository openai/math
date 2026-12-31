module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Fiber algebra and damping in a patch

Cf. V.C2. Here we get small transfer in the full matrix energy using
an elliptic postcorrection and the conserved (possibly weighted) flux. On the characteristic
set, the terminal squared error symbol can be bounded by a constant times
the positive semidefinite residue. With factors from the radial weight
and frequency multiplier, pulling this estimate back by conservation
leaves precisely a factor controlled by Hamilton damping. We then make
the elliptic aperture small to suppress contributions away from the
characteristic set (compactness).

`Transfer` is the resulting matrix bound. We need to choose a config
that gives this bound on a whole family of reference patches, to any
given accuracy; this is `Roster.choose`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Matrix _root_.Filter _root_.Set Chart Cyl Micro Gravity
open EAlg hiding mat
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise ComplexOrder
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC

sb_fix_matrix

namespace Fiber

/-- The fiber inputs for our algebraic, not necessarily null, calculations. -/
structure Domain (g : Ten ℝ) (b : Block) : Prop where
  nd : (EAlg.mat g).det ≠ 0
  invA : b.A.det ≠ 0
  invGauge {ξ} : ξ ≠ 0 → (gaugeSymbol b ξ * symGauge ξ).det ≠ 0

/-- Additional facts at a fiber along the rays. -/
structure Valid (g : Ten ℝ) (b : Block) : Prop extends Domain g b where
  pos {ξ} : ξ ≠ 0 → quadChar g ξ = 0 → (residue g b ξ).PosSemidef

variable {g : Ten ℝ} {b : Block} {ξ : V 4}

lemma valid {g : Ten ℝ} (hg : Lorentz (EAlg.mat g)) {B : Block} (hb : B.Pos) :
    Valid g B := by
  have h : Domain g B :=
    ⟨hg.det_ne, hb.1.det_ne, fun hξ => (gaugeSymbol_pos hb hξ).det_ne⟩
  refine ⟨h, fun {ξ} hξ hq => psd_ofReal (.of_dotProduct_mulVec_nonneg ?_ ?_)⟩
  · have e : B.Aᵀ = B.A := (isSymm_symmMat B.1).eq
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, TT.transpose_residue h.nd, e]
  · intro x
    rw [star_trivial]
    exact TT.residue_nonneg hg (h.invGauge hξ) h.invA hq x

lemma product (h : Domain g b) (hξ : ξ ≠ 0) :
    top g b ξ * residue g b ξ = quadChar g ξ • 1 := by
  rw [top, residue, ← cpx_mul, TT.symbol_residue h.nd (h.invGauge hξ) h.invA,
    map_smul, cpx_one]

lemma star_residue (h : Domain g b) (ξ : V 4) :
    star (residue g b ξ) = residue g b ξ := by
  have e : b.Aᵀ = b.A := (isSymm_symmMat b.1).eq
  rw [residue, star_cpx, TT.transpose_residue h.nd, e]

lemma quad_smul (g : Ten ℝ) (ξ : V 4) (r : ℝ) :
    quadChar g (r • ξ) = r ^ 2 * quadChar g ξ := by
  simp only [quadChar, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

section Regularity
open scoped SmoothAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞ω}
  {u : E → Ten ℝ} {p : E → Block} {v : E → V 4}
  (hu : ContDiffAt ℝ k u x) (hp : ContDiffAt ℝ k p x) (hv : ContDiffAt ℝ k v x)

include hu hp hv

private lemma top_cd (h : Domain (u x) (p x)) :
    ContDiffAt ℝ k (fun y => top (u y) (p y) (v y)) x := by
  unfold top Block.A
  smooth_at [gaugeSymbol_cd, TT.symbol_cd]
  exact h.nd

lemma residue_cd (h : Domain (u x) (p x)) (hz : v x ≠ 0) :
    ContDiffAt ℝ k (fun y => residue (u y) (p y) (v y)) x := by
  unfold residue Block.A
  smooth_at [gaugeSymbol_cd, TT.residue_cd]
  · exact h.nd
  · exact h.invGauge hz
  · exact h.invA

private lemma normalDiff_cd {f : Ten ℝ → Block → V 4 → CM}
    (hf : ContDiffAt ℝ (k + 1) (fun r : (Ten ℝ × Block) × V 4 => f r.1.1 r.1.2 r.2)
      ((u x, p x), v x)) :
    ContDiffAt ℝ k (fun y => fderiv ℝ (f (u y) (p y)) (v y) (normal (u y) (v y))) x := by
  refine ContDiffAt.clm_apply ?_ (by unfold normal; smooth_at)
  let G : (Ten ℝ × Block) × V 4 → V 4 → CM := fun r => f r.1.1 r.1.2
  let a := ((u x, p x), v x)
  have e : ContDiffAt ℝ (k+1) (Function.uncurry G) (a, a.2) :=
    hf.comp (f := fun r => (r.1.1, r.2)) (a, a.2) (by smooth_at)
  exact (ContDiffAt.fderiv (g := Prod.snd) e contDiffAt_snd (m := k) le_rfl).comp
    (f := fun y => ((u y, p y), v y)) x (by smooth_at)

lemma xtop_cd (h : Domain (u x) (p x)) :
    ContDiffAt ℝ k (fun y => xtop (u y) (p y) (v y)) x :=
  normalDiff_cd hu hp hv (top_cd (by smooth_at) (by smooth_at) (by smooth_at) h)

lemma post_cd (h : Domain (u x) (p x)) (hz : v x ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ContDiffAt ℝ k (fun y => post (u y) (p y) μ (v y)) x := by
  have q := quadChar_cd hu hv h.nd
  have hr := residue_cd hu hp hv h hz
  have hd := normalDiff_cd hu hp hv (f := residue)
    (residue_cd (by smooth_at) (by smooth_at) (by smooth_at) h hz)
  unfold post ellipse mask
  smooth_at
  positivity

omit hp in
lemma forward_cd {w : E → V 4} (hw : ContDiffAt ℝ k w x)
    (h : (EAlg.mat (u x)).det ≠ 0) (hw₀ : w x ≠ 0) {c : ℝ} (hc : 0 < c) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (fun y => forward (u y) c (w y) (v y)) x := by
  unfold forward
  refine ContDiffAt.comp x
    (Real.smoothTransition.contDiff.contDiffAt.of_le hk) ?_
  smooth_at
  · exact h
  · exact contDiffAt_rad hw₀
  · exact (mul_pos hc (rad_pos_iff.mpr hw₀)).ne'

end Regularity

private lemma fd_quad_normal (h : (EAlg.mat g).det ≠ 0) (ξ : V 4) :
    fderiv ℝ (quadChar g) ξ (normal g ξ) = ξ ⬝ᵥ ξ := by
  let L : V 4 →L[ℝ] V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toBilin' (EAlg.mat g)⁻¹))
  have e (u v : V 4) : L u v = u ⬝ᵥ ((EAlg.mat g)⁻¹ *ᵥ v) :=
    Matrix.toBilin'_apply' ..
  have ee : quadChar g = fun u => L u u := funext fun _ => (e ..).symm
  rw [ee, fderiv_clm_apply L.differentiableAt (u := fun x => x) differentiableAt_id, fderiv_fun_id,
    L.fderiv]
  change L ξ (normal g ξ) + L (normal g ξ) ξ = _
  rw [e, e, dot_mv (normal g ξ), (isSymm_mat _).inv.eq, normal, mulVec_smul,
    inv_mv h, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

private lemma ne_of_unit (hξ : rad ξ = 1) : ξ ≠ 0 :=
  rad_pos_iff.mp (by rw [hξ]; exact one_pos)

lemma post_error (h : Domain g b) (hξ : rad ξ = 1) {μ : ℝ} (hμ : 0 < μ) :
    1 - top g b ξ * post g b μ ξ =
      mask μ (quadChar g ξ) • (xtop g b ξ * residue g b ξ) := by
  have hz := ne_of_unit hξ
  apply ellipse_error (product h hz) _ hμ
  unfold xtop
  have hd := product_diff
    ((top_cd (k := 1) (x := ξ) contDiffAt_const contDiffAt_const contDiffAt_id h).differentiableAt
      (by simp))
    ((residue_cd (k := 1) contDiffAt_const contDiffAt_const contDiffAt_id h hz).differentiableAt
      (by simp))
    ((quadChar_cd (n := 1) contDiffAt_const contDiffAt_id h.nd).differentiableAt (by simp))
    ((eventually_ne_nhds hz).mono fun _ hy => product h hy) (normal g ξ)
  simpa only [id_eq, fd_quad_normal h.nd, rad_eq_one.mp hξ, one_smul] using hd

structure Bounds (g : Ten ℝ) (b : Block) (C : ℝ) : Prop extends Valid g b where
  res {ξ : V 4} : rad ξ = 1 → opn (residue g b ξ) ≤ C
  xt {ξ : V 4} : rad ξ = 1 → opn (xtop g b ξ) ≤ C

lemma compact_bounds {K : Set (Ten ℝ × Block)} (hK : IsCompact K)
    (hv : ∀ x ∈ K, Valid x.1 x.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, Bounds x.1 x.2 C := by
  let f : (Ten ℝ × Block) × V 4 → ℝ := fun z =>
    max (opn (residue z.1.1 z.1.2 z.2)) (opn (xtop z.1.1 z.1.2 z.2))
  have hc : ContinuousOn f (K ×ˢ {ξ | rad ξ = 1}) := by
    intro x hx
    have hd := (hv _ hx.1).toDomain
    have e : ContDiffAt ℝ 1 Prod.fst x := contDiffAt_fst
    exact ContinuousAt.continuousWithinAt ((continuous_opn.continuousAt.comp
      (residue_cd e.fst e.snd contDiffAt_snd hd (ne_of_unit hx.2)).continuousAt).max
      (continuous_opn.continuousAt.comp (xtop_cd e.fst e.snd contDiffAt_snd hd).continuousAt)
      )
  obtain ⟨C, hm⟩ := ((hK.prod (isCompact_rad_eq _)).image_of_continuousOn hc).bddAbove
  refine ⟨max C 1, by positivity, fun x hx => ?_⟩
  have m (ξ) (hξ : rad ξ = 1) : f (x, ξ) ≤ max C 1 :=
    (hm ⟨(x, ξ), ⟨hx, hξ⟩, rfl⟩).trans (le_max_left ..)
  exact ⟨hv x hx, fun h => (max_le_iff.mp (m _ h)).1, fun h => (max_le_iff.mp (m _ h)).2⟩

end Fiber

namespace Page

variable {P : Page} {c : Config} {z : Phase}

abbrev box (w : ℕ) := around w (depth w / 2)

lemma box_small {w : ℕ} {x : V 4} (hx : x ∈ box w) : ‖x‖ < 1 / 4 :=
  around_small hx (by rarith [large w])

def q (P : Page) (z : Phase) := quadChar (P.met z.1) (dir z.2)

lemma p_eq (P : Page) (c : Config) (z : Phase) :
    P.p c z = (ν c.w (wrap z.1) * rad (wrap z.1)) *
      (quadChar (P.met (wrap z.1)) z.2 / rad z.2) := by
  simp only [p, shell, freqRad, Real.rpow_one, smul_eq_mul]
  have e := Fiber.quad_smul (P.met (wrap z.1)) (dir z.2) (rad z.2)
  rw [rad_smul_dir] at e
  rw [e]
  by_cases h : rad z.2 = 0
  · simp [h]
  · field_simp

lemma speed_bound {K : Set (Ten ℝ)} (hK : IsCompact K)
    (hnd : ∀ u ∈ K, (EAlg.mat u).det ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (P : Page) (c : Config),
      (∀ x, x ≠ 0 → P.met x ∈ K) → HClass 1 1 (P.p c) →
      ∀ z : Phase, z.2 ≠ 0 → rad (hamVF (P.p c) z).1 ≤ C * rad z.1 := by
  have cd (u : Ten ℝ) (hu : u ∈ K) (ξ : V 4) (hξ : ξ ≠ 0) :
      ContDiffAt ℝ 1 (fun r => quadChar r.1 r.2 / rad r.2) (u, ξ) := by
    apply ContDiffAt.div
    · exact quadChar_cd contDiffAt_fst contDiffAt_snd (hnd u hu)
    · exact (contDiffAt_rad hξ).comp (f := Prod.snd) (u, ξ) contDiffAt_snd
    · exact (rad_pos_iff.mpr hξ).ne'
  obtain ⟨C, hc, h⟩ := High.speed_bound (F := fun u ξ => quadChar u ξ / rad ξ) hK cd
  refine ⟨C, hc, fun P c hk hs => h _ hs P.met hk (ν c.w) (fun x => ?_) (fun x ξ =>
    P.p_eq c (x, ξ))⟩
  rw [abs_of_nonneg ((cut_ν _).bound x).1]
  exact ((cut_ν _).bound x).2

lemma box_wrap {w : ℕ} {x : V 4} (hx : x ∈ box w) :
    wrap x = x := wrap_eq ((box_small hx).trans (by norm_num))

private lemma p_inner (hx : z.1 ∈ box c.w) :
    P.p c z = rad z.1 * rad z.2 * P.q z := by
  unfold p shell freqRad q
  rw [Real.rpow_one, box_wrap hx, ((cut_ν _).one hx).self_of_nhds]
  simp only [Pi.one_apply, smul_eq_mul]
  ring

private lemma pcar_inner (hx : z.1 ∈ box c.w) :
    P.p c =ᶠ[𝓝 z] Damping.pcar P.met := by
  have e : ∀ᶠ y in 𝓝 z.1, ‖y‖ < 1/2 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds ((box_small hx).trans (by norm_num))
  filter_upwards [continuousAt_fst.eventually e,
    continuousAt_fst.eventually ((cut_ν _).one hx)] with y h hν
  rw [p_eq, wrap_eq h, hν, Pi.one_apply, one_mul, ← mul_div_assoc]
  rfl

private lemma top_inner {x ξ : V 4} (hx : x ∈ box c.w) :
    (P.diff c).top (x, ξ) = Fiber.top (P.met x) (P.b x) ξ := by
  have u : coat c.w x = 1 := ((cut_coat _).one
    (around_mono (by rarith) hx)).self_of_nhds
  simp only [DiffOp.top, DiffOp.princ, diff, box_wrap hx, u, one_smul, coeffA]
  rw [sum_linA, Fiber.top]

private lemma box_v (hx : z.1 ∈ box c.w) :
    (P.model c).v z =
      (rad z.1 / rad z.2) • Fiber.residue (P.met z.1) (P.b z.1) (dir z.2) := by
  unfold model
  change P.v c z = _
  unfold v shell freqRad
  rw [box_wrap hx, ((cut_ν _).one hx).self_of_nhds, Pi.one_apply, one_mul,
    Real.rpow_neg (rad_nonneg _), Real.rpow_one, smul_smul, mul_comm, div_eq_mul_inv]

private lemma top_dir (D : DiffOp) (z : Phase) :
    D.top z = (rad z.2)^2 • D.top (z.1, dir z.2) := by
  have h (i j : Slot) :
      (rad z.2)^2 * (dir z.2 i * dir z.2 j) = z.2 i * z.2 j := by
    rw [sq, mul_mul_mul_comm]
    exact congrArg₂ _ (congrFun (rad_smul_dir z.2) i) (congrFun (rad_smul_dir z.2) j)
  simp only [DiffOp.top, DiffOp.princ, ← map_smul, Finset.smul_sum, smul_smul, h]

lemma star_v (h : ∀ x, x ≠ 0 → Fiber.Valid (P.met x) (P.b x)) (z : Phase) :
    star (P.v c z) = P.v c z := by
  unfold v shell
  by_cases hz : wrap z.1 = 0
  · simp [hz]
  rw [star_smul, star_smul, Fiber.star_residue (h _ hz).toDomain]
  simp only [star_trivial]

lemma product (h : ∀ x, x ≠ 0 → Fiber.Valid (P.met x) (P.b x)) (hz : z.2 ≠ 0) :
    (P.diff c).top z * P.v c z = P.p c z • 1 := by
  let x := wrap z.1
  unfold v p shell
  by_cases hv : ν c.w (wrap z.1) = 0
  · simp [hv]
  have hx : x ∈ tsupport (ν c.w) := subset_tsupport _ hv
  have hx₀ : x ≠ 0 := (mem_around.mp ((cut_ν _).supp hx)).1
  have hcoat : coat c.w x = 1 :=
    (coat_on_γ (in_supp_of_one (γ_on_η (in_supp_of_one (η_on_ν hx))))).self_of_nhds
  have ha (i j : Slot) : (P.diff c).a i j z.1 = P.coeffA x i j := by
    change coat c.w x • _ = _
    rw [hcoat, one_smul]
  have ht : (P.diff c).top (z.1, dir z.2) =
      Fiber.top (P.met x) (P.b x) (dir z.2) := by
    simp only [DiffOp.top, DiffOp.princ, ha]
    simp only [coeffA, sum_linA, Fiber.top]
  have hd : dir z.2 ≠ 0 := dir_eq_zero.not.mpr hz
  rw [top_dir, ht]
  simp only [smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Fiber.product (h x hx₀).toDomain hd]
  simp only [smul_smul]
  refine congrArg (· • (1 : CM)) ?_
  unfold freqRad x
  rw [Real.rpow_neg (rad_nonneg _), Real.rpow_one]
  field_simp [(rad_pos_iff.mpr hz).ne']

end Page

/-- A radial weight in the patch, cut off by a chart mask. -/
def wt (s : ℝ) (χ : V 4 → ℝ) (x : V 4) : ℝ := χ x * rad x ^ s

lemma mask_wt (s : ℝ) {χ : V 4 → ℝ} (h : Mask χ) : Mask (wt s χ) :=
  h.mul_off fun _ hx => (contDiffAt_rad hx).rpow contDiffAt_const (rad_pos_iff.mpr hx).ne'

namespace Page

variable (P : Page) (c : Config)

/-- Terminal defect symbol (zero homogeneous). -/
def defect (z : Phase) : CM :=
  1 - (P.diff c).top z * P.post c z

/-- Terminal measured defect, symbol for applying the radial weight then
the (torus) Sobolev multiplier. -/
def last (s : ℝ) (z : Phase) : CM :=
  freqRad s z • wt s (γ c.w) (wrap z.1) • P.defect c z

/-- Input localization and sign. Here we *divide out* the radial weight. -/
def first (s : ℝ) (e : Bool) (z : Phase) : CM :=
  P.sign c e z • wt (-s) (θ c.w) (wrap z.1) • 1

/-- Unmasked error block. -/
def leak (z : Phase) : CM :=
  Fiber.xtop (P.met z.1) (P.b z.1) (dir z.2) *
    Fiber.residue (P.met z.1) (P.b z.1) (dir z.2)

variable {P c} {z : Phase}

private lemma defect_inner (hc : Config.Valid c) (hx : z.1 ∈ box c.w) (hz : z.2 ≠ 0)
    (hv : Fiber.Valid (P.met z.1) (P.b z.1)) :
    P.defect c z = mask c.μ (P.q z) • P.leak z := by
  rw [defect, top_dir, top_inner hx]
  unfold post shell freqRad
  rw [box_wrap hx, ((cut_ν _).one hx).self_of_nhds, Pi.one_apply, one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.rpow_neg (rad_nonneg _), Real.rpow_two,
    mul_inv_cancel₀ (pow_ne_zero _ (rad_pos_iff.mpr hz).ne'), one_smul]
  exact Fiber.post_error hv.toDomain (rad_dir hz) hc.aperture

private lemma box_sign (hx : z.1 ∈ box c.w) :
    P.forward c z = Fiber.forward (P.met z.1) c.c z.1 (dir z.2) := by
  rw [forward, shell, freqRad, Real.rpow_zero, mul_one,
    box_wrap hx, ((cut_ν _).one hx).self_of_nhds, Pi.one_apply, one_smul]

private lemma sign_mem (hx : z.1 ∈ box c.w) (e : Bool) :
    P.sign c e z ∈ Icc 0 1 := by
  have h : P.forward c z ∈ Icc 0 1 := by
    rw [box_sign hx]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  cases e
  · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  · exact h

private lemma out_unit (hc : Config.Valid c) (hx : z.1 ∈ box c.w)
    (e : Bool) (hs : P.sign c e z ≠ 0) :
    -c.c * rad z.1 ≤
      Real.sign (c.time e) * z.1 0 * ((EAlg.mat (P.met z.1))⁻¹ *ᵥ dir z.2) 0 := by
  have hr := mul_pos hc.threshold (rad_pos_iff.mpr (mem_around.mp hx).1)
  cases e
  · change 1 - P.forward c z ≠ 0 at hs
    rw [box_sign hx, Fiber.forward] at hs
    rw [show c.time false = -c.T from rfl, Real.sign_of_neg (neg_neg_of_pos hc.time)]
    by_contra! ht
    refine hs (sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le ?_).symm)
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2), ← sub_le_iff_le_add, le_div_iff₀ hr]
    linarith only [ht]
  · change P.forward c z ≠ 0 at hs
    rw [box_sign hx, Fiber.forward] at hs
    rw [show c.time true = c.T from rfl, Real.sign_of_pos hc.time]
    by_contra! ht
    refine hs (Real.smoothTransition.zero_of_nonpos ?_)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← le_sub_iff_add_le, div_le_iff₀ hr]
    linarith only [ht]

end Page

/-- Width pacing for ray damping. A fixed speed bound is used to
choose a sufficient width. -/
def RayMargin (c : Config) (v : ℝ) : Prop :=
  c.T * v + (8 + 1) ≤ depth c.w / 2

lemma Config.abs_time {c : Config} (h : Valid c) (e : Bool) :
    |c.time e| = c.T := by
  cases e <;> simp [Config.time, abs_of_pos h.time]

/-- The flux argument with or without conjugation by a weight.
One only needs the conservation law in the inner box, on the cone;
the ratio of weights features in the damping hypothesis. -/
structure Insured (P : Page) (k : ℕ) (a C : ℝ) (Ω : V 4 → ℝ) : Prop where
  pos : ∀ x, x ≠ 0 → 0 < Ω x
  law {c : Config} {z : Phase} : (P.model c).Smooth 0 →
    z.1 ∈ Page.box c.w → z.2 ≠ 0 → P.p c z = 0 →
    (P.model c).Current (fun y => (Ω y.1)^2 • (P.model c).v y) z
  damping : WDZ.HamiltonBound Ω a C k P.met

lemma Insured.unit {P : Page} {k : ℕ} {a C : ℝ}
    (hf : ∀ c : Config, (P.model c).Flux) (hd : Damping.HamiltonBound a C k P.met) :
    Insured P k a C (fun _ => 1) where
  pos _ _ := one_pos
  law hv _ hz _ := by
    simp only [one_pow, one_smul]
    exact Model.current_v (hf _) hv hz
  damping t z hx hy hp hout s hs := by
    simpa only [div_one, mul_one] using hd t z hx hy hp hout s hs

structure Prepared (P : Page) (c : Config) (k : ℕ) (v b C : ℝ) : Prop where
  smooth : (P.model c).Smooth 0
  speed_nonneg : 0 ≤ v
  speed : ∀ z : Phase, z.2 ≠ 0 → rad (hamVF (P.p c) z).1 ≤ v * rad z.1
  fibers : ∀ x, x ≠ 0 → Fiber.Bounds (P.met x) (P.b x) b
  insured : ∃ Ω, Insured P k c.c C Ω
  c_nonneg : 0 ≤ C

def center (w : ℕ) : Set Phase :=
  around w (8 + 1) ×ˢ {ξ | rad ξ = 1}

theorem compact_center (w : ℕ) : IsCompact (center w) :=
  (isCompact_band ..).prod (isCompact_rad_eq _)

variable {P : Page} {c : Config} {k : ℕ} {v b C : ℝ}
    {r : ℝ → Phase} {R : ℝ → CM} {e : Bool}

private theorem inside (h : Prepared P c k v b C) (hc : c.Valid) (hw : RayMargin c v)
    (hr : (P.model c).Ray (c.time e) r R)
    (hz : r 0 ∈ center c.w) {t} (ht : t ∈ Icc 0 1) :
    (r t).1 ∈ Page.box c.w :=
  hr.tube h.smooth h.speed_nonneg h.speed (by rwa [c.abs_time hc]) hz.1 ht

def Page.price (P : Page) (c : Config) (s : ℝ) (e : Bool)
    (z z' : Phase) (M : CM) : ℝ :=
  |P.sign c e z| *
    ((rad z'.1 * rad z'.2) ^ s * opn (P.leak z' * M) / (rad z.1) ^ s)

open Page

variable {s : ℝ}

private lemma ray_damp (h : Prepared P c k v b C) (hc : c.Valid) (hw : RayMargin c v)
    (hr : (P.model c).Ray (c.time e) r R)
    (hz : r 0 ∈ center c.w) (hp : P.p c (r 0) = 0)
    {Ω : V 4 → ℝ} (hi : Insured P k c.c C Ω)
    (hs : s ∈ Icc 0 (k : ℝ)) (hne : P.sign c e (r 0) ≠ 0) :
    rad (r 0).1 / rad (r 1).1 *
      ((rad (r 1).1 * rad (r 1).2) / (rad (r 0).1 * rad (r 0).2)) ^ (s + 1 / 2) *
      (Ω (r 0).1 / Ω (r 1).1) ≤
      C * Real.exp (-c.c * c.T) := by
  have tube := @inside _ _ _ _ _ _ _ _ _ h hc hw hr hz
  have x₀ := tube (left_mem_Icc.mpr zero_le_one)
  rw [← c.abs_time hc e]
  refine hi.damping _ _ (fun t ht => ⟨(mem_around.mp (tube ht)).1, hr.ne t⟩) ?_ ?_ ?_ s hs
  · intro t ht
    have d := hr.velocity h.smooth t
    change HasDerivAt r (_ • hamVF (P.p c) _) t at d
    unfold hamVF at d ⊢
    rwa [(pcar_inner (tube ht)).fderiv_eq] at d
  · rwa [← (pcar_inner x₀).eq_of_nhds]
  · have hu := out_unit hc x₀ e hne
    rw [dir_eq hz.2] at hu
    have he : rad (r 0).2 = 1 := hz.2
    rw [he, mul_one]
    exact hu

lemma price_cone (h : Prepared P c k v b C) (hc : c.Valid) (hw : RayMargin c v)
    (hr : (P.model c).Ray (c.time e) r R)
    (hz : r 0 ∈ center c.w) (hs : s ∈ Icc 0 (k : ℝ))
    (hq : P.q (r 1) = 0) :
    P.price c s e (r 0) (r 1) (R 1) ≤ b ^ 2 * (C * Real.exp (-c.c * c.T)) := by
  have cn := h.c_nonneg
  unfold price
  by_cases he : P.sign c e (r 0) = 0
  · rw [he, abs_zero, zero_mul]
    positivity
  have x₀ := inside h hc hw hr hz (left_mem_Icc.mpr zero_le_one)
  have x₁ := inside h hc hw hr hz (right_mem_Icc.mpr zero_le_one)
  have n₀ := (mem_around.mp x₀).1
  have n₁ := (mem_around.mp x₁).1
  have p₀ := rad_pos_iff.mpr n₀
  have f₀ := h.fibers _ n₀
  have f₁ := h.fibers _ n₁
  obtain ⟨Ω, hi⟩ := h.insured
  have hw₀ := hi.pos _ n₀
  have hw₁ := hi.pos _ n₁
  have hp t : P.p c (r t) = 0 :=
    (hr.p_const h.smooth t 1).trans (show P.p c (r 1) = 0 by rw [p_inner x₁, hq, mul_zero])
  have cst : star (R 1) * (P.model c).v (r 1) * R 1 =
      (Ω (r 0).1 / Ω (r 1).1)^2 • (P.model c).v (r 0) := by
    have e := hr.conservation h.smooth fun t ht =>
      hi.law h.smooth (inside h hc hw hr hz ht) (hr.ne t) (hp t)
    rw [div_pow, div_eq_inv_mul, mul_smul, ← e, mul_smul_comm, smul_mul_assoc,
      inv_smul_smul₀ (pow_pos hw₁ 2).ne']
  rw [box_v x₀, box_v x₁] at cst
  have hb := transfer_estimate (div_pos hw₀ hw₁) p₀ (rad_pos_iff.mpr n₁)
    (rad_pos_iff.mpr (hr.ne 0)) (rad_pos_iff.mpr (hr.ne 1))
    (f₀.res (rad_dir (hr.ne 0))) (f₁.res (rad_dir (hr.ne 1))) (f₁.xt (rad_dir (hr.ne 1)))
    (f₁.pos (dir_eq_zero.not.mpr (hr.ne 1)) hq) cst (ray_damp h hc hw hr hz (hp 0) hi hs he)
  rw [show rad (r 0).2 = 1 from hz.2, mul_one] at hb
  have ha := sign_mem (P := P) x₀ e
  rw [abs_of_nonneg ha.1]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.1)
      (mul_le_of_le_one_left (by positivity) ha.2)
  rwa [div_le_iff₀' (by positivity)]

lemma transfer_mask (h : Prepared P c k v b C) (hc : c.Valid) (hw : RayMargin c v)
    (hr : (P.model c).Ray (c.time e) r R)
    (hz : r 0 ∈ center c.w) (s : ℝ) :
    opn (P.last c s (r 1) * R 1 * P.first c s e (r 0)) ≤
      mask c.μ (P.q (r 1)) * P.price c s e (r 0) (r 1) (R 1) := by
  have x₀ := inside h hc hw hr hz (left_mem_Icc.mpr zero_le_one)
  have x₁ := inside h hc hw hr hz (right_mem_Icc.mpr zero_le_one)
  have n₀ := rad_pos_iff.mpr (mem_around.mp x₀).1
  have n₁ := rad_pos_iff.mpr (mem_around.mp x₁).1
  have d₁ := rad_pos_iff.mpr (hr.ne 1)
  have a := (cut_θ c.w).bound (r 0).1
  have hγ : γ c.w (r 1).1 = 1 := ((cut_γ _).one
    (around_mono (by rarith) x₁)).self_of_nhds
  rw [last, first, defect_inner hc x₁ (hr.ne 1)
    (h.fibers _ (mem_around.mp x₁).1).toValid]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, opn_smul, price,
    box_wrap x₀, box_wrap x₁, wt, freqRad, hγ, one_mul]
  have hn := opn_nonneg (P.leak (r 1) * R 1)
  have hm := mask_nonneg c.μ (P.q (r 1))
  rw [abs_of_nonneg (mul_nonneg a.1 (Real.rpow_nonneg n₀.le _)),
    Real.rpow_neg n₀.le, Real.mul_rpow n₁.le d₁.le,
    abs_of_nonneg (Real.rpow_nonneg d₁.le _), abs_of_nonneg (Real.rpow_nonneg n₁.le _),
    abs_of_nonneg hm]
  exact le_trans (le_of_eq (by ring))
    (mul_le_of_le_one_left (by positivity) a.2)

/-! ## Patchwise convergence -/

variable {α : Type*} {l : Filter α} {n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → V 4 → E} {f₀ : V 4 → E} {χ : V 4 → ℝ}

structure TracksField (l : Filter α) (n : ℕ) (f : α → V 4 → E) (f₀ : V 4 → E) : Prop where
  tends {x} : x ≠ 0 → TendsCAt n l f f₀ x
  ev : ∀ᶠ i in l, ∀ x, x ≠ 0 → ContDiffAt ℝ n (f i) x

lemma TracksField.of_le (h : TracksField l n f f₀) {n'} (hle : n' ≤ n) :
    TracksField l n' f f₀ :=
  ⟨fun hx => (h.tends hx).of_le (by exact_mod_cast hle),
    h.ev.mono fun _ he x hx => (he x hx).of_le (by exact_mod_cast hle)⟩

lemma TracksField.cut (h : TracksField l n f f₀) (hc : Mask χ) :
    HTends l n 0
      (fun i z => χ (wrap z.1) • f i (wrap z.1))
      (fun z => χ (wrap z.1) • f₀ (wrap z.1)) := by
  have hh := shell_of_field 0 hc (s := univ) (u := f) (u₀ := f₀) (F := fun _ x => x)
      (fun _ _ _ _ _ _ => contDiffAt_snd)
      (fun _ hx => ⟨trivial, h.tends hx⟩)
      (h.ev.mono fun _ he x hx => ⟨trivial, he x hx⟩)
  unfold shell at hh
  simpa only [freqRad, Real.rpow_zero, mul_one] using hh

lemma mask_hClass (hc : Mask χ) :
    HClass n 0 (fun z => χ (wrap z.1)) := by
  have hh := shell_hClass 0 hc (k := n) (f := fun _ => (1:ℝ)) (fun _ _ => contDiffAt_const)
  unfold shell at hh
  simpa only [freqRad, Real.rpow_zero, mul_one, smul_eq_mul] using hh

end

namespace Page

def atFiber (P : Page) (x : V 4) := (P.met x, P.b x)

def Aligned (P : Page) := ∀ x, x ≠ 0 → Fiber.Valid (P.met x) (P.b x)

structure Tracks (l : Filter α) (n : ℕ) (u : α → Page) (P : Page) : Prop where
  aligned : P.Aligned
  ev : ∀ᶠ i in l, (u i).Aligned
  carrier : TracksField l n (fun i => (u i).atFiber) P.atFiber
  a (j k : Slot) : TracksField l n (fun i x => (u i).coeffA x j k) (fun x => P.coeffA x j k)
  b (j : Slot) : TracksField l n (fun i x => (u i).coeffB x j) (fun x => P.coeffB x j)

namespace Tracks

variable {u : α → Page}

lemma of_le (h : Tracks l n u P) {n'} (hle : n' ≤ n) : Tracks l n' u P :=
  ⟨h.aligned, h.ev, h.carrier.of_le hle, fun _ _ => (h.a ..).of_le hle,
    fun _ => (h.b ..).of_le hle⟩

protected lemma diff (h : Tracks l n u P) (c : Config) :
    DiffOp.Tends l n (fun i => (u i).diff c) (P.diff c) := by
  let hc := mask_coat c.w
  have hd : Mask (fun x => coat c.w x / rad x) :=
    hc.mul_off fun _ hx => (contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne'
  refine ⟨fun j k => (h.a ..).cut hc, fun j => ?_⟩
  unfold Page.diff
  apply HTends.add
  · exact (h.b j).cut hd
  · exact HTends.sum (fun i _ => (h.a i j).cut (hc.pd i))

private lemma via_shell (h : Tracks l n u P) (c : Config)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (F : Phase → Ten ℝ × Block → E)
    (hf : ∀ x ξ r, x ≠ 0 → ξ ≠ 0 → Fiber.Domain r.1 r.2 →
      ContDiffAt ℝ n (Function.uncurry F) ((x, ξ), r)) :
    HTends l n m
      (fun i => shell m (ν c.w) (fun z => F z ((u i).atFiber z.1)))
      (shell m (ν c.w) (fun z => F z (P.atFiber z.1))) := by
  refine shell_of_field m (mask_ν _) (s := {r : Ten ℝ × Block | Fiber.Domain r.1 r.2}) hf
    (fun x hx => ⟨(h.aligned x hx).toDomain, h.carrier.tends hx⟩) ?_
  filter_upwards [h.ev, h.carrier.ev] with i ha he using
    fun x hx => ⟨(ha x hx).toDomain, he x hx⟩

protected lemma v (h : Tracks l n u P) (c : Config) :
    HTends l n (-1) (fun i => (u i).v c) (P.v c) := by
  refine h.via_shell c (-1) (fun z r => rad z.1 • Fiber.residue r.1 r.2 z.2)
    (fun x ξ r hx hξ hr => ?_)
  unfold Function.uncurry
  refine ContDiffAt.fun_smul ?_ ?_
  · exact (contDiffAt_rad hx).comp (f := fun a => a.1.1) ((x, ξ), r) contDiffAt_fst.fst
  · exact Fiber.residue_cd contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst.snd hr hξ

protected lemma p (h : Tracks l n u P) (c : Config) :
    HTends l n 1 (fun i => (u i).p c) (P.p c) := by
  refine h.via_shell c 1 (fun z r => rad z.1 * quadChar r.1 z.2)
    (fun x ξ r hx hξ hr => ?_)
  unfold Function.uncurry
  apply ContDiffAt.mul
  · exact (contDiffAt_rad hx).comp (f := fun a => a.1.1) ((x, ξ), r) contDiffAt_fst.fst
  · exact quadChar_cd contDiffAt_snd.fst contDiffAt_fst.snd hr.nd

protected lemma model (h : Tracks l n u P) (c : Config) :
    Model.Tends l n (fun i => (u i).model c) (P.model c) :=
  ⟨h.diff c, h.v c, h.p c⟩

protected lemma post (h : Tracks l n u P) (hc : c.Valid) :
    HTends l n (-2) (fun i => (u i).post c) (P.post c) := by
  refine h.via_shell c (-2) (fun z r => Fiber.post r.1 r.2 c.μ z.2)
    (fun x ξ r hx hξ hr => ?_)
  unfold Function.uncurry
  exact Fiber.post_cd contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst.snd hr hξ hc.aperture

protected lemma forward (h : Tracks l n u P) (hc : c.Valid) :
    HTends l n 0 (fun i => (u i).forward c) (P.forward c) := by
  refine h.via_shell c 0 (fun z r => Fiber.forward r.1 c.c z.1 z.2)
    (fun x ξ r hx hξ hr => ?_)
  unfold Function.uncurry
  apply Fiber.forward_cd
  · exact contDiffAt_snd.fst
  · exact contDiffAt_fst.snd
  · exact contDiffAt_fst.fst
  · exact hr.nd
  · exact hx
  · exact hc.threshold
  · exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

protected lemma sign (h : Tracks l n u P) (hc : c.Valid) (e : Bool) :
    HTends l n 0 (fun i => (u i).sign c e) (P.sign c e) := by
  cases e
  · exact (HTends.const 1).sub (h.forward hc)
  · exact h.forward hc

protected lemma defect (h : Tracks l n u P) (hc : c.Valid) :
    HTends l n 0 (fun i => (u i).defect c) (P.defect c) :=
  (HTends.const 1).sub (((h.diff _).top.mmul (h.post hc)).order (by rarith))

protected lemma last (h : Tracks l n u P) (hc : c.Valid) (s : ℝ) :
    HTends l n s (fun i => (u i).last c s) (P.last c s) :=
  ((HClass.freqRad s).fixed.smul
    ((mask_hClass (mask_wt s (mask_γ _))).fixed.smul (h.defect hc))).order (by rarith)

protected lemma first (h : Tracks l n u P) (hc : c.Valid) (s : ℝ) (e : Bool) :
    HTends l n 0 (fun i => (u i).first c s e) (P.first c s e) :=
  ((h.sign hc e).smul
    ((mask_hClass (mask_wt (-s) (mask_θ _))).fixed.smul (HTends.const 1))).order (by rarith)

private lemma q_leak (h : Tracks l n u P)
    {z : α → Phase} {z₀} (hz : Tendsto z l (𝓝 z₀)) (hx : z₀.1 ≠ 0) (hξ : z₀.2 ≠ 0) :
    Tendsto (fun i => (u i).q (z i)) l (𝓝 (P.q z₀)) ∧
    Tendsto (fun i => (u i).leak (z i)) l (𝓝 (P.leak z₀)) := by
  have ht := (h.carrier.tends hx).tendsto.comp
    (tendsto_id.prodMk (continuous_fst.continuousAt.tendsto.comp hz))
  let a := (P.atFiber z₀.1, dir z₀.2)
  have hd := (contDiffAt_dir (k := 1) hξ).continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp hz)
  have hw : Tendsto (fun i => ((u i).atFiber (z i).1, dir (z i).2)) l (𝓝 a) :=
    ht.prodMk_nhds hd
  have hf : ContDiffAt ℝ 1 Prod.fst a := contDiffAt_fst
  have hg : Fiber.Domain a.1.1 a.1.2 := (h.aligned _ hx).toDomain
  constructor
  · have e := (quadChar_cd hf.fst contDiffAt_snd hg.nd).continuousAt.tendsto.comp hw
    exact e
  · have ne : a.2 ≠ 0 := dir_eq_zero.not.mpr hξ
    have x := (Fiber.xtop_cd hf.fst hf.snd contDiffAt_snd hg).continuousAt.tendsto.comp hw
    have y := (Fiber.residue_cd hf.fst hf.snd contDiffAt_snd hg ne).continuousAt.tendsto.comp hw
    have e := x.mul y
    exact e

lemma price_tendsto (h : Tracks l n u P) (hc : c.Valid)
    {z t : α → Phase} {Z T}
    (hz : Tendsto z l (𝓝 Z)) (hz₁ : Z.1 ≠ 0) (hz₂ : Z.2 ≠ 0)
    (ht : Tendsto t l (𝓝 T)) (ht₁ : T.1 ≠ 0) (ht₂ : T.2 ≠ 0)
    {M : α → CM} {L} (hm : Tendsto M l (𝓝 L))
    {s : α → ℝ} {s₀} (hs : Tendsto s l (𝓝 s₀)) (e : Bool) :
    Tendsto (fun i => (u i).q (t i)) l (𝓝 (P.q T)) ∧
    Tendsto (fun i => (u i).price c (s i) e (z i) (t i) (M i)) l
      (𝓝 (P.price c s₀ e Z T L)) := by
  obtain ⟨hq, hv⟩ := h.q_leak ht ht₁ ht₂
  refine ⟨hq, ?_⟩
  have he := (((h.sign hc e).tends hz₂).tendsto.comp (tendsto_id.prodMk hz)).abs
  have pz := rad_pos_iff.mpr hz₁
  have pt := mul_pos (rad_pos_iff.mpr ht₁) (rad_pos_iff.mpr ht₂)
  have cl : Continuous (fun z : Phase => rad z.1) := continuous_rad.comp continuous_fst
  have cr : Continuous (fun z : Phase => rad z.2) := continuous_rad.comp continuous_snd
  have vz := ((cl.tendsto _).comp hz).rpow hs (.inl pz.ne')
  have vt := (((cl.mul cr).tendsto _).comp ht).rpow hs (.inl pt.ne')
  have vo := (continuous_opn.tendsto _).comp (hv.mul hm)
  have bound := he.mul ((vt.mul vo).div vz (Real.rpow_pos_of_pos pz _).ne')
  exact bound

end Tracks

end Page

namespace TracksField

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → V 4 → E} {f₀ : V 4 → E}

lemma fixed (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ n f₀ x) :
    TracksField l n (fun _ => f₀) f₀ :=
  ⟨fun hx => (hd _ hx).tendsCAt, .of_forall fun _ => hd⟩

lemma add {g : α → V 4 → E} {g₀ : V 4 → E} (hf : TracksField l n f f₀)
    (hg : TracksField l n g g₀) :
    TracksField l n (fun t => f t + g t) (f₀ + g₀) :=
  ⟨fun hx => (hf.tends hx).add (hg.tends hx),
    (hf.ev.and hg.ev).mono fun _ h x hx => (h.1 x hx).add (h.2 x hx)⟩

lemma prod {g : α → V 4 → F} {g₀ : V 4 → F} (hf : TracksField l n f f₀)
    (hg : TracksField l n g g₀) :
    TracksField l n (fun t x => (f t x, g t x)) (fun x => (f₀ x, g₀ x)) :=
  ⟨fun hx => (hf.tends hx).prodMk (hg.tends hx),
    (hf.ev.and hg.ev).mono fun _ h x hx => (h.1 x hx).prodMk (h.2 x hx)⟩

lemma post (hf : TracksField l n f f₀) (P : E → Prop) (g : E → F)
    (hg : ∀ x, P x → ContDiffAt ℝ n g x)
    (h₀ : ∀ x, x ≠ 0 → P (f₀ x)) (h : ∀ᶠ i in l, ∀ x, x ≠ 0 → P (f i x)) :
    TracksField l n (fun t x => g (f t x)) (fun x => g (f₀ x)) :=
  ⟨fun hx => (hf.tends hx).post (hg _ (h₀ _ hx)),
    (hf.ev.and h).mono fun _ he x hx => (hg _ (he.2 x hx)).comp x (he.1 x hx)⟩

lemma jet (hf : TracksField l (n+1) f f₀) :
    TracksField l n (fun t => rj1 (f t)) (rj1 f₀) := by
  refine ⟨fun {x} hx => ?_, hf.ev.mono fun _ h _ hx =>
    rj1_cd hx (h _ hx) (by simp)⟩
  have ht := hf.tends hx
  apply TendsCAt.prodMk ((hf.of_le (Nat.le_succ n)).tends hx)
  apply TendsCAt.pi
  intro i
  exact TendsCAt.smul (contDiffAt_rad hx).tendsCAt
    ((ht.fderiv_right (by simp)).clm_apply contDiffAt_const.tendsCAt)

end TracksField

lemma Page.Tracks.of_coeffB {u : α → Page}
    (hg : TracksField l (n+1) (fun i => (u i).g) P.g)
    (hh : TracksField l n (fun i => (u i).h) P.h)
    (hb : TracksField l (n+1) (fun i => (u i).b) P.b)
    (ha : P.Aligned)
    (haev : ∀ᶠ i in l, (u i).Aligned)
    (hB : ∀ j, TracksField l n (fun i x => (u i).coeffB x j) (fun x => P.coeffB x j)) :
    Tracks l n u P := by
  have hc := ((hg.of_le n.le_succ).add hh).prod (hb.of_le n.le_succ)
  refine ⟨ha, haev, hc, ?_, ?_⟩
  · intro i j
    refine hc.post (fun x => Fiber.Valid x.1 x.2) (fun x => linA x.1 x.2 i j)
      (fun x hx => ?_) ha haev
    have hd := linA_cd (x := x) (k := n) contDiffAt_fst contDiffAt_snd hx.nd
    exact contDiffAt_pi.mp (contDiffAt_pi.mp hd i) j
  · exact hB

lemma Page.Tracks.of_raw {u : α → Page}
    (hg : TracksField l (n+1) (fun i => (u i).g) P.g)
    (hh : TracksField l n (fun i => (u i).h) P.h)
    (hb : TracksField l (n+1) (fun i => (u i).b) P.b)
    (hnd : ∀ x, x ≠ 0 → (EAlg.mat (P.g x)).det ≠ 0)
    (hnev : ∀ᶠ i in l, ∀ x, x ≠ 0 → (EAlg.mat ((u i).g x)).det ≠ 0)
    (hn : P.replaceB = none)
    (hn' : ∀ i, (u i).replaceB = none)
    (ha : P.Aligned)
    (haev : ∀ᶠ i in l, (u i).Aligned) :
    Tracks l n u P := by
  refine .of_coeffB hg hh hb ha haev fun i => ?_
  simp only [Page.coeffB, hn, hn']
  refine (hg.jet.prod hb.jet).post (fun x => (EAlg.mat x.1.1).det ≠ 0)
    (fun x => linB x.1 x.2 i) (fun x hx => ?_) hnd hnev
  have hd := linB_cd (x := x) (k := n) contDiffAt_fst contDiffAt_snd hx
  exact contDiffAt_pi.mp hd i

/-! ## Flux at the reference page

Subprincipal symmetry, including the terms coming from localization.
-/

namespace Page

private lemma pd_coat (w : ℕ) (f : V 4 → RM) (i : Slot)
    (hf : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x)
    (y : V 4) :
    pd i (fun t => coat w (wrap t) • f (wrap t)) y =
      pd i (coat w) (wrap y) • f (wrap y) + coat w (wrap y) • pd i f (wrap y) := by
  let hc := mask_coat w
  change pd i (wrapFun (coat w • f)) y = _
  rw [(hc.short.smul_left f).pd_wrap]
  by_cases h : wrap y = 0
  · simp [wrapFun, h, hc.at_zero, (hc.pd i).at_zero]
    exact ((hc.annular.smul_left f).ev_zero.pd_eq).trans pd_zero
  · exact pd_smul (hc.smooth.contDiffAt.differentiableAt (by simp)) (hf _ h)

private lemma coat_sym {A : Slot → Slot → V 4 → RM}
    {B : Slot → V 4 → RM} (w : ℕ)
    (hd : ∀ i j x, x ≠ 0 → DifferentiableAt ℝ (A i j) x)
    (ha : ∀ i j x, x ≠ 0 → (A i j x)ᵀ = A j i x)
    (hb : ∀ j x, x ≠ 0 →
      B j x + (B j x)ᵀ = ∑ i, rpd i (A i j + A j i) x) :
    let D : DiffOp :=
      ⟨fun i j y => coat w (wrap y) • A i j (wrap y),
       fun j y => (coat w (wrap y) / rad (wrap y)) • B j (wrap y) +
         ∑ i, pd i (coat w) (wrap y) • A i j (wrap y)⟩
    (∀ z : Phase, star (D.top z) = D.top z) ∧
    (∀ z : Phase, star (D.sub z) = D.sub z) := by
  intro D
  constructor
  · intro z
    apply D.star_top
    intro i j
    simp only [D, transpose_smul]
    by_cases hx : wrap z.1 = 0
    · rw [hx, (mask_coat w).at_zero, zero_smul, zero_smul]
    · rw [ha i j _ hx]
  · intro z
    apply D.star_sub
    intro j
    have hm := mask_coat w
    simp only [DiffOp.divA, D, pd_coat w _ _ (hd _ _)]
    generalize wrap z.1 = x
    by_cases hx : x = 0
    · simp [hx, hm.at_zero, fun i => (hm.pd i).at_zero]
    simp only [transpose_add, transpose_smul, transpose_sum, ha _ _ _ hx]
    rw [add_add_add_comm, ← smul_add, hb _ _ hx, Finset.smul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rpd, smul_smul, div_mul_cancel₀ _ (rad_pos_iff.mpr hx).ne',
      pd_add (hd _ _ _ hx) (hd _ _ _ hx), smul_add]
    abel

lemma flux [API] {g : Tensor} {b : BlockField}
    (hv : ∀ x, x ≠ 0 → Fiber.Valid (g x) (b x))
    (hg : IsCd 1 g) (hb : IsCd 1 b) (c : Config) :
    ((Page.mk g 0 b none).model c).Flux := by
  let P : Page := ⟨g, 0, b, none⟩
  have he : P.met = g := add_zero _
  have ha : P.Aligned := by unfold Aligned; rw [he]; exact hv
  suffices (∀ z, star ((P.diff c).top z) = (P.diff c).top z) ∧
      (∀ z, star ((P.diff c).sub z) = (P.diff c).sub z) from
    ⟨fun _ hz => product ha hz, fun z _ => star_v ha z, this.1, this.2⟩
  unfold diff coeffA coeffB
  rw [he]
  apply coat_sym (A := fun i j x => linA (g x) (b x) i j)
    (B := fun j x => linB (rj1 g x) (rj1 b x) j)
  · intro i j x hx
    have e := linA_cd (hg.contDiffAt hx) (hb.contDiffAt hx) (hv x hx).nd
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp e i) j).differentiableAt (by simp)
  · intro i j x hx
    exact transpose_linA (hv x hx).nd _ _ _
  · intro j x hx
    exact API.linB_sym (hv x hx).nd
      ((hg.contDiffAt hx).differentiableAt (by simp))
      ((hb.contDiffAt hx).differentiableAt (by simp)) _

end Page

/-! ## Uniform selection of the propagation time, width and aperture -/

def Page.track (P : Page) (c : Config) (e : Bool) (z : Phase) : ℝ → Phase :=
  ray (fun _ => (P.model c).speed (c.time e)) 0 z

def Page.carry (P : Page) (c : Config) (e : Bool) (z : Phase) : ℝ → CM :=
  rayAmp (fun _ => (P.model c).speed (c.time e)) (fun _ => (P.model c).growth (c.time e)) 0 z

/-- The pointwise test on the centered (unit frequency) slice. -/
def Transfer (P : Page) (c : Config) (s d : ℝ) : Prop :=
  ∀ e, ∀ z ∈ center c.w,
    opn (P.last c s (P.track c e z 1) * P.carry c e z 1 * P.first c s e z) ≤ d

open Ultra

lemma Model.Smooth.ham {m : Model} (h : m.Smooth k) (hk : 1 ≤ k) (T : ℝ) :
    Hamilton univ k (fun _ => m.speed T) :=
  ⟨isOpen_univ, isPreconnected_univ, hk, (h.p.const_smul _).path⟩

lemma Model.Smooth.path {m : Model} (h : m.Smooth k) (T : ℝ) :
    HPath univ k 0 (fun _ => m.growth T) :=
  (h.rate.const_smul _).path

private lemma Page.Tracks.ray {u : α → Page}
    (h : Tracks l 4 u P) (e : Bool) (z : Phase) (hz : z ∈ center c.w) :
    (P.model c).Ray (c.time e) (P.track c e z) (P.carry c e z) := by
  have hm := (h.model c).smooth
  have hh := hm.ham (by decide) (c.time e)
  have h0 := mem_univ (0 : ℝ)
  have hn := Fiber.ne_of_unit hz.2
  exact ⟨fun _ => hh.ray_ne h0 hn (mem_univ _),
    fun _ => hh.ray_deriv h0 hn (mem_univ _),
    fun _ => hh.amp_deriv (hm.path _) h0 hn (mem_univ _), rayAmp_self ..⟩

private lemma Page.Tracks.cast_limit {u : α → Page}
    (h : Tracks l 4 u P) (e : Bool) {z : α → Phase} {Z : Phase}
    (hZ : Z ∈ center c.w) (hz : Tendsto z l (𝓝 Z)) :
    Tendsto (fun i => (u i).track c e (z i) 1) l (𝓝 (P.track c e Z 1)) ∧
    Tendsto (fun i => (u i).carry c e (z i) 1) l (𝓝 (P.carry c e Z 1)) := by
  have hm := h.model c
  have hh := hm.smooth.ham (by decide) (c.time e)
  have h0 := mem_univ (0 : ℝ)
  have h1 := mem_univ (1 : ℝ)
  have hn := Fiber.ne_of_unit hZ.2
  have hz' : Tendsto (fun i => (0, z i, 1)) l (𝓝 ((0:ℝ), Z, (1:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (hz.prodMk_nhds tendsto_const_nhds)
  have hp (t) (_ : t ∈ uIcc 0 1) :
      TendsCAt 4 l (fun i x => ((u i).model c).speed (c.time e) x.2)
        (fun x => (P.model c).speed (c.time e) x.2) (t, P.track c e Z t) :=
    tendsCAt_id.snd.andThen ((hm.p.const_smul _).tends (hh.ray_ne h0 hn (mem_univ _)))
  refine ⟨(hh.tendsCAt_ray h0 hn h1 hp).tendsto_apply hz',
    (hh.tendsCAt_amp h0 hn h1 hp ?_).tendsto_apply hz'⟩
  exact fun _ _ => tendsCAt_id.snd.andThen
    ((hm.rate.const_smul _).tends (hh.ray_ne h0 hn (mem_univ _)))

structure Roster (k : ℕ) (K : Set Page) : Prop where
  compact {u : UIdx → Page} : (∀ i, u i ∈ K) → ∃ P ∈ K, Tracks uf 4 u P
  carrier : ∃ S : Set (Ten ℝ × Block), IsCompact S ∧ (∀ r ∈ S, Fiber.Valid r.1 r.2) ∧
    ∀ P ∈ K, ∀ x, x ≠ 0 → P.atFiber x ∈ S
  fixed : ∀ P ∈ K, Tracks uf 4 (fun _ => P) P
  damping : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ K, ∃ Ω, Insured P k c C Ω

lemma Roster.smooth {K : Set Page} (h : Roster k K) (P) (hP : P ∈ K) (c : Config) :
    (P.model c).Smooth 0 :=
  (((h.fixed P hP).of_le (show 0+1 ≤ 4 by decide)).model c).smooth

private lemma take_limit {A : Type} [TopologicalSpace A] {S : Set A} (hc : IsCompact S)
    (l : Ultrafilter UIdx) (f : UIdx → A) (hf : ∀ i, f i ∈ S) :
    ∃ x ∈ S, Tendsto f l (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds'.mp hc (l.map f) (show ∀ᶠ i in l, f i ∈ S from .of_forall hf)

private lemma mask_contra {l : Filter UIdx} [NeBot l] {d Q A : ℝ} {μ q a : UIdx → ℝ}
    (hd : 0 < d) (hμ : Tendsto μ l (𝓝 0)) (hp : ∀ i, 0 < μ i)
    (hq : Tendsto q l (𝓝 Q)) (ha : Tendsto a l (𝓝 A))
    (hc : Q = 0 → A < d) (he : ∀ᶠ i in l, d < mask (μ i) (q i) * a i) : False := by
  by_cases h : Q = 0
  · obtain ⟨i, hi, hlt⟩ := (he.and (ha.eventually (gt_mem_nhds (hc h)))).exists
    exact hi.not_ge ((mul_le_mul_of_nonneg_left (le_of_lt hlt) (mask_nonneg ..)).trans
      (mul_le_of_le_one_left hd.le (mask_le_one (hp i) _)))
  · have hm := (mask_tendsto hμ hq h).mul ha
    rw [zero_mul] at hm
    obtain ⟨_, hi, hlt⟩ := (he.and (hm.eventually (gt_mem_nhds hd))).exists
    exact hi.not_gt hlt

private lemma aperture {K : Set Page} {d : ℝ} (hb : Roster k K)
    (hc : c.Valid) (hw : RayMargin c v) (hp : ∀ P ∈ K, Prepared P c k v b C)
    (hd : 0 < d) (hed : b^2 * (C * Real.exp (-c.c * c.T)) < d) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ P ∈ K, ∀ s ∈ Icc 0 (k : ℝ), Transfer P {c with μ} s d := by
  let l := ultra
  obtain ⟨μ, hμ, tμ⟩ : ∃ μ : UIdx → ℝ, (∀ i, 0 < μ i) ∧ Tendsto μ l (𝓝 0) := by
    obtain ⟨f, _, h, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    exact ⟨f ∘ @UIdx.index, fun _ => h _, t.comp (tendsto_atTop.2 ev_index)⟩
  by_contra! hn
  have hn' (i : UIdx) : ∃ P ∈ K, ∃ s ∈ Icc 0 (k : ℝ), ∃ e, ∃ z ∈ center c.w,
      d < mask (μ i) (P.q (P.track c e z 1)) *
        P.price c s e z (P.track c e z 1) (P.carry c e z 1) := by
    obtain ⟨P, hP, s, hs, ha⟩ := hn _ (hμ i)
    unfold Transfer at ha
    push Not at ha
    obtain ⟨e, z, hz, hi⟩ := ha
    let c' := {c with μ := μ i}
    have hP' := hp P hP
    have hp' : Prepared P c' k v b C :=
      ⟨hP'.smooth, hP'.speed_nonneg, hP'.speed, hP'.fibers, hP'.insured, hP'.c_nonneg⟩
    have he := transfer_mask hp' ⟨hc.time, hc.threshold, hμ i⟩ hw
      (e := e) (r := P.track c' e z) (R := P.carry c' e z) ((hb.fixed _ hP).ray (c := c) e z hz)
      (by rw [track, ray_self]; exact hz) s
    rw [show P.track c' e z 0 = z from ray_self ..] at he
    exact ⟨P, hP, s, hs, e, z, hz, hi.trans_le he⟩
  choose p hpK s hs e z hz hf using hn'
  clear hn
  obtain ⟨P, hP, tr⟩ := hb.compact hpK
  obtain ⟨S, hS, ts⟩ := take_limit isCompact_Icc l s hs
  obtain ⟨Z, hZ, tz⟩ := take_limit (compact_center _) l z hz
  obtain ⟨E, _, te⟩ := take_limit isCompact_univ l e (fun _ => mem_univ _)
  have hr := (hb.fixed _ hP).ray (c := c) E Z hZ
  have h₀ : P.track c E Z 0 ∈ center c.w := by rwa [track, ray_self]
  have h₁ := inside (hp _ hP) hc hw hr h₀ (right_mem_Icc.mpr zero_le_one)
  obtain ⟨tz', tm⟩ := tr.cast_limit E hZ tz
  obtain ⟨tq, ta⟩ := tr.price_tendsto hc tz (mem_around.mp hZ.1).1
    (Fiber.ne_of_unit hZ.2) tz' (mem_around.mp h₁).1 (hr.ne _) tm ts E
  refine mask_contra hd tμ hμ tq ta ?_ ?_
  · intro hq
    have he := price_cone (hp P hP) hc hw hr h₀ hS hq
    rw [show P.track c E Z 0 = Z from ray_self ..] at he
    exact he.trans_lt hed
  · have te' : ∀ᶠ i in l, e i = E :=
      te.eventually (show ∀ᶠ x in 𝓝 E, x = E by simp [nhds_discrete])
    filter_upwards [te'] with i hi
    rw [← hi]
    exact hf i

private lemma choose_time {v c δ : ℝ} (hv : 0 ≤ v) (hc : 0 < c) (hδ : 0 < δ)
    (b C : ℝ) :
    ∃ (w : ℕ) (T : ℝ), 0 < T ∧ T * v + (8 + 1) ≤ depth w / 2 ∧
      b^2 * (C * Real.exp (-c * T)) < δ / (w + 1) := by
  let d := 8 * v + 1
  have hd : 0 < d := by unfold d; positivity
  have hm := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c/d) (div_pos hc hd)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  simp only [Function.comp_def, Real.rpow_one] at hm
  have h := hm.const_mul (b^2 * C)
  rw [mul_zero] at h
  obtain ⟨w, hw⟩ := (h.eventually (gt_mem_nhds hδ)).exists
  refine ⟨w, (w+1)/d, by positivity, ?_, ?_⟩
  · have hle : ((w:ℝ)+1)/d*v ≤ (w+1)/8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num)]
      unfold d
      linarith only [Nat.cast_nonneg (α := ℝ) w]
    rarith [Nat.cast_nonneg (α := ℝ) w, hle, div_two_le_depth w]
  · rw [lt_div_iff₀ (by positivity),
      show -c * (((w:ℝ)+1)/d) = -(c/d) * (w+1) by ring]
    exact lt_of_eq_of_lt (by ring) hw

theorem Roster.choose {K : Set Page} {δ : ℝ} (h : Roster k K) (hδ : 0 < δ)
    (st : Stencil 4) :
    ∃ c : Config, c.Valid ∧ c.stencil = st ∧
      ∀ P ∈ K, ∀ s ∈ Icc 0 (k : ℝ), Transfer P c s (δ / (c.w + 1)) := by
  obtain ⟨S, hS, hfv, hK⟩ := h.carrier
  obtain ⟨b, _, hf⟩ := Fiber.compact_bounds hS hfv
  obtain ⟨v, hv, hspeed⟩ := Page.speed_bound (hS.image continuous_fst)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hfv x hx).nd)
  obtain ⟨a, C, ha, hC, ham⟩ := h.damping
  obtain ⟨w, T, hT, hw, hδ'⟩ := choose_time hv ha hδ b C
  let c : Config := ⟨w, T, a, 1, st⟩
  have hp (P : Page) (hP : P ∈ K) : Prepared P c k v b C :=
    ⟨h.smooth P hP c, hv,
      hspeed P c (fun x hx => ⟨_, hK P hP x hx, rfl⟩) (h.smooth P hP c).p,
      fun x hx => hf _ (hK P hP x hx), ham P hP, hC.le⟩
  obtain ⟨μ, hμ, htr⟩ := aperture h (c := c) ⟨hT, ha, one_pos⟩ hw hp (by positivity) hδ'
  exact ⟨{c with μ}, ⟨hT, ha, hμ⟩, rfl, htr⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
