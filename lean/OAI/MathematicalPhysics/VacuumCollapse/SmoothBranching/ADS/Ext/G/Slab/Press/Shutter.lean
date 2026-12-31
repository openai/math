module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Radial
import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Shutter the wall

For the averaging parameter, ordinary translations would risk crossing
the wall; we want still to be able to change variables much as for translations,
with uniform normalization in wall-adapted coordinates.

Encode a point of the spatial body by its normal multiplied by wall depth.
Translate in these coordinates by depth times the parameter. This extends
smoothly including to zero depth (even though we do not average there), admits a
smooth inverse, and has explicit Jacobian determinant in the parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Bill Ax Cal Ultra Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Shutter
open SmoothBranching.Extensions

/-! ## Encoding -/

def normal (x : X4) := dir (sp x)
def depth (x : X4) := Real.pi / 2 - srad x
def code (x : X4) := tx (x 0) (depth x • normal x)

def Blue (x : X4) : Prop := 0 < srad x ∧ 0 < depth x

variable {x y : X4}

theorem jac_eq {f : X4 → X4} (hf : DifferentiableAt ℝ f x) :
    Jac f x = LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (fun t => f t i) x _ = _
  rw [fderiv_apply hf]
  rfl

theorem det_eq {f : X4 → X4} (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).det = (Jac f x).det := by
  rw [jac_eq hf, LinearMap.det_toMatrix']

theorem det_comp {f g : X4 → X4} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ (g ∘ f) x).det = (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det := by
  rw [fderiv_comp x hg hf]
  exact LinearMap.det_comp (fderiv ℝ g (f x)).toLinearMap (fderiv ℝ f x).toLinearMap

theorem cd_depth (h : 0 < srad x) : ContDiffAt ℝ ∞ depth x :=
  contDiffAt_const.sub (cd_srad h.ne')

theorem cd_normal (h : 0 < srad x) : ContDiffAt ℝ ∞ normal x :=
  (contDiffAt_dir (sp_ne h.ne')).comp x (spCLM 3).contDiff.contDiffAt

theorem cd_code (h : 0 < srad x) : ContDiffAt ℝ ∞ code x :=
  (contDiff_apply ..).contDiffAt.tx ((cd_depth h).smul (cd_normal h))

theorem Blue.nhds (h : Blue x) : ∀ᶠ u in 𝓝 x, Blue u :=
  (continuous_srad.continuousAt.eventually (lt_mem_nhds h.1)).and
    ((cd_depth h.1).continuousAt.eventually (lt_mem_nhds h.2))

theorem radial (h : 0 < srad x) : SmoothBranching.rad (normal x) = 1 :=
  rad_dir (sp_ne h.ne')

/-- Polar reconstruction. -/
def ray (t r : ℝ) (n : X3) := tx t (r • n)

theorem ray_id (x : X4) : ray (x 0) (srad x) (normal x) = x := by
  change tx (x 0) (SmoothBranching.rad (sp x) • dir (sp x)) = _
  rw [rad_smul_dir, tx_sp]

theorem ext_ray (ht : x 0 = y 0) (hr : srad x = srad y) (hn : normal x = normal y) : x = y :=
  (ray_id x).symm.trans (by rw [ht, hr, hn, ray_id])

theorem ray_rad {t r : ℝ} {n : X3} (hr : 0 < r) (hn : SmoothBranching.rad n = 1) :
    srad (ray t r n) = r := by
  change SmoothBranching.rad (sp _) = _
  rw [ray, sp_tx, rad_smul, hn, mul_one, abs_of_pos hr]

theorem ray_normal {t r : ℝ} {n : X3} (hr : 0 < r) (hn : SmoothBranching.rad n = 1) :
    normal (ray t r n) = n := by
  rw [normal, ray, sp_tx, dir_smul hr]
  simpa [hn] using rad_smul_dir n

namespace Blue

variable (h : Blue x)
include h

theorem radius : srad (code x) = depth x := ray_rad h.2 (radial h.1)

theorem depth_code : depth (code x) = srad x := by
  rw [depth, h.radius, depth, sub_sub_cancel]

theorem enc : Blue (code x) :=
  ⟨h.radius.symm ▸ h.2, h.depth_code.symm ▸ h.1⟩

theorem normal_code : normal (code x) = normal x := ray_normal h.2 (radial h.1)

theorem twice : code (code x) = x := by
  change ray (x 0) _ _ = _
  rw [h.depth_code, h.normal_code, ray_id]

theorem inj (h' : Blue y) (e : code x = code y) : x = y :=
  h.twice.symm.trans (by rw [e, h'.twice])

end Blue

def profile : Profile where
  H r := (Real.pi/2 - r) / r
  V _ := -1

theorem smooth_profile {r : ℝ} (hr : r ≠ 0) : profile.Smooth r where
  cd := (eventually_ne_nhds hr).mono fun _ h =>
    (contDiffAt_const.sub contDiffAt_id).div contDiffAt_id h
  slope := by
    apply ((hasDerivAt_id' r).const_sub (Real.pi/2)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hr] with u hu
    exact mul_div_cancel₀ _ hu

theorem code_eq : code = profile.act := by
  funext x
  simp [code, normal, dir, Profile.act, depth, profile, srad, div_eq_mul_inv, smul_smul]

theorem code_det (h : 0 < srad x) :
    (fderiv ℝ code x).det = - (depth x / srad x)^2 := by
  rw [det_eq ((cd_code h).differentiableAt (by simp)), code_eq,
    (smooth_profile h.ne').jac h.ne', Profile.mat, Polar.det _ _ _ h.ne']
  simp [profile, depth]

/-! ## Wall-adapted shifts -/

def widen (x a : X4) := SmoothBranching.rad (normal x + sp a)

def aim (x a : X4) := Real.pi/2 - depth x * widen x a

def go (x a : X4) := ray (x 0 + a 0) (aim x a) (dir (normal x + sp a))

def radicand (y a : X4) :=
  (normal y ⬝ᵥ sp a)^2 + (1 - sp a ⬝ᵥ sp a)

def catchment (y a : X4) := (normal y ⬝ᵥ sp a) + √(radicand y a)

def target (y a : X4) := Real.pi/2 - depth y / catchment y a

def back (y a : X4) :=
  ray (y 0 - a 0) (target y a) (catchment y a • normal y - sp a)

variable {a : X4}

theorem widen_low (h : 0 < srad x) (a : X4) :
    1 - srad a ≤ widen x a := by
  rw [sub_le_iff_le_add]
  simpa [widen, srad, radial h, rad_neg] using rad_add_le (normal x + sp a) (-sp a)

theorem widen_pos (h : 0 < srad x) (ha : srad a < 1) :
    0 < widen x a := (sub_pos.mpr ha).trans_le (widen_low h a)

theorem radicand_big (y : X4) (ha : srad a < 1) :
    (normal y ⬝ᵥ sp a)^2 < radicand y a := by
  rw [radicand, ← rad_sq]
  have : SmoothBranching.rad (sp a)^2 < 1 := pow_lt_one₀ (rad_nonneg _) ha (by decide)
  rarith [this]

theorem radicand_pos (y : X4) (ha : srad a < 1) : 0 < radicand y a :=
  (sq_nonneg _).trans_lt (radicand_big y ha)

theorem catchment_pos (y : X4) (ha : srad a < 1) : 0 < catchment y a :=
  neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact radicand_big y ha))

theorem catchment_eq (h : 0 < srad y) (ha : srad a < 1) {l : ℝ} (hl : 0 < l) :
    SmoothBranching.rad (l • normal y - sp a) = 1 ↔ l = catchment y a := by
  have d := (rad_sq (normal y)).symm
  rw [radial h, one_pow] at d
  have e : SmoothBranching.rad (l • normal y - sp a)^2 =
      (l - catchment y a) * (l + (√(radicand y a) - normal y ⬝ᵥ sp a)) + 1 := by
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_comm (sp a) (normal y), d]
    simp only [catchment, smul_eq_mul]
    have hz := Real.sq_sqrt (radicand_pos y ha).le
    unfold radicand at hz ⊢
    rarith [hz]
  rw [← sq_eq_sq₀ (rad_nonneg _) zero_le_one, one_pow, e,
     add_eq_right, mul_eq_zero, or_iff_left, sub_eq_zero]
  exact (add_pos hl (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (radicand_big y ha)))).ne'

/-- Graph of the shift. -/
structure Slide (x a y : X4) : Prop where
  small : srad a < 1
  left : 0 < srad x
  right : 0 < srad y
  time : y 0 = x 0 + a 0
  depths : depth y = depth x * widen x a
  axis : widen x a • normal y = normal x + sp a

namespace Slide

variable (s : Slide x a y)
include s

theorem pos : 0 < widen x a := widen_pos s.left s.small

theorem width : widen x a = catchment y a :=
  (catchment_eq s.right s.small s.pos).mp (by rw [s.axis, add_sub_cancel_right, radial s.left])

theorem aims : aim x a = srad y := by
  rw [aim, ← s.depths, depth, sub_sub_cancel]

theorem targets : target y a = srad x := by
  rw [target, ← s.width, s.depths, mul_div_cancel_right₀ _ s.pos.ne', depth, sub_sub_cancel]

theorem goes : go x a = y := by
  rw [go, ← s.time, s.aims, ← s.axis, dir_smul s.pos]
  have : dir (normal y) = normal y := dir_dir _
  rw [this, ray_id]

theorem backs : back y a = x := by
  rw [back, s.time, add_sub_cancel_right, s.targets, ← s.width, s.axis, add_sub_cancel_right, ray_id]

theorem blue (h : Blue x) : Blue y := ⟨s.right, by rw [s.depths]; exact mul_pos h.2 s.pos⟩

theorem blue' (h : Blue y) : Blue x :=
  ⟨s.left, pos_of_mul_pos_left (s.depths ▸ h.2) s.pos.le⟩

end Slide

theorem slide_go (h : 0 < srad x) (ha : srad a < 1) (hr : 0 < aim x a) :
    Slide x a (go x a) := by
  have hn := rad_dir (rad_pos_iff.mp (widen_pos h ha))
  refine ⟨ha, h, by rwa [go, ray_rad hr hn], rfl, ?_, ?_⟩
  · rw [depth, go, ray_rad hr hn, aim, sub_sub_cancel]
  · rw [go, ray_normal hr hn, widen, rad_smul_dir]

theorem slide_back (h : 0 < srad y) (ha : srad a < 1) (hr : 0 < target y a) :
    Slide (back y a) a y := by
  have hp := catchment_pos y ha
  have hn := (catchment_eq h ha hp).mpr rfl
  have en : normal (back y a) + sp a = catchment y a • normal y := by
    rw [back, ray_normal hr hn, sub_add_cancel]
  have eq : widen (back y a) a = catchment y a := by
    rw [widen, en, rad_smul, abs_of_pos hp, radial h, mul_one]
  refine ⟨ha, by rwa [back, ray_rad hr hn], h, (sub_add_cancel ..).symm, ?_, by rw [eq, en]⟩
  symm
  rw [eq, depth, back, ray_rad hr hn, target, sub_sub_cancel, div_mul_cancel₀ _ hp.ne']

theorem widen_zero (h : 0 < srad x) : widen x 0 = 1 := by simp [widen, radial h]

theorem slide_zero (h : 0 < srad x) : Slide x 0 x :=
  ⟨by simp [srad], h, h, by simp, by simp [widen_zero h], by simp [widen_zero h]⟩

theorem cd_widen (h : 0 < srad x) (ha : srad a < 1) :
    ContDiffAt ℝ ∞ (Function.uncurry widen) (x,a) :=
  (contDiffAt_rad (rad_pos_iff.mp (widen_pos h ha))).comp (x,a)
    (((cd_normal h).comp (x,a) contDiffAt_fst).add
      ((spCLM 3).contDiff.contDiffAt.comp (x,a) contDiffAt_snd))

theorem cd_aim (h : 0 < srad x) (ha : srad a < 1) :
    ContDiffAt ℝ ∞ (Function.uncurry aim) (x,a) :=
  contDiffAt_const.sub (((cd_depth h).comp (g := depth) (x,a) contDiffAt_fst).mul (cd_widen h ha))

theorem cd_go (h : 0 < srad x) (ha : srad a < 1) :
    ContDiffAt ℝ ∞ (Function.uncurry go) (x,a) := by
  have ht : ContDiffAt ℝ ∞ (fun p : X4 × X4 => p.1 0 + p.2 0) (x,a) := by fun_prop
  exact ht.tx ((cd_aim h ha).smul (
    (contDiffAt_dir (rad_pos_iff.mp (widen_pos h ha))).comp (x,a)
      (((cd_normal h).comp (x,a) contDiffAt_fst).add
        ((spCLM 3).contDiff.contDiffAt.comp (x,a) contDiffAt_snd))))

theorem Slide.nhds (s : Slide x a y) :
    ∀ᶠ p : X4 × X4 in 𝓝 (x,a), Slide p.1 p.2 (go p.1 p.2) := by
  have h : 0 < Function.uncurry aim (x,a) := s.right.trans_eq s.aims.symm
  filter_upwards [(continuous_srad.comp continuous_fst).continuousAt.eventually
    (lt_mem_nhds s.left), (continuous_srad.comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds s.small), (cd_aim s.left s.small).continuousAt.eventually (lt_mem_nhds h)]
    with p hp ha hr
  exact slide_go hp ha hr

/-! ## The box chart

For base point `x` and scale `δ`, we use the chart
`u ↦ go x (δ • u)`. In encoded coordinates it is affine.
-/

def scale (d : ℝ) : X4 →L[ℝ] X4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => tx (x 0) (d • sp x)
    map_add' := by intros; simp [sp_add, tx_add]
    map_smul' := by intros; simp [sp_smul, smul_comm d, tx_smul] }

theorem scale_eq (d : ℝ) (x : X4) :
    scale d x = tx (x 0) (d • sp x) := rfl

theorem scale_scale (d e : ℝ) (x : X4) :
    scale d (scale e x) = scale (d*e) x := by
  simp [scale_eq, smul_smul]

theorem scale_one (x : X4) : scale 1 x = x := by simp [scale_eq]

theorem scale_det (d : ℝ) : (scale d).det = d^3 := by
  have e : LinearMap.toMatrix' (scale d).toLinearMap =
      Matrix.diagonal (fun i => if i = 0 then 1 else d) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change scale d _ _ = _
    cases i using Fin.cases <;> simp [scale_eq, sp, Pi.single_apply, eq_comm]
  change LinearMap.det (scale d).toLinearMap = _
  rw [← LinearMap.det_toMatrix', e, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

theorem Slide.code_eq (s : Slide x a y) :
    code y = code x + scale (depth x) a := by
  rw [code, s.time, s.depths, ← smul_smul, s.axis, smul_add, tx_add]
  rfl

structure Box where
  x : X4
  δ : ℝ

namespace Box

def U (p : Box) (u : X4) := go p.x (p.δ • u)
def W (p : Box) (u : X4) := widen p.x (p.δ • u)

def read (p : Box) (x : X4) := p.δ⁻¹ • scale (depth p.x)⁻¹ (code x - code p.x)

def vol (p : Box) (u : X4) :=
  p.δ^4 * depth p.x * (srad (p.U u) / p.W u)^2

structure Open (p : Box) (u : X4) : Prop where
  pos : 0 < p.δ
  base : Blue p.x
  slide : Slide p.x (p.δ • u) (p.U u)

variable {p : Box} {u : X4}

theorem cd_read (p : Box) (h : 0 < srad x) : ContDiffAt ℝ ∞ p.read x :=
  by unfold read; have := cd_code h; fun_prop

theorem code_read (hp : Blue p.x) (hδ : 0 < p.δ) (x : X4) :
    code p.x + scale (depth p.x) (p.δ • p.read x) = code x := by
  rw [read, smul_inv_smul₀ hδ.ne', scale_scale, mul_inv_cancel₀ hp.2.ne', scale_one,
    add_sub_cancel]

namespace Open

variable (h : p.Open u)
include h

theorem blue : Blue (p.U u) := h.slide.blue h.base

theorem width : 0 < p.W u := h.slide.pos

theorem left : p.read (p.U u) = u := by
  rw [read, h.slide.code_eq, add_sub_cancel_left, scale_scale,
    inv_mul_cancel₀ h.base.2.ne', scale_one, inv_smul_smul₀ h.pos.ne']

omit h in
theorem right (hp : p.Open (p.read x)) (hx : Blue x) : p.U (p.read x) = x :=
  hp.blue.inj hx (hp.slide.code_eq.trans (code_read hp.base hp.pos x))

theorem cd : ContDiffAt ℝ ∞ p.U u :=
  (cd_go h.base.1 h.slide.small).comp (f := fun v => (p.x, p.δ • v)) u (by fun_prop)

theorem nhds : ∀ᶠ w in 𝓝 u, p.Open w := by
  have hc : ContinuousAt (fun v : X4 => (p.x, p.δ • v)) u := by fun_prop
  filter_upwards [hc.eventually h.slide.nhds] with v hv
  exact ⟨h.pos, h.base, hv⟩

theorem comp : p.U =ᶠ[𝓝 u]
    code ∘ (fun v => code p.x + (p.δ • scale (depth p.x)) v) := by
  filter_upwards [h.nhds] with v hv
  change _ = code (code p.x + p.δ • scale (depth p.x) v)
  rw [← map_smul, ← hv.slide.code_eq, hv.blue.twice]

theorem det : (fderiv ℝ p.U u).det = -p.vol u := by
  let L := p.δ • scale (depth p.x)
  have he : code p.x + L u = code (p.U u) := by
    change code p.x + p.δ • scale (depth p.x) u = _
    rw [← map_smul, ← h.slide.code_eq]
  have hg : 0 < srad (code p.x + L u) := he.symm ▸ h.blue.enc.1
  have hl := L.hasFDerivAt (x := u) |>.const_add (code p.x)
  have hd : L.det = p.δ^4 * depth p.x^3 := by
    change LinearMap.det (p.δ • (scale _).toLinearMap) = _
    rw [LinearMap.det_smul, ← scale_det]
    simp [X4]
  rw [h.comp.fderiv_eq, det_comp (f := fun x => code p.x + L x)
    ((cd_code hg).differentiableAt (by simp)) hl.differentiableAt,
    hl.fderiv, hd, code_det hg, he, h.blue.depth_code, h.blue.radius, h.slide.depths, vol, W]
  have := h.base.2
  have := h.slide.pos
  field_simp

theorem pos_vol : 0 < p.vol u :=
  mul_pos (mul_pos (pow_pos h.pos _) h.base.2) (pow_pos (div_pos h.blue.1 h.width) _)

theorem det_abs : |(fderiv ℝ p.U u).det| = p.vol u := by
  rw [h.det, abs_neg, abs_of_pos h.pos_vol]

end Open

/-- Translation and its inverse in encoded coordinates. -/
def B (p : Box) (u θ : X4) := u + scale (p.W u) θ
def S (p : Box) (u v : X4) := scale (p.W u)⁻¹ (v - u)

theorem B_S (h : p.Open u) (v : X4) : p.B u (p.S u v) = v := by
  rw [B, S, scale_scale, mul_inv_cancel₀ h.width.ne', scale_one, add_sub_cancel]

theorem S_B (h : p.Open u) (θ : X4) : p.S u (p.B u θ) = θ := by
  rw [S, B, add_sub_cancel_left, scale_scale, inv_mul_cancel₀ h.width.ne', scale_one]

theorem compose (h : p.Open u) {θ : X4} (k : p.Open (p.B u θ))
    (s : Slide (p.U u) (p.δ • θ) y) :
    y = p.U (p.B u θ) := by
  apply (s.blue h.blue).inj k.blue
  rw [s.code_eq, h.slide.code_eq, k.slide.code_eq, B, smul_add, map_add,
    ← map_smul, scale_scale, h.slide.depths]
  exact add_assoc ..

end Box

end Shutter

/-! ## Inverting the radial map -/

open Shutter

namespace Rim

def Strip (a : Rim) (x : X4) : Prop :=
  srad x ∈ Set.Ioo (a.angle edge) (Real.pi/2)

def Desk (a : Rim) (y : X4) : Prop := sp y ∈ shell a.m

def Inside (a : Rim) (y : X4) : Prop := sp y ∈ exterior a.m

def unplace (a : Rim) := Function.invFunOn a.place {y | a.Inside y}

variable {a : Rim} {x y : X4}

theorem Inside.desk (hy : a.Inside y) : a.Desk y :=
  ⟨(lt_of_not_ge hy.2).le, le_of_lt hy.1⟩

theorem Desk.pos (hy : a.Desk y) : 0 < srad y := edge_pos.trans_le hy.1

theorem Strip.nhds (hx : a.Strip x) : ∀ᶠ v in 𝓝 x, a.Strip v :=
  continuous_srad.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)

namespace Frame

variable (h : a.Frame)
include h

theorem zone (hy : a.Desk y) : srad y ∈ a.zone :=
  (shell_iff h.pos _).mp hy

theorem inside : a.Inside y ↔ srad y ∈ Set.Ioo edge (2/a.m) := by
  change (0 < z _ _ ∧ ¬srad y ≤ edge) ↔ edge < srad y ∧ _
  rw [and_comm, not_le, z_eq, sub_pos, sq_lt_one_iff_abs_lt_one, lt_div_iff₀ h.pos,
    abs_of_nonneg (by have := h.pos; have := rad_nonneg (sp y); positivity)]
  apply and_congr_right
  intro _
  change a.m * srad y / 2 < 1 ↔ _
  constructor <;> intro H <;> rarith [H]

theorem nhds (hy : a.Inside y) : ∀ᶠ v in 𝓝 y, a.Inside v := by
  simp only [h.inside] at hy ⊢
  exact continuous_srad.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2)

theorem radius (hy : a.Desk y) : srad (a.place y) = a.angle (srad y) :=
  srad_place h.pos (h.node _ (h.zone hy)).hpos

theorem normal_place (hy : a.Desk y) : normal (a.place y) = normal y := by
  have := congrArg sp (dr_place h.pos (h.node _ (h.zone hy)).hpos)
  rwa [dr, dr, sp_tx, sp_tx] at this

theorem edge_pos' : 0 < a.angle edge := by
  rw [h.edge_angle]
  exact mul_pos h.pos (by rarith [h.start])

theorem positive (hy : a.Desk y) : 0 < srad (a.place y) :=
  h.edge_pos'.trans_le ((h.mono.monotoneOn ⟨le_rfl, h.mq.le⟩
    (h.zone hy) (h.zone hy).1).trans_eq (h.radius hy).symm)

theorem blue (hx : a.Strip x) : Blue x :=
  ⟨h.edge_pos'.trans hx.1, sub_pos.mpr hx.2⟩

theorem place (hy : a.Inside y) : a.Strip (a.place y) := by
  rw [Strip, h.radius hy.desk, ← h.wall_angle]
  have hz := h.zone hy.desk
  have hn := h.inside.mp hy
  exact ⟨h.mono ⟨le_rfl, h.mq.le⟩ hz hn.1, h.mono hz ⟨h.mq.le, le_rfl⟩ hn.2⟩

theorem left (hy : a.Inside y) : a.unplace (a.place y) = y := by
  have i : Set.InjOn a.place {y | a.Inside y} := by
    intro x hx z hz e
    have hx := Inside.desk hx
    have hz := Inside.desk hz
    apply ext_ray
    · exact mul_left_cancel₀ h.pos.ne' (show a.m * x 0 = a.m * z 0 from congrFun e 0)
    · apply h.mono.injOn (h.zone hx) (h.zone hz)
      rw [← h.radius hx, ← h.radius hz, e]
    · rw [← h.normal_place hx, ← h.normal_place hz, e]
  exact i.leftInvOn_invFunOn hy

theorem inverse (hx : a.Strip x) :
    a.Inside (a.unplace x) ∧ a.place (a.unplace x) = x := by
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo h.mq.le h.cont
    (show srad x ∈ _ by rw [h.wall_angle]; exact hx)
  let y := ray (x 0 / a.m) r (normal x)
  have hr' := edge_pos.trans hr.1
  have hn := radial (h.blue hx).1
  have ey : srad y = r := ray_rad hr' hn
  have hy : a.Inside y := h.inside.mpr (ey.symm ▸ hr)
  have e : a.place y = x :=
    ext_ray (mul_div_cancel₀ _ h.pos.ne')
      (by rw [h.radius hy.desk, ey, he])
      ((h.normal_place hy.desk).trans (ray_normal hr' hn))
  rw [← e, h.left hy]
  exact ⟨hy, rfl⟩

theorem smooth (hy : srad y ≠ 0) : ContDiffAt ℝ ∞ a.main.act y :=
  ((a.main_smooth hy h.pos.ne').act hy).self_of_nhds

theorem cd_place (hy : srad y ≠ 0) : ContDiffAt ℝ ∞ a.place y :=
  (contDiffAt_const (c := a.m)).smul (h.smooth hy)

theorem jac_place (hy : srad y ≠ 0) : Jac a.place y = a.m • a.main.mat y := by
  rw [← (a.main_smooth hy h.pos.ne').jac hy]
  have hp := (h.cd_place hy).differentiableAt (by simp)
  have hg := (h.smooth hy).differentiableAt (by simp)
  rw [jac_eq hp, jac_eq hg,
    show fderiv ℝ a.place y = _ from (hg.hasFDerivAt.const_smul a.m).fderiv]
  exact map_smul ..

theorem det_place (hy : srad y ≠ 0) :
    (Jac a.place y).det =
      a.m^4 * (a.main.V (srad y) * a.main.H (srad y)^2) := by
  rw [h.jac_place hy, Matrix.det_smul, Profile.mat, Polar.det _ _ _ hy, one_mul]
  simp

theorem det_pos (hy : a.Desk y) : 0 < (Jac a.place y).det := by
  have n := h.node _ (h.zone hy)
  rw [h.det_place hy.pos.ne']
  exact mul_pos (pow_pos h.pos _) (mul_pos (by rarith [n.radial]) (pow_pos n.hpos _))

theorem cd_unplace (hx : a.Strip x) : ContDiffAt ℝ ∞ a.unplace x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, a.Inside y ∧ a.place y = x := ⟨_, h.inverse hx⟩
  have hp := h.cd_place hy.desk.pos.ne'
  have hn : ∞ ≠ (0 : ℕ∞ω) := by simp
  have hd := hp.differentiableAt hn
  have hz : (fderiv ℝ a.place y).det ≠ 0 := by
    rw [det_eq hd]
    exact (h.det_pos hy.desk).ne'
  let L := ((fderiv ℝ a.place y).toLinearMap.equivOfDetNeZero hz).toContinuousLinearEquiv
  have hf : HasFDerivAt a.place (L : X4 →L[ℝ] X4) y := hd.hasFDerivAt
  have hs := hp.hasStrictFDerivAt' hf hn
  apply (hp.to_localInverse hf hn).congr_of_eventuallyEq
  rw [← hs.map_nhds_eq_of_equiv, EventuallyEq, eventually_map]
  filter_upwards [h.nhds hy, hs.eventually_left_inverse] with v hv hw
  exact (h.left hv).trans hw.symm

end Frame

/-! ## Seat and its section -/

def seat (a : Rim) (q y : X4) := back (a.place y) q

def sectionAt (a : Rim) (q x : X4) := a.unplace (go x q)

def J (a : Rim) (q : X4) := Jac (a.seat q)

def Sits (a : Rim) (q y : X4) : Prop := Slide (a.seat q y) q (a.place y)

structure Pass (a : Rim) (q x : X4) : Prop where
  frame : a.Frame
  slide : Slide x q (go x q)
  strip : a.Strip (go x q)

variable {q : X4}

namespace Pass

variable (h : a.Pass q x)
include h

theorem cd : ContDiffAt ℝ ∞ (Function.uncurry a.sectionAt) (q,x) :=
  (h.frame.cd_unplace h.strip).comp (q,x)
    ((cd_go h.slide.left h.slide.small).comp (q,x) (contDiffAt_snd.prodMk contDiffAt_fst))

theorem nhds : ∀ᶠ p : X4 × X4 in 𝓝 (q,x), a.Pass p.1 p.2 := by
  apply continuous_swap.continuousAt.eventually (p := fun p => a.Pass p.2 p.1)
  filter_upwards [h.slide.nhds, (cd_go h.slide.left h.slide.small).continuousAt.eventually
    h.strip.nhds] with p hp he
  exact ⟨h.frame, hp, he⟩

theorem inside : a.Inside (a.sectionAt q x) := (h.frame.inverse h.strip).1

theorem place : a.place (a.sectionAt q x) = go x q := (h.frame.inverse h.strip).2

theorem right : a.seat q (a.sectionAt q x) = x := by rw [seat, h.place, h.slide.backs]

end Pass

theorem Sits.left (s : a.Sits q y) (h : a.Frame) (hy : a.Inside y) :
    a.sectionAt q (a.seat q y) = y := by
  rw [sectionAt, s.goes, h.left hy]

theorem Sits.pass (s : a.Sits q y) (h : a.Frame) (hy : a.Inside y) :
    a.Pass q (a.seat q y) :=
  ⟨h, by rw [s.goes]; exact s, by rw [s.goes]; exact h.place hy⟩

theorem Sits.blue (s : a.Sits q y) (h : a.Frame) (hy : a.Inside y) :
    Blue (a.seat q y) :=
  s.blue' (h.blue (h.place hy))

theorem seat_time (a : Rim) (q y : X4) :
    a.seat q y 0 = a.m * y 0 - q 0 := rfl

end Rim

namespace Shutter

variable {x : X4}

theorem cd_sinc : ContDiff ℝ ω Real.sinc := by
  rw [Real.sinc_eq_dslope]
  exact analytic_dslope (by fun_prop)

def glaze (x : X4) := Real.sinc (depth x)

theorem scale_depth (x : X4) : depth x * glaze x = omegaR x := by
  rw [glaze, omegaR, ← Real.sin_pi_div_two_sub]
  change depth x * _ = Real.sin (depth x)
  rw [Real.sinc_apply]
  split
  · simp [*]
  · exact mul_div_cancel₀ _ ‹_›

theorem glaze_low (h : 0 ≤ depth x) : 1/2 ≤ glaze x := by
  rcases eq_or_lt_of_le h with e|e
  · rw [glaze, ← e, Real.sinc_zero]
    rarith
  · rw [glaze, Real.sinc_of_ne_zero e.ne', le_div_iff₀ e]
    have hx : depth x ≤ Real.pi/2 := sub_le_self _ (rad_nonneg _)
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ Real.pi_pos).mpr
      (by rarith [Real.pi_le_four])) h).trans (Real.mul_le_sin h hx)

theorem glaze_pos (h : 0 ≤ depth x) : 0 < glaze x := by rarith [glaze_low h]

theorem Blue.omega_pos (h : Blue x) : 0 < omegaR x :=
  (mul_pos h.2 (glaze_pos h.2.le)).trans_eq (scale_depth x)

end Shutter

namespace Rim

/-- Smooth depth ratio. -/
def veil (a : Rim) (q y : X4) :=
  a.ratio (srad y) * glaze (a.place y) * catchment (a.place y) q / glaze (a.seat q y)

/-- Compactified seat metric. -/
def compact (a : Rim) (g : X4 → M4) (q y : X4) :=
  ((a.veil q y)^2 / a.m^2) • ((a.J q y)ᵀ * g (a.seat q y) * a.J q y)

namespace Frame

variable {a : Rim} (h : a.Frame) {q y : X4}
include h

theorem depth_place (hy : a.Desk y) : 0 ≤ depth (a.place y) := by
  rw [depth, h.radius hy]
  exact sub_nonneg.mpr (h.angles (h.zone hy)).2

theorem depth_seat (hy : a.Desk y) (s : a.Sits q y) : 0 ≤ depth (a.seat q y) :=
  (mul_nonneg_iff_of_pos_right s.pos).mp (s.depths ▸ h.depth_place hy)

theorem veil_pos (hy : a.Desk y) (s : a.Sits q y) : 0 < a.veil q y :=
  div_pos (mul_pos (mul_pos (by rarith [(h.node _ (h.zone hy)).low])
    (glaze_pos (h.depth_place hy))) (catchment_pos _ s.small))
    (glaze_pos (h.depth_seat hy s))

theorem ratio_omega (hy : a.Desk y) :
    a.ratio (srad y) * omegaR (a.place y) = z a.m (sp y) := by
  rw [z_eq, omegaR, h.radius hy]
  rcases (h.node _ (h.zone hy)).cut with e|e
  · rw [a.ratio_hi e, a.angle_hi e]
    exact Round.den_cos _
  have hne : Real.cos (a.angle (srad y)) ≠ 0 := by rarith [e]
  rw [ratio, ite_eq_right hne, div_mul_cancel₀ _ hne]
  rfl

theorem veil_omega (hy : a.Desk y) (s : a.Sits q y) :
    a.veil q y * omegaR (a.seat q y) = z a.m (sp y) := by
  rw [← h.ratio_omega hy, ← scale_depth, ← scale_depth, s.depths, s.width, veil]
  have := glaze_pos (h.depth_seat hy s)
  field_simp

theorem seat_germ (hy : a.Desk y) :
    a.seat 0 =ᶠ[𝓝 y] a.place := by
  filter_upwards [((h.cd_place hy.pos.ne').continuousAt.eventually
    (continuous_srad.continuousAt.eventually (lt_mem_nhds (h.positive hy))))] with x hx
  exact (slide_zero hx).backs

theorem J_germ (hy : a.Desk y) :
    a.J 0 =ᶠ[𝓝 y] fun x => a.m • a.main.mat x := by
  filter_upwards [(h.seat_germ hy).eventuallyEq_nhds,
    continuous_srad.continuousAt.eventually_ne hy.pos.ne'] with x e hx
  have hg := (h.cd_place hx).differentiableAt (by simp)
  rw [J, ← h.jac_place hx, jac_eq hg, jac_eq (hg.congr_of_eventuallyEq e), e.fderiv_eq]

theorem compact_germ (g : X4 → M4) (hy : a.Desk y) :
    a.compact g 0 =ᶠ[𝓝 y] a.metric g := by
  have hg : ContinuousAt glaze (a.place y) :=
    Real.continuous_sinc.continuousAt.comp (cd_depth (h.positive hy)).continuousAt
  filter_upwards [h.seat_germ hy, h.J_germ hy,
    (h.cd_place hy.pos.ne').continuousAt.eventually
      (hg.eventually_ne (glaze_pos (h.depth_place hy)).ne')] with x e j hg
  have hc : catchment (a.place x) 0 = 1 := by simp [catchment, radicand]
  rw [compact, metric, Profile.cong, j, veil, e, hc, mul_one, mul_div_cancel_right₀ _ hg,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_assoc, ← pow_two, div_mul_cancel₀ _ (pow_ne_zero _ h.pos.ne')]

end Frame

/-! ## Weak tests in the seat -/

open MeasureTheory

def visit (a : Rim) (b : Box) (q u : X4) := a.sectionAt q (b.U u)

def locate (a : Rim) (b : Box) (q y : X4) := b.read (a.seat q y)

/-- Geometry parameters have been set up so we can use this box. -/
structure Route (a : Rim) (b : Box) (q : X4) (D : Set X4) (I : Set ℝ) : Prop where
  frame : a.Frame
  closed : IsCompact D
  times : IsOpen I
  clears (u : X4) (hu : u ∈ D) : b.Open u
  passes (u : X4) (hu : u ∈ D) : a.Pass q (b.U u)
  stamp (u : X4) (hu : u ∈ D) : a.visit b q u 0 ∈ I
  sits (y : X4) (hy : y ∈ region a.m I) : a.Sits q y
  regular (y : X4) (hy : y ∈ region a.m I) : ContDiffAt ℝ ∞ (a.seat q) y
  cdJ (y : X4) (hy : y ∈ region a.m I) : ContDiffAt ℝ ∞ (a.J q) y
  positive (y : X4) (hy : y ∈ region a.m I) : 0 < (a.J q y).det

open Classical in
def test (a : Rim) (b : Box) (q : X4) (I : Set ℝ) (χ : X4 → M4) (y : X4) :=
  if y ∈ region a.m I then (a.J q y)ᵀ * χ (a.locate b q y) * a.J q y else 0

namespace Route

variable {a : Rim} {b : Box} {q : X4} {D : Set X4} {I : Set ℝ}
variable (h : a.Route b q D I) {u y : X4}
include h

theorem open_region : IsOpen (region a.m I) :=
  isOpen_iff_mem_nhds.mpr fun _ hy =>
    ((continuous_apply 0).continuousAt.eventually (h.times.eventually_mem hy.1)).and
      (h.frame.nhds hy.2)

theorem lands (hu : u ∈ D) : a.visit b q u ∈ region a.m I :=
  ⟨h.stamp u hu, (h.passes u hu).inside⟩

theorem seat_germ (hu : u ∈ D) :
    a.seat q ∘ a.visit b q =ᶠ[𝓝 u] b.U := by
  have hc := continuousAt_const (y := q) |>.prodMk (h.clears u hu).cd.continuousAt
  filter_upwards [hc.eventually (h.passes u hu).nhds] with v hv
  exact hv.right

theorem seat (hu : u ∈ D) : a.seat q (a.visit b q u) = b.U u :=
  (h.passes u hu).right

theorem locate (hu : u ∈ D) : a.locate b q (a.visit b q u) = u := by
  rw [Rim.locate, h.seat hu, (h.clears u hu).left]

theorem inj : Set.InjOn (a.visit b q) D :=
  Set.LeftInvOn.injOn (f₁' := a.locate b q) fun _ => h.locate

theorem cd_visit (hu : u ∈ D) : ContDiffAt ℝ ∞ (a.visit b q) u :=
  (h.passes u hu).cd.comp (f := fun v => (q,b.U v)) u
    (contDiffAt_const.prodMk (h.clears u hu).cd)

theorem image : IsCompact (a.visit b q '' D) :=
  h.closed.image_of_continuousOn (fun _ hu => (h.cd_visit hu).continuousAt.continuousWithinAt)

theorem det_visit (hu : u ∈ D) :
    |(fderiv ℝ (a.visit b q) u).det| =
      b.vol u / (a.J q (a.visit b q u)).det := by
  have hp := h.positive _ (h.lands hu)
  have hs := (h.regular _ (h.lands hu)).differentiableAt (by simp)
  rw [eq_div_iff hp.ne', ← (h.clears _ hu).det_abs, ← (h.seat_germ hu).fderiv_eq,
    det_comp (f := a.visit b q) hs ((h.cd_visit hu).differentiableAt (by simp)),
    abs_mul, det_eq hs]
  rw [abs_of_pos (show 0 < (Jac _ _).det from hp), mul_comm]
  rfl

theorem integral_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X4 → E) :
    ∫ y in a.visit b q '' D, f y =
      ∫ u in D, (b.vol u / (a.J q (a.visit b q u)).det) • f (a.visit b q u) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume h.closed.measurableSet
    (fun u hu => ((h.cd_visit hu).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    h.inj]
  exact setIntegral_congr_fun h.closed.measurableSet fun u hu => by rw [h.det_visit hu]

theorem blue (hy : y ∈ region a.m I) : Blue (a.seat q y) :=
  (h.sits _ hy).blue h.frame hy.2

theorem right (hy : y ∈ region a.m I) (hd : a.locate b q y ∈ D) :
    a.visit b q (a.locate b q y) = y := by
  have hr : b.U (a.locate b q y) = a.seat q y :=
    Box.Open.right (h.clears _ hd) (h.blue hy)
  rw [visit, hr]
  exact (h.sits _ hy).left h.frame hy.2

theorem cd_locate (hy : y ∈ region a.m I) :
    ContDiffAt ℝ ∞ (a.locate b q) y :=
  (b.cd_read (h.blue hy).1).comp y (h.regular y hy)

theorem test_germ (χ : X4 → M4) (hy : y ∈ region a.m I) :
    a.test b q I χ =ᶠ[𝓝 y] fun y => (a.J q y)ᵀ * χ (a.locate b q y) * a.J q y :=
  (h.open_region.eventually_mem hy).mono fun _ hz => ite_eq_left hz

variable {χ : X4 → M4} (hs : Function.support χ ⊆ D)
include hs

theorem support : Function.support (a.test b q I χ) ⊆ a.visit b q '' D := by
  intro y hy
  change a.test b q I χ y ≠ 0 at hy
  unfold test at hy
  split at hy
  · have hd : a.locate b q y ∈ D :=
      hs (show χ _ ≠ 0 from fun he => hy (by rw [he, mul_zero, zero_mul]))
    exact ⟨_, hd, h.right ‹_› hd⟩
  · contradiction

theorem closed_support : tsupport (a.test b q I χ) ⊆ a.visit b q '' D :=
  closure_minimal (h.support hs) h.image.isClosed

theorem compact : HasCompactSupport (a.test b q I χ) :=
  h.image.of_isClosed_subset (isClosed_tsupport _) (h.closed_support hs)

theorem sub : tsupport (a.test b q I χ) ⊆ region a.m I :=
  (h.closed_support hs).trans (Set.image_subset_iff.mpr fun _ => h.lands)

theorem smooth (hc : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (a.test b q I χ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ region a.m I
  · have op : ContDiff ℝ ∞ (fun p : M4 × M4 => p.1ᵀ * p.2 * p.1) := by
      change ContDiff ℝ ∞ (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ) =>
        fun i j => ∑ k, (∑ l, p.1 l i * p.2 l k) * p.1 k j)
      fun_prop
    exact (op.contDiffAt.comp y ((h.cdJ _ hy).prodMk
      (hc.contDiffAt.comp y (h.cd_locate hy)))).congr_of_eventuallyEq (h.test_germ _ hy)
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun e => hy (h.sub hs e)))

omit h hs in
private theorem pair_matrix (X Y A : M4) :
    EE.pair X (Aᵀ * Y * A) = EE.pair (A * X * Aᵀ) Y := by
  have e (X Y : M4) : EE.pair X Y = (X * Yᵀ).trace := rfl
  rw [e, e, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle]
  simp [mul_assoc]

/-- Change-of-variables step for a weak equation. `S` is a contravariant
density on seat coordinates; `T` its pushforward on body coordinates. -/
theorem weak (S T : X4 → M4)
    (hc : ∀ y ∈ region a.m I, a.J q y * S y * (a.J q y)ᵀ =
      (a.J q y).det • T (a.seat q y)) :
    ∫ y, EE.pair (S y) (a.test b q I χ y) =
      ∫ u in D, b.vol u * EE.pair (T (b.U u)) (χ u) := by
  have em (x : ℝ) (A B : M4) : EE.pair (x • A) B = x * EE.pair A B := by
    simp [EE.pair, Finset.mul_sum, mul_assoc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := a.visit b q '' D),
    h.integral_image]
  · apply setIntegral_congr_fun h.closed.measurableSet
    intro u hu
    dsimp only
    rw [test, ite_eq_left (h.lands hu), h.locate hu, pair_matrix, hc _ (h.lands hu),
      h.seat hu, em, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (h.positive _ (h.lands hu)).ne']
  · intro y hy
    have : a.test b q I χ y = 0 := not_not.mp fun e => hy (h.support hs e)
    simp [this, EE.pair]

end Route

end Rim

open MeasureTheory

namespace Shutter.Box

variable {b : Box} {u : X4}

theorem change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : b.Open u) {D : Set X4} (hD : MeasurableSet D)
    (f : X4 → E) (hf : ∀ θ, b.B u θ ∉ D → f θ = 0) :
    ∫ θ, f θ = ∫ v in D, ((b.W u)⁻¹)^3 • f (b.S u v) := by
  have hd (v : X4) : HasFDerivAt (b.S u) (scale (b.W u)⁻¹) v := by
    simpa [S] using ((scale (b.W u)⁻¹).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const u))
  have hi : Set.InjOn (b.S u) D :=
    (Function.LeftInverse.injective (fun v => B_S h v)).injOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := b.S u '' D),
    integral_image_eq_integral_abs_det_fderiv_smul volume hD
      (fun v _ => (hd v).hasFDerivWithinAt) hi f]
  · rw [scale_det, abs_of_pos (pow_pos (inv_pos.mpr h.width) _)]
  · exact fun θ he => hf θ fun k => he ⟨_, k, S_B h θ⟩

end Shutter.Box

/-- The averaging identity at a moving box point. -/
theorem Rim.shutter {a : Rim} {b : Box} {u : X4} {D : Set X4} (hD : MeasurableSet D)
    (f : X4 → X4 → M4) (h : b.Open u) (ho : ∀ v ∈ D, b.Open v)
    (hf : ∀ θ, (b.B u θ ∈ D ∧ a.Pass (b.δ • θ) (b.U u)) ∨ ∀ y, f θ y = 0) :
    ∫ θ, f θ (a.visit b (b.δ • θ) u) =
      ∫ v in D, ((b.W u)⁻¹)^3 • f (b.S u v) (a.visit b 0 v) := by
  rw [Box.change h hD]
  · apply setIntegral_congr_fun hD
    intro v hv
    change _ • f (b.S u v) _ = _ • f (b.S u v) _
    rcases hf (b.S u v) with ⟨_, p⟩|e
    · have e := Box.compose h (by rw [Box.B_S h]; exact ho v hv) p.slide
      rw [Box.B_S h] at e
      rw [Rim.visit, Rim.visit, Rim.sectionAt, Rim.sectionAt, e,
        (slide_zero (ho v hv).blue.1).goes]
    · rw [e, e]
  · exact fun θ he => ((hf θ).resolve_left (fun k => he k.1)) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
