module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Base
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Model design for both necks

Here we construct families of idealized E neck models meeting the geometric
requirements (see `Geometry.Neck`). Except within arbitrarily small caps,
at full strength, they have *the same product normalization*. In the
smooth-horizon case we do this by a radial coordinate shift depending on
angle. Outside the caps this shift solves a simple ODE and the angular
field is its negative gradient. This choice allows a common clearance
argument.

This covers the model design part of Xc and Ac.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics

set_option autoImplicit false

noncomputable section

open Geometry Geometry.Neck Set Filter Real
open scoped Topology ContDiff FastInstances

/-! ## Product exterior property of a palette -/

@[expose] public section

abbrev Curv := Icc (0.2 : ℝ) 0.3

def offset (n : Neck) (θ : V 3) : ℝ :=
  n.k θ / (2*n.c)

def Outside (γ : ℝ) (θ : V 3) : Prop :=
  γ < rad (θ - north) ∧ γ < rad (θ + north)

/-- On the exterior sector, at full strength, the shift X ↦ X + offset
puts the neck metric in product form, with potential c Z² + 1 + w. -/
def ProductZone (γ : ℝ) (n : Neck) : Prop :=
  ∀ θ : V 3, rad θ = 1 → Outside γ θ →
    n.F θ + (n.B θ ⬝ᵥ n.B θ) / 2 = n.c * (offset n θ)^2 + 1 ∧
    ∀ v, θ ⬝ᵥ v = 0 → fderiv ℝ (offset n) θ v = -(n.B θ ⬝ᵥ v)

structure Palette (γ H δ : ℝ) (creased : Bool) (f : ℝ → Neck) : Prop where
  size : 1 ≤ H
  δ_pos : 0 < δ
  small : δ ≤ γ
  c (z) : (f z).c = z
  valid : ∀ c ∈ Curv, (f c).Valid H δ creased
  product : ∀ c ∈ Curv, ProductZone γ (f c)
  k_cd : ∀ c ∈ Curv, ∀ θ, rad θ = 1 →
    ContDiffAt ℝ ∞ (fun p => (f p.1).k p.2) (c, θ)
  B_cd : ∀ c ∈ Curv, ∀ θ, rad θ = 1 →
    ContDiffAt ℝ ∞ (fun p => (f p.1).B p.2) (c, θ)
  F_cd : ∀ c ∈ Curv, ∀ θ, rad θ = 1 →
    ContDiffAt ℝ ∞ (fun p => (f p.1).F p.2) (c, θ)

/-- Smooth book of palettes, selected by the first knob, i.e., the
parameter typically used to steer the source split. This permits
additional stations in the unused reaches of that parameter, without
changing the main schedule of tuned cycles. -/
structure Book (γ H δ : ℝ) (creased : Bool) (f : ℝ → ℝ → Neck) : Prop where
  page (d) : Palette γ H δ creased (f d)
  k_cd (d c) : c ∈ Curv → ∀ θ, rad θ = 1 →
    ContDiffAt ℝ ∞ (fun p => (f p.1 p.2.1).k p.2.2) (d, c, θ)
  B_cd (d c) : c ∈ Curv → ∀ θ, rad θ = 1 →
    ContDiffAt ℝ ∞ (fun p => (f p.1 p.2.1).B p.2.2) (d, c, θ)
  F_cd (d c) : c ∈ Curv → ∀ θ, rad θ = 1 →
    ContDiffAt ℝ ∞ (fun p => (f p.1 p.2.1).F p.2.2) (d, c, θ)

lemma Book.c {γ H δ : ℝ} {creased : Bool} {f : ℝ → ℝ → Neck}
    (h : Book γ H δ creased f) (d c : ℝ) : (f d c).c = c :=
  (h.page d).c _

lemma Palette.book {γ H δ : ℝ} {creased : Bool} {f : ℝ → Neck}
    (p : Palette γ H δ creased f) : Book γ H δ creased (fun _ => f) where
  page _ := p
  k_cd d c hc θ ht :=
    ContDiffAt.comp (f := Prod.snd) (d, c, θ) (p.k_cd c hc θ ht) contDiffAt_snd
  B_cd d c hc θ ht :=
    ContDiffAt.comp (f := Prod.snd) (d, c, θ) (p.B_cd c hc θ ht) contDiffAt_snd
  F_cd d c hc θ ht :=
    ContDiffAt.comp (f := Prod.snd) (d, c, θ) (p.F_cd c hc θ ht) contDiffAt_snd

theorem curv_pos {c : ℝ} (h : c ∈ Curv) : 0 < c :=
  lt_of_lt_of_le (by norm_num) h.1

end

/-! ## A bias depending on angle -/

namespace Construction

/-- 0 near the north pole, 1 outside its small cap. Argument t is height. -/
def fade (γ t : ℝ) : ℝ :=
  smoothTransition (4 * (1 - t) / γ^2 - 1)

/-- Regularized height, cutting off near both poles. -/
def trim (γ t : ℝ) : ℝ :=
  (fade γ t * fade γ (-t)) * t

def phase (c t : ℝ) : ℝ :=
  (√2 * √c) * (π / 2 + arcsin t)

/-- Bias solving the exterior shift ODE. -/
def bias (c t : ℝ) : ℝ :=
  sinh (phase c t) / √c

def bias' (c t : ℝ) : ℝ :=
  √2 * cosh (phase c t) / √(1 - t^2)

def drop (θ : V 3) : V 3 :=
  θ 2 • θ - north

/-- North-south field strength coefficient. -/
def strength (γ d : ℝ) (crease : Bool) (c t : ℝ) : ℝ :=
  if crease then 1 - fade γ t else
    1 - fade γ t + fade γ t *
      ((1 - fade γ (-t)) * d + fade γ (-t) * bias' c (trim γ t))

def level (γ : ℝ) (crease : Bool) (c t : ℝ) : ℝ :=
  if crease then 0 else
    fade γ t * (1 - fade γ (-t) + fade γ (-t) * (2 * c * bias c (trim γ t)))

def draft (γ d : ℝ) (crease : Bool) (c : ℝ) : Neck where
  c := c
  k θ := level γ crease c (θ 2)
  F θ := if crease then fade γ (θ 2) else 0
  B θ := strength γ d crease c (θ 2) • drop θ

/-! ### Scalar estimates -/

variable {γ c d t : ℝ} {θ : V 3}

theorem fade_nn (γ t : ℝ) : 0 ≤ fade γ t :=
  smoothTransition.nonneg _

theorem fade_sub (γ t : ℝ) : 0 ≤ 1 - fade γ t :=
  sub_nonneg.mpr (smoothTransition.le_one _)

theorem fade_out (hγ : 0 < γ) (h : γ^2 ≤ 2 * (1 - t)) : fade γ t = 1 :=
  smoothTransition.one_of_one_le <| le_sub_iff_add_le.mpr <|
    (le_div_iff₀ (sq_pos_of_pos hγ)).mpr (by linarith)

theorem fade_in (hγ : 0 < γ) (h : 4 * (1 - t) ≤ γ^2) : fade γ t = 0 :=
  smoothTransition.zero_of_nonpos <| sub_nonpos.mpr <|
    (div_le_one (sq_pos_of_pos hγ)).mpr h

theorem trim_range (hγ : 0 < γ) (t : ℝ) : |trim γ t| < 1 := by
  rcases le_or_gt 1 t with h|h
  · simp [trim, fade_in hγ (t := t) (by linarith [sq_nonneg γ])]
  rcases le_or_gt 1 (-t) with h'|h'
  · simp [trim, fade_in hγ (t := -t) (by linarith [sq_nonneg γ])]
  have hh : fade γ t * fade γ (-t) ≤ 1 :=
    (mul_le_of_le_one_left (fade_nn _ _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)
  rw [trim, abs_mul, abs_of_nonneg (mul_nonneg (fade_nn _ _) (fade_nn _ _))]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) hh)
    (abs_lt.mpr ⟨neg_lt.mp h', h⟩)

theorem in_band (ht : |t| < 1) : 0 < 1 - t^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr ht)

theorem bias_nn (c t : ℝ) : 0 ≤ bias c t :=
  div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg (by positivity)
    (by linarith [neg_pi_div_two_le_arcsin t]))) (sqrt_nonneg _)

theorem bias'_pos (c : ℝ) (ht : |t| < 1) : 0 < bias' c t :=
  div_pos (mul_pos (by positivity) (cosh_pos _)) (sqrt_pos_of_pos (in_band ht))

theorem blend_pos (γ t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - fade γ t) * x + fade γ t * y := by
  rcases (fade_nn γ t).eq_or_lt with h|h
  · simpa only [← h, sub_zero, one_mul, zero_mul, add_zero]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (fade_sub _ _) hx.le) (mul_pos h hy)

theorem strength_pos (hγ : 0 < γ) (hd : 0 < d) (c t : ℝ) : 0 < strength γ d false c t := by
  simpa [strength] using
    blend_pos γ t zero_lt_one (blend_pos γ (-t) hd (bias'_pos c (trim_range hγ t)))

theorem level_nn (γ : ℝ) (b : Bool) (hc : 0 < c) (t : ℝ) :
    0 ≤ level γ b c t := by
  cases b
  · exact mul_nonneg (fade_nn _ _) (add_nonneg (fade_sub _ _) (mul_nonneg
      (fade_nn _ _) (mul_nonneg (by positivity) (bias_nn _ _))))
  · exact le_rfl

/-! ### The bias ODE -/

theorem bias_deriv (hc : 0 < c) (ht : |t| < 1) :
    HasDerivAt (bias c) (bias' c t) t := by
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  have hp := ((hasDerivAt_arcsin hl.ne' hr.ne).const_add (π / 2)).const_mul (√2 * √c)
  change HasDerivAt (phase c) _ _ at hp
  have h := hp.sinh.div_const (√c)
  have hc' := (sqrt_pos_of_pos hc).ne'
  rw [mul_div_assoc, mul_div_assoc, mul_assoc, mul_div_cancel₀ _ hc',
    ← mul_assoc, mul_one_div, mul_comm (cosh _)] at h
  exact h

theorem bias_ode (hc : 0 < c) (ht : |t| < 1) :
    (bias' c t)^2 * (1 - t^2) / 2 = c * bias c t ^ 2 + 1 := by
  rw [bias', bias, div_pow, div_pow, sq_sqrt hc.le, sq_sqrt (in_band ht).le,
    div_mul_cancel₀ _ (in_band ht).ne', mul_div_cancel₀ _ hc.ne', mul_pow, sq_sqrt (by norm_num)]
  linarith [cosh_sq_sub_sinh_sq (phase c t)]

/-! ### Regularity through both poles -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem fade_cd (γ : ℝ) {T : E → ℝ} (ht : ContDiffAt ℝ ∞ T x) :
    ContDiffAt ℝ ∞ (fun y => fade γ (T y)) x :=
  smoothTransition.contDiff.contDiffAt.comp x
    (((contDiffAt_const.mul (contDiffAt_const.sub ht)).div_const _).sub contDiffAt_const)

theorem scalar_cd (hγ : 0 < γ) (d : ℝ) (b : Bool) {C T : E → ℝ}
    (hc : ContDiffAt ℝ ∞ C x) (hc' : 0 < C x) (ht : ContDiffAt ℝ ∞ T x) :
    ContDiffAt ℝ ∞ (fun y => level γ b (C y) (T y)) x ∧
    ContDiffAt ℝ ∞ (fun y => strength γ d b (C y) (T y)) x := by
  have hn := fade_cd γ ht
  have hs := fade_cd γ ht.neg
  have hu : ContDiffAt ℝ ∞ (fun y => trim γ (T y)) x := (hn.mul hs).mul ht
  have hu' := trim_range hγ (T x)
  obtain ⟨hl, hr⟩ := abs_lt.mp hu'
  have hrC := hc.sqrt hc'.ne'
  have ha : ContDiffAt ℝ ∞ (fun y => arcsin (trim γ (T y))) x :=
    (contDiffAt_arcsin hl.ne' hr.ne).comp (f := fun y => trim γ (T y)) x hu
  have hp : ContDiffAt ℝ ∞ (fun y => phase (C y) (trim γ (T y))) x :=
    (contDiffAt_const.mul hrC).mul (contDiffAt_const.add ha)
  have hk := hp.sinh.div hrC (sqrt_pos_of_pos hc').ne'
  have hb : ContDiffAt ℝ ∞ (fun y => bias' (C y) (trim γ (T y))) x :=
    (contDiffAt_const.mul hp.cosh).div
      ((contDiffAt_const.sub (hu.pow 2)).sqrt (in_band hu').ne')
      (sqrt_pos_of_pos (in_band hu')).ne'
  cases b
  · exact ⟨hn.mul ((contDiffAt_const.sub hs).add
        (hs.mul ((contDiffAt_const.mul hc).mul hk))),
      (contDiffAt_const.sub hn).add (hn.mul
        (((contDiffAt_const.sub hs).mul contDiffAt_const).add (hs.mul hb)))⟩
  · exact ⟨contDiffAt_const, contDiffAt_const.sub hn⟩

theorem cd (hγ : 0 < γ) (d : ℝ) (b : Bool) {C : E → ℝ} {Θ : E → V 3}
    (hc : ContDiffAt ℝ ∞ C x) (hc' : 0 < C x) (ht : ContDiffAt ℝ ∞ Θ x) :
    ContDiffAt ℝ ∞ (fun y => (draft γ d b (C y)).k (Θ y)) x ∧
    ContDiffAt ℝ ∞ (fun y => (draft γ d b (C y)).B (Θ y)) x ∧
    ContDiffAt ℝ ∞ (fun y => (draft γ d b (C y)).F (Θ y)) x := by
  have h : ContDiffAt ℝ ∞ (fun y => Θ y 2) x := by fun_prop
  obtain ⟨hk, hb⟩ := scalar_cd hγ d b hc hc' h
  refine ⟨hk, hb.smul ((h.smul ht).sub contDiffAt_const), ?_⟩
  cases b
  · exact contDiffAt_const
  · exact fade_cd γ h

end

/-! ### Checks on the sphere -/

theorem chordN (h : rad θ = 1) :
    rad (θ - north)^2 = 2 * (1 - θ 2) := by
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, rad_eq_one.mp h,
    north, dotProduct_single_one, single_one_dotProduct, dotProduct_single_one, Pi.single_eq_same]
  ring

theorem chordS (h : rad θ = 1) :
    rad (θ + north)^2 = 2 * (1 - -θ 2) := by
  rw [← rad_neg, neg_add, ← sub_eq_add_neg]
  exact chordN ((rad_neg θ).trans h)

theorem height (h : rad θ = 1) (hn : θ ≠ north) (hs : θ ≠ -north) :
    |θ 2| < 1 := by
  refine abs_lt.mpr ⟨?_, ?_⟩
  · have hp := sq_pos_of_pos (rad_pos_iff.mpr (sub_ne_zero.mpr hs))
    rw [sub_neg_eq_add, chordS h] at hp
    linarith
  · have hp := sq_pos_of_pos (rad_pos_iff.mpr (sub_ne_zero.mpr hn))
    rw [chordN h] at hp
    linarith

theorem tangent (h : rad θ = 1) :
    θ ⬝ᵥ drop θ = 0 := by
  rw [drop, dotProduct_sub, dotProduct_smul, rad_eq_one.mp h,
    north, dotProduct_single_one, smul_eq_mul, mul_one, sub_self]

theorem rate (θ : V 3) :
    drop θ 2 = -(1 - θ 2 ^ 2) := by
  simp only [drop, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, north, Pi.single_eq_same]
  ring

theorem size (h : rad θ = 1) :
    drop θ ⬝ᵥ drop θ = 1 - θ 2 ^ 2 := by
  nth_rw 1 [drop]
  rw [sub_dotProduct, smul_dotProduct, tangent h, smul_zero, north, single_one_dotProduct,
    rate, sub_neg_eq_add, zero_add]

theorem cap (hγ : 0 < γ) (d : ℝ) (b : Bool) (c : ℝ) (h : rad θ = 1)
    (hin : rad (θ - north) ≤ γ / 2) :
    (draft γ d b c).k θ = 0 ∧
    (draft γ d b c).F θ = 0 ∧
    (draft γ d b c).B θ = θ 2 • θ - north := by
  have hin2 := pow_le_pow_left₀ (rad_nonneg _) hin 2
  rw [chordN h] at hin2
  have hf : fade γ (θ 2) = 0 := fade_in hγ (by linarith [sq_nonneg γ])
  cases b <;> simp [draft, level, strength, hf, drop]

theorem south_fades (hγ : γ ∈ Ioc 0 1) :
    fade γ ((-north) 2) = 1 ∧ fade γ (-(-north) 2) = 0 := by
  have hsq : γ^2 ≤ 1^2 := pow_le_pow_left₀ hγ.1.le hγ.2 2
  rw [north, Pi.neg_apply, Pi.single_eq_same]
  exact ⟨fade_out hγ.1 (by linarith), fade_in hγ.1 (by linarith [sq_nonneg γ])⟩

theorem drop_south : drop (-north) = 0 := by simp [drop, north]

theorem south (hγ : γ ∈ Ioc 0 1) (d c : ℝ) :
    (draft γ d false c).k (-north) = 1 ∧ (draft γ d false c).B (-north) = 0 := by
  obtain ⟨hn, hs⟩ := south_fades hγ
  constructor
  · change level γ false c ((-north) 2) = 1
    unfold level
    simp only [hn, hs]
    simp
  · simp only [draft, drop_south, smul_zero]

theorem south_D (hγ : γ ∈ Ioc 0 1) (d : ℝ) (hc : 0 < c)
    (v : V 3) (hv : v 2 = 0) :
    fderiv ℝ (draft γ d false c).B (-north) v = (-d) • v := by
  have hc' : ContDiffAt ℝ ∞ (draft γ d false c).B (-north) :=
    (cd hγ.1 d false contDiffAt_const hc contDiffAt_id).2.1
  have hf := (hc'.differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (· • v) v (0 : ℝ) := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  refine (hf.comp_hasDerivAt_of_eq 0 (hd.const_add (-north)) (by simp)).unique
    ((hd.const_smul (-d)).congr_of_eventuallyEq (Eventually.of_forall ?_))
  intro x
  change strength γ d false c _ • drop _ = (-d) • (x • v)
  have hx : (-north + x • v) 2 = (-north) 2 := by simp [hv]
  obtain ⟨hn, hs⟩ := south_fades hγ
  dsimp only
  rw [drop, hx]
  simp only [strength, hn, hs]
  simp [north]

theorem height_lyap (hγ : γ ∈ Ioc 0 1) (hd : 0 < d) (b : Bool) (c : ℝ) (h : rad θ = 1)
    (hF : (draft γ d b c).F θ = 0)
    (hn : θ ≠ north) (hs : b = true ∨ θ ≠ -north) :
    (draft γ d b c).B θ 2 < 0 := by
  change strength γ d b c (θ 2) * drop θ 2 < 0
  have hs' : θ ≠ -north := by
    rcases hs with rfl | hs
    · rintro rfl
      change fade γ ((-north) 2) = 0 at hF
      exact zero_ne_one (hF.symm.trans (south_fades hγ).1)
    · exact hs
  rw [rate]
  refine mul_neg_of_pos_of_neg ?_ (neg_neg_of_pos (in_band (height h hn hs')))
  cases b
  · exact strength_pos hγ.1 hd _ _
  · change 0 < 1 - fade γ (θ 2)
    rw [show fade γ (θ 2) = 0 from hF]
    simp

/-! ### Exterior product identity -/

theorem exterior (hγ : 0 < γ) (h : rad θ = 1) (he : Outside γ θ) :
    |θ 2| < 1 ∧
    ∀ᶠ u : V 3 in 𝓝 θ, fade γ (u 2) = 1 ∧ fade γ (-u 2) = 1 := by
  have hn := pow_lt_pow_left₀ he.1 hγ.le (n := 2) (by decide)
  have hs := pow_lt_pow_left₀ he.2 hγ.le (n := 2) (by decide)
  rw [chordN h] at hn
  rw [chordS h] at hs
  constructor
  · rw [abs_lt]; constructor <;> linarith [sq_nonneg γ]
  have hc : ContinuousAt (· 2) θ := (continuous_apply 2).continuousAt
  filter_upwards [(continuousAt_const.mul (continuousAt_const.sub hc)).eventually
      (lt_mem_nhds hn),
    (continuousAt_const.mul (continuousAt_const.sub hc.neg)).eventually
      (lt_mem_nhds hs)] with u hn hs
  exact ⟨fade_out hγ hn.le, fade_out hγ hs.le⟩

theorem product_creased (hγ : 0 < γ) (d c : ℝ) :
    ProductZone γ (draft γ d true c) := by
  intro θ h he
  have ho : offset (draft γ d true c) = fun _ => 0 := by
    funext
    simp [offset, draft, level]
  have hn := (exterior hγ h he).2.self_of_nhds.1
  rw [ho]
  simp [draft, strength, hn]

theorem product_smooth (hγ : 0 < γ) (d : ℝ) (hc : 0 < c) :
    ProductZone γ (draft γ d false c) := by
  intro θ h he
  obtain ⟨ht, hf⟩ := exterior hγ h he
  let l : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have ho : offset (draft γ d false c) =ᶠ[𝓝 θ] bias c ∘ l := by
    filter_upwards [hf] with u hu
    change level γ false c (u 2) / (2*c) = bias c (u 2)
    simp [level, trim, hu.1, hu.2, mul_div_cancel_left₀, hc.ne']
  have hb : (draft γ d false c).B θ = bias' c (θ 2) • drop θ := by
    obtain ⟨hn, hs⟩ := hf.self_of_nhds
    simp [draft, strength, trim, hn, hs]
  rw [hb]
  constructor
  · rw [smul_dotProduct, dotProduct_smul, size h, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, bias_ode hc ht, ho.eq_of_nhds]
    exact zero_add _
  · intro v hv
    rw [ho.fderiv_eq,
      ((bias_deriv hc ht).comp_hasFDerivAt_of_eq θ l.hasFDerivAt rfl).fderiv,
      smul_dotProduct, drop, sub_dotProduct, smul_dotProduct, hv, smul_zero, north,
      single_one_dotProduct, zero_sub, smul_neg, neg_neg]
    rfl

/-! ### Collecting the models -/

theorem joint (hγ : 0 < γ) (d : ℝ) (b : Bool) (p : ℝ × V 3) (hc : p.1 ∈ Curv) :
    ContDiffAt ℝ ∞ (fun y : ℝ × V 3 => (draft γ d b y.1).k y.2) p ∧
    ContDiffAt ℝ ∞ (fun y : ℝ × V 3 => (draft γ d b y.1).B y.2) p ∧
    ContDiffAt ℝ ∞ (fun y : ℝ × V 3 => (draft γ d b y.1).F y.2) p :=
  cd hγ d b contDiffAt_fst (curv_pos hc) contDiffAt_snd

theorem bounded (hγ : 0 < γ) (d : ℝ) (b : Bool) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ c ∈ Curv, ∀ θ, rad θ = 1 →
      (draft γ d b c).k θ ≤ H ∧ rad ((draft γ d b c).B θ) ≤ H := by
  let f (p : ℝ × V 3) := max ((draft γ d b p.1).k p.2) (rad ((draft γ d b p.1).B p.2))
  have h : ContinuousOn f (Curv ×ˢ {θ | rad θ = 1}) := by
    intro p hp
    obtain ⟨hk, hb, _⟩ := joint hγ d b p hp.1
    exact (hk.continuousAt.sup
      (continuous_rad.continuousAt.comp hb.continuousAt)).continuousWithinAt
  obtain ⟨H, hH⟩ := (isCompact_Icc.prod (isCompact_rad_eq _)).bddAbove_image h
  exact ⟨max 1 H, le_max_left _ _, fun c hc θ hθ =>
    max_le_iff.mp ((hH ⟨(c, θ), ⟨hc, hθ⟩, rfl⟩).trans (le_max_right _ _))⟩

theorem valid (hγ : γ ∈ Ioc 0 1) (b : Bool) (hd : 0 < d) :
    ∃ H, 1 ≤ H ∧ ∀ c ∈ Curv, (draft γ d b c).Valid H (γ/2) b := by
  obtain ⟨H, hH, h⟩ := bounded hγ.1 d b
  refine ⟨H, hH, ?_⟩
  intro c hc
  have hc' := curv_pos hc
  have hcd := fun θ => cd (x := θ) hγ.1 d b contDiffAt_const hc' contDiffAt_id
  refine {
    size := hH
    radius := ⟨half_pos hγ.1, (half_le_self hγ.1.le).trans hγ.2⟩
    c := hc
    k_cd := fun θ _ => (hcd θ).1
    F_cd := fun θ _ => (hcd θ).2.2
    B_cd := fun θ _ => (hcd θ).2.1
    k := fun θ e => ⟨level_nn _ _ hc' _, (h _ hc θ e).1⟩
    F := ?_
    B := fun θ e => (h _ hc θ e).2
    tang := ?_
    flat := ?_
    untilted := ?_
    lyap := fun θ e => height_lyap hγ hd b c e
  }
  · intro θ _
    cases b
    · exact ⟨le_rfl, zero_le_one.trans hH⟩
    · exact ⟨fade_nn _ _, (sub_nonneg.mp (fade_sub _ _)).trans hH⟩
  · intro θ e
    simp only [draft, dotProduct_smul, tangent e, smul_zero]
  · rintro rfl; intros; rfl
  · rintro rfl; intros; rfl

end Construction

open Construction in
private theorem palette_draft {γ : ℝ} (hγ : γ ∈ Ioc 0 1) (b : Bool) (J : ℕ) :
    ∃ H d, Palette γ H (γ/2) b (draft γ d b) ∧
      (∀ c ∈ Curv, (draft γ d b c).Tuned H (γ/2) b J) := by
  let d : ℝ := (J + 6 : ℝ)⁻¹
  have h : (J + 5)*d < 1 := by
    rw [show d = _ from rfl, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hd : 0 < d := by positivity
  obtain ⟨H, hH, hvalid⟩ := valid hγ b hd
  refine ⟨H, d, {
    size := hH
    δ_pos := half_pos hγ.1
    small := half_le_self hγ.1.le
    c := fun _ => rfl
    valid := hvalid
    product := ?_
    k_cd := fun c hc θ _ => (joint hγ.1 d b (c, θ) hc).1
    B_cd := fun c hc θ _ => (joint hγ.1 d b (c, θ) hc).2.1
    F_cd := fun c hc θ _ => (joint hγ.1 d b (c, θ) hc).2.2
  }, ?_⟩
  · intro c hc
    cases b
    · exact product_smooth hγ.1 d (curv_pos hc)
    · exact product_creased hγ.1 d c
  · intro c hc
    refine ⟨hvalid c hc, fun θ e => cap hγ.1 d b c e, ?_, ?_⟩
    · rintro rfl
      exact ⟨(south hγ d c).1.ge, (south hγ d c).2⟩
    · rintro rfl
      exact ⟨d, hd, h, south_D hγ d (curv_pos hc)⟩

/-! ### Twin-channel pages for a creased run

On the pages `twinPage r` there are two cap regions; the minimum
value of F is achieved within at least one of them, and only
there. As r goes from 0 to 1 the minimizing cap switches.

Unlike the exact pin cap (on ordinary pages), here the minimum
value is strictly positive. This keeps the Lyapunov condition
available at every setting, including during the blend; we exploit
the channels by running at a different tune.
-/

@[expose] public section

def twinPage (r : unitInterval) : ℝ := 0.4 + 0.1 * r

structure TwinPages (f : ℝ → ℝ → Neck) : Prop where
  low (r c θ) : 0.5 ≤ (f (twinPage r) c).F θ
  caps (r c θ) : (f (twinPage r) c).F θ = 0.5 →
    (0.5 < θ 2 ∧ r ≠ 1) ∨ (θ 2 < -0.5 ∧ r ≠ 0)
  pilot (r) : ∃ θ, rad θ = 1 ∧ ∀ c, (f (twinPage r) c).F θ = 0.5 ∧ (f (twinPage r) c).B θ = 0

end

namespace Construction

/-- Switch from x to y. -/
def blend (s x y : ℝ) :=
  (1 - smoothTransition s) * x + smoothTransition s * y

def gate (γ r t : ℝ) :=
  blend (2 * r - 1) (fade γ t) 1

def pair (γ r t : ℝ) :=
  0.5 + 0.5 * (gate γ r t * gate γ (1-r) (-t))

def paint (γ a t : ℝ) :=
  blend (5*a - 1) (fade γ t) (pair γ (10*a - 4) t)

def album (γ d a c : ℝ) : Neck :=
  { draft γ d true c with F := fun θ => paint γ a (θ 2) }

variable {γ H d r a c x y t : ℝ}

lemma blend_left (h : t ≤ 0) : blend t x y = x := by
  simp [blend, smoothTransition.zero_of_nonpos h]

lemma blend_right (h : 1 ≤ t) : blend t x y = y := by
  simp [blend, smoothTransition.one_of_one_le h]

lemma blend_self : blend t x x = x := by unfold blend; ring

lemma blend_mem (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : blend t x y ∈ Icc 0 1 :=
  (convex_Icc (0:ℝ) 1) hx hy (sub_nonneg.mpr (smoothTransition.le_one t))
    (smoothTransition.nonneg t) (sub_add_cancel _ _)

lemma zero_blend (hx : 0 ≤ x) (hy : 0 < y) (h : blend t x y = 0) : x = 0 := by
  rcases (smoothTransition.nonneg t).eq_or_lt with e | p
  · simpa [blend, ← e] using h
  have q : 0 < blend t x y := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one _)) hx) (mul_pos p hy)
  exact (q.ne' h).elim

lemma fade_mem : fade γ t ∈ Icc 0 1 := ⟨fade_nn .., sub_nonneg.mp (fade_sub ..)⟩

lemma gate_mem : gate γ r t ∈ Icc 0 1 := blend_mem fade_mem ⟨zero_le_one, le_rfl⟩

lemma pair_mem : pair γ r t ∈ Icc 0.5 1 := by
  unfold pair
  have f : gate γ r t ∈ Icc 0 1 := gate_mem
  have g : gate γ (1-r) (-t) ∈ Icc 0 1 := gate_mem
  constructor <;> linarith [mul_nonneg f.1 g.1, (mul_le_of_le_one_left g.1 f.2).trans g.2]

lemma paint_mem : paint γ a t ∈ Icc 0 1 :=
  blend_mem fade_mem (Icc_subset_Icc_left (by norm_num) pair_mem)

lemma paint_zero (h : paint γ a t = 0) : fade γ t = 0 :=
  zero_blend fade_mem.1 (lt_of_lt_of_le (by norm_num) pair_mem.1) h

lemma paint_out (hn : fade γ t = 1) (hs : fade γ (-t) = 1) :
    paint γ a t = fade γ t := by
  simp only [paint, pair, gate, hn, hs, blend_self]
  norm_num
  exact blend_self

lemma album_same (γ d : ℝ) (h : |a| < 0.1) :
    album γ d a = draft γ d true := by
  have h : 5 * a - 1 ≤ 0 := by linarith [le_abs_self a]
  funext c
  simp [album, paint, blend_left h, draft]

lemma album_twin (γ d : ℝ) (r : unitInterval) (c : ℝ) (θ : V 3) :
    (album γ d (twinPage r) c).F θ = pair γ r (θ 2) := by
  have h : 1 ≤ 5 * twinPage r - 1 := by unfold twinPage; linarith [r.property.1]
  have e : 10 * twinPage r - 4 = r := by unfold twinPage; ring
  rw [album]; dsimp only; rw [paint, blend_right h, e]

lemma zero_gate (hγ : γ ∈ Ioc 0 1) (h : gate γ r t = 0) :
    0.5 < t ∧ r ≠ 1 := by
  constructor
  · by_contra! hlo
    have e : γ^2 ≤ 2 * (1 - t) := by linarith [(mul_le_of_le_one_left hγ.1.le hγ.2).trans hγ.2]
    exact one_ne_zero ((fade_out hγ.1 e).symm.trans (zero_blend fade_mem.1 zero_lt_one h))
  · rintro rfl
    rw [gate, blend_right (by norm_num)] at h
    exact one_ne_zero h

lemma pole (hγ : 0 < γ) (h : r ≤ 0.5) : gate γ r 1 = 0 := by
  rw [gate, blend_left (by linarith)]
  exact fade_in hγ (by linarith [sq_nonneg γ])

lemma twins (hγ : γ ∈ Ioc 0 1) (d : ℝ) : TwinPages (album γ d) where
  low r c θ := by rw [album_twin]; exact pair_mem.1
  caps r c θ h := by
    rw [album_twin, pair] at h
    have z : gate γ r (θ 2) * gate γ (1-r) (-θ 2) = 0 := by linarith
    rcases mul_eq_zero.mp z with e | e
    · have p := zero_gate hγ e
      exact .inl ⟨p.1, by rintro rfl; exact p.2 rfl⟩
    · have p := zero_gate hγ e
      exact .inr ⟨by linarith [p.1], by rintro rfl; exact p.2 (sub_zero _)⟩
  pilot r := by
    simp only [album_twin]
    have hr : rad north = 1 := by simp [north, rad_eq_one]
    rcases le_total (r : ℝ) 0.5 with h | h
    · refine ⟨north, hr, ?_⟩
      simp [album, draft, pair, north, drop, pole hγ.1 h]
    · refine ⟨-north, (rad_neg north).trans hr, ?_⟩
      have hs : 1 - (r : ℝ) ≤ 0.5 := by linarith
      simp [album, draft, pair, north, drop, pole hγ.1 hs]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

lemma blend_cd {S X Y : E → ℝ} (hs : ContDiffAt ℝ ∞ S p) (hx : ContDiffAt ℝ ∞ X p)
    (hy : ContDiffAt ℝ ∞ Y p) : ContDiffAt ℝ ∞ (fun z => blend (S z) (X z) (Y z)) p :=
  let h := smoothTransition.contDiff.contDiffAt.comp p hs
  ((contDiffAt_const.sub h).mul hx).add (h.mul hy)

lemma gate_cd (γ : ℝ) {R T : E → ℝ} (hr : ContDiffAt ℝ ∞ R p) (ht : ContDiffAt ℝ ∞ T p) :
    ContDiffAt ℝ ∞ (fun z => gate γ (R z) (T z)) p :=
  blend_cd ((contDiffAt_const.mul hr).sub contDiffAt_const) (fade_cd _ ht) contDiffAt_const

lemma paint_cd (γ : ℝ) {A : E → ℝ} {Θ : E → V 3} (ha : ContDiffAt ℝ ∞ A p)
    (hh : ContDiffAt ℝ ∞ Θ p) : ContDiffAt ℝ ∞ (fun z => paint γ (A z) (Θ z 2)) p :=
  have ht : ContDiffAt ℝ ∞ (fun z => Θ z 2) p := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun z => 10*A z - 4) p := by fun_prop
  blend_cd ((contDiffAt_const.mul ha).sub contDiffAt_const) (fade_cd _ ht)
    (contDiffAt_const.add (contDiffAt_const.mul
      ((gate_cd _ hr ht).mul (gate_cd _ (contDiffAt_const.sub hr) ht.neg))))

end

lemma album_book (hγ : 0 < γ) {δ : ℝ} (h : Palette γ H δ true (draft γ d true)) :
    Book γ H δ true (album γ d) where
  k_cd := h.book.k_cd
  B_cd := h.book.B_cd
  F_cd _ _ _ _ _ := paint_cd γ contDiffAt_fst contDiffAt_snd.snd
  page a := { h with
    F_cd := fun _ _ _ _ => paint_cd γ contDiffAt_const contDiffAt_snd
    product := by
      intro c hc θ ht he
      obtain ⟨hn, hs⟩ := (exterior hγ ht he).2.self_of_nhds
      have eq : (album γ d a c).F θ = (draft γ d true c).F θ := paint_out hn hs
      rw [eq]
      exact h.product c hc θ ht he
    valid := fun c hc => { h.valid c hc with
      F_cd := fun _ _ => paint_cd γ contDiffAt_const contDiffAt_id
      F := fun _ _ => ⟨paint_mem.1, paint_mem.2.trans h.size⟩
      flat := by simp
      lyap := fun θ ht he => (h.valid c hc).lyap θ ht (paint_zero he) } }

end Construction

open Construction in
public theorem exists_book {γ : ℝ} (hγ : γ ∈ Ioc 0 1) (b : Bool) (J : ℕ) :
    ∃ H δ f, Book γ H δ b f ∧ (b = true → TwinPages f) ∧
      (∀ a : ℝ, |a| < 0.1 → f a = f 0) ∧ (∀ c ∈ Curv, (f 0 c).Tuned H δ b J) := by
  obtain ⟨H, d, h, tuned⟩ := palette_draft hγ b J
  cases b
  · exact ⟨H, _, _, h.book, by simp, fun _ _ => rfl, tuned⟩
  · refine ⟨H, _, _, album_book hγ.1 h, fun _ => twins hγ d, ?_⟩
    rw [album_same γ d (by norm_num : |(0:ℝ)| < 0.1)]
    exact ⟨fun _ => album_same γ d, tuned⟩

/-
Design of the target readings. Think of the scaled radial coordinate X.
For a scale factor χ, the limit metric blocks are:
  TT = 2 quad
  TX = -1
  Tθ = χ drift
with spatial part the round form on angular directions.
-/

@[expose] public section

open Steer

def target (n : Neck) (s w : ℝ) (θ : V 3) : Trip :=
  (n.potential s w 0 θ + s^2 * ((n.B θ ⬝ᵥ n.B θ) / 2),
    n.K s θ - 2*n.c*n.u s,
    s • n.B θ)

def blueprint (f : ℝ → ℝ → Neck) (curv : ℝ → ℝ) : Design :=
  fun z => target (f (z.2.1 0) (curv z.1)) (z.2.1 3) (z.2.1 2) z.2.2

def quad (n : Neck) (s w χ : ℝ) (θ : V 3) (X : ℝ) : ℝ :=
  let d := target n s w θ
  n.c * X^2 + χ * d.2.1 * X + χ^2 * d.1

def weighted (n : Neck) (s χ : ℝ) (θ : V 3) : V 3 :=
  χ • s • n.B θ

/-- Limiting pairing on (time T, radial X, angular) components. -/
def profile (n : Neck) (s w χ : ℝ) (θ : V 3) (X t r : ℝ) (v : V 3)
    (t' r' : ℝ) (v' : V 3) : ℝ :=
  2 * quad n s w χ θ X * t * t' +
    t * (-r' + weighted n s χ θ ⬝ᵥ v') +
    t' * (-r + weighted n s χ θ ⬝ᵥ v) +
    v ⬝ᵥ v'

variable {n : Neck}

theorem target_zero (hc : 0 < n.c) (w : ℝ) (θ : V 3) :
    target n 0 w θ = (-1, 0, 0) := by
  have hu : √n.c * n.u 0 = 1 := by
    simp [u, (sqrt_pos_of_pos hc).ne']
  have hcu : n.c * n.u 0 = √n.c := by
    calc
      _ = √n.c * (√n.c * n.u 0) := by rw [← mul_assoc, mul_self_sqrt hc.le]
      _ = _ := by rw [hu, mul_one]
  simp only [target, potential, K, zero_sub, even_two.neg_pow, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_smul, zero_add, add_zero, mul_one, mul_neg]
  rw [sq, ← mul_assoc, hcu, hu, mul_assoc, mul_assoc 2 n.c, hu, hcu]
  norm_num

theorem quad_one (n : Neck) (s w : ℝ) (θ : V 3) (X : ℝ) :
    quad n s w 1 θ X = n.potential s w X θ + s^2 * ((n.B θ ⬝ᵥ n.B θ)/2) := by
  simp only [quad, target, potential]
  ring

theorem profile_form (n : Neck) (s w C : ℝ) (y : V 3) (v v' : V 4) :
    profile n s w 1 (angle y) (X C y)
      (v 0) (dX C y (sp v)) (dθ y (sp v)) (v' 0) (dX C y (sp v')) (dθ y (sp v')) =
      n.form C s w y v v' := by
  rw [profile, quad_one, weighted, one_smul, Neck.form]
  simp only [smul_dotProduct, add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (dθ y (sp v)) (n.B _)]
  ring

theorem ProductZone.quad {γ : ℝ} (h : ProductZone γ n) (hc : 0 < n.c)
    (w χ X : ℝ) {θ : V 3} (ht : rad θ = 1) (hout : Outside γ θ) :
    quad n 1 w χ θ X = n.c * (X + χ * offset n θ)^2 + χ^2 * (1 + w) := by
  have hok : (2*n.c) * offset n θ = n.k θ :=
    mul_div_cancel₀ _ (by positivity)
  have hd : target n 1 w θ = ((n.c * offset n θ^2 + 1) + w, n.k θ, n.B θ) := by
    simp only [target, potential, K, u, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, one_mul, sub_zero, zero_add, add_zero, one_pow, one_smul]
    rw [add_right_comm (n.F θ), (h θ ht hout).1]
  simp only [Optics.quad, hd, ← hok]
  ring

theorem ProductZone.cross {γ : ℝ} (h : ProductZone γ n)
    {θ : V 3} (ht : rad θ = 1) (hout : Outside γ θ) (χ : ℝ) {v : V 3} (hv : θ ⬝ᵥ v = 0) :
    weighted n 1 χ θ ⬝ᵥ v = -(χ * fderiv ℝ (offset n) θ v) := by
  rw [weighted, one_smul, smul_dotProduct, smul_eq_mul, (h θ ht hout).2 v hv, mul_neg, neg_neg]

theorem ProductZone.profile {γ : ℝ} (h : ProductZone γ n) (hc : 0 < n.c)
    (w χ X t r t' r' : ℝ) {θ : V 3} (ht : rad θ = 1) (hout : Outside γ θ)
    {v v' : V 3} (hv : θ ⬝ᵥ v = 0) (hv' : θ ⬝ᵥ v' = 0) :
    profile n 1 w χ θ (X - χ * offset n θ)
        t (r - χ * fderiv ℝ (offset n) θ v) v
        t' (r' - χ * fderiv ℝ (offset n) θ v') v' =
      2 * (n.c * X^2 + χ^2 * (1+w)) * t * t' - t*r' - t'*r + v ⬝ᵥ v' := by
  rw [Optics.profile, h.quad hc w χ _ ht hout, sub_add_cancel,
    h.cross ht hout χ hv', h.cross ht hout χ hv]
  ring

/-- Strict spatial positivity of the profile restricted to a radial
slice. Uniform version used to secure shoulders. -/
def Spare (n : Neck) (s w χ : ℝ) (θ : V 3) (X : ℝ) : Prop :=
  0 < 2 * quad n s w χ θ X - (weighted n s χ θ ⬝ᵥ weighted n s χ θ)

theorem Spare.pos {s w χ : ℝ} {θ : V 3} {X : ℝ} (h : Spare n s w χ θ X)
    {t : ℝ} {v : V 3} (hne : t ≠ 0 ∨ v ≠ 0) :
    0 < profile n s w χ θ X t 0 v t 0 v := by
  let b := weighted n s χ θ
  have he : profile n s w χ θ X t 0 v t 0 v =
      (2 * quad n s w χ θ X - (b ⬝ᵥ b)) * t^2 + rad (v + t • b)^2 := by
    rw [profile, rad_sq]
    simp only [b, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v (weighted _ _ _ _)]
    ring
  rw [he]
  by_cases ht : t = 0
  · rw [ht, zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    exact sq_pos_of_pos (rad_pos_iff.mpr (hne.resolve_left (not_not.mpr ht)))
  · exact add_pos_of_pos_of_nonneg (mul_pos h (sq_pos_of_ne_zero ht)) (sq_nonneg _)

theorem profile_witness (n : Neck) (s w χ : ℝ) (θ : V 3) (X : ℝ) :
    ∃ r, r < 0 ∧ profile n s w χ θ X (-1) r 0 (-1) r 0 < 0 := by
  refine ⟨-(|quad n s w χ θ X| + 1), neg_neg_of_pos (by positivity), ?_⟩
  simp only [profile, dotProduct_zero]
  linarith [le_abs_self (quad n s w χ θ X)]

/-! ## Admissibility of the design; uniformity for compact sets of knobs -/

namespace Book

variable {γ H δ : ℝ} {crease : Bool} {f : ℝ → ℝ → Neck}
  (p : Book γ H δ crease f)
include p

theorem cd_target (z : ℝ × V 4 × V 3) (ha : z.1 ∈ Curv) (ht : rad z.2.2 = 1) :
    ContDiffAt ℝ ∞ (blueprint f id) z := by
  have hw : ContDiffAt ℝ ∞ (fun q => q.2.1) z := contDiffAt_snd.fst
  have hj : ContDiffAt ℝ ∞ (fun q => (q.2.1 0, q.1, q.2.2)) z :=
    (contDiffAt_pi.mp hw 0).prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have hk : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).k q.2.2) z :=
    ContDiffAt.comp (f := fun q => (q.2.1 0, q.1, q.2.2)) z (p.k_cd _ _ ha _ ht) hj
  have hB : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).B q.2.2) z :=
    ContDiffAt.comp (f := fun q => (q.2.1 0, q.1, q.2.2)) z (p.B_cd _ _ ha _ ht) hj
  have hF : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).F q.2.2) z :=
    ContDiffAt.comp (f := fun q => (q.2.1 0, q.1, q.2.2)) z (p.F_cd _ _ ha _ ht) hj
  have hc : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).c) z := by
    simp only [p.c]
    exact contDiffAt_fst
  have he : 0 < (f (z.2.1 0) z.1).c := (p.c _ _).symm ▸ curv_pos ha
  have hr := hc.sqrt he.ne'
  have hs : ContDiffAt ℝ ∞ (fun q => q.2.1 3) z := contDiffAt_pi.mp hw 3
  have hu : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).u (q.2.1 3)) z :=
    (contDiffAt_const.sub hs).div hr (sqrt_pos_of_pos he).ne'
  have hK : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).K (q.2.1 3) q.2.2) z :=
    (hs.mul hk).add ((contDiffAt_const.mul (contDiffAt_const.sub hs)).mul hr)
  have hp : ContDiffAt ℝ ∞ (fun q => (f (q.2.1 0) q.1).potential (q.2.1 3) (q.2.1 2) 0 q.2.2) z :=
    (((hc.mul ((contDiffAt_const.sub hu).pow 2)).add
      (hK.mul (contDiffAt_const.sub hu))).add (hs.mul hF)).add
        (hs.mul (contDiffAt_pi.mp hw 2))
  refine (hp.add ((hs.pow 2).mul (ContDiffAt.div_const ?_ 2))).prodMk
    ((hK.sub ((contDiffAt_const.mul hc).mul hu)).prodMk (hs.smul hB))
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_pi.mp hB i).mul (contDiffAt_pi.mp hB i)

theorem cd_blueprint (m : ℕ) {curv : ℝ → ℝ} (hc : ContDiff ℝ m curv)
    (hm : ∀ a, curv a ∈ Curv) (a w θ) (ht : rad θ = 1) :
    ContDiffAt ℝ m (blueprint f curv) (a, w, θ) := by
  exact ContDiffAt.comp (f := fun q => (curv q.1, q.2)) (a, w, θ)
    ((p.cd_target _ (hm a) ht).of_le (WithTop.coe_le_coe.mpr (show (m : ℕ∞) ≤ ⊤ from le_top)))
    ((hc.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

theorem spec (m : ℕ) {curv : ℝ → ℝ} (hc : ContDiff ℝ m curv)
    (hm : ∀ a, curv a ∈ Curv) :
    Spec m (blueprint f curv) where
  smooth a w _ θ ht := p.cd_blueprint m hc hm a w θ ht
  data _ _ _ := Eventually.of_forall fun z θ ht => by
    constructor
    · simp only [blueprint, target, dotProduct_smul,
        ((p.page (z.2 0)).valid _ (hm z.1)).tang θ ht, smul_zero]
    · intro hz
      change z.2 3 = 0 at hz
      simp only [blueprint, hz]
      exact target_zero ((p.c _ _).symm ▸ curv_pos (hm z.1)) _ _

private theorem near_spare (X : ℝ) (hX : X ≠ 0) :
    ∀ᶠ χ in 𝓝 (0 : ℝ), ∀ z ∈ Curv ×ˢ box ×ˢ {θ | rad θ = 1},
      Spare (f (z.2.1 0) z.1) (z.2.1 3) (z.2.1 2) χ z.2.2 X := by
  apply (isCompact_Icc.prod
    (isCompact_box.prod (isCompact_rad_eq _))).eventually_forall_of_forall_eventually
  intro z hz
  have hd : ContinuousAt (fun y : ℝ × _ => blueprint f id y.2) (0, z) :=
    (p.cd_target z hz.1 hz.2.2).continuousAt.comp (f := Prod.snd)
      (x := ((0 : ℝ), z)) continuousAt_snd
  have hq : ContinuousAt (fun y =>
      quad (f (y.2.2.1 0) y.2.1) (y.2.2.1 3) (y.2.2.1 2) y.1 y.2.2.2 X) (0, z) := by
    unfold quad
    simp only [p.c]
    exact ((continuousAt_snd.fst.mul continuousAt_const).add
      ((continuousAt_fst.mul hd.snd.fst).mul continuousAt_const)).add
        ((continuousAt_fst.pow _).mul hd.fst)
  have hw : ContinuousAt (fun y =>
      weighted (f (y.2.2.1 0) y.2.1) (y.2.2.1 3) y.1 y.2.2.2) (0, z) :=
    continuousAt_fst.smul hd.snd.snd
  simp only [Spare, ← rad_sq]
  have hr := continuous_rad.continuousAt.comp hw
  have h := ((continuousAt_const (y := (2 : ℝ))).mul hq).sub (hr.pow 2)
  exact h.eventually (lt_mem_nhds (by
    simpa [quad, weighted, p.c] using
      mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (curv_pos hz.1) (sq_pos_of_ne_zero hX))))

theorem spare :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ χ, 0 ≤ χ → K*χ ≤ 1 →
      ∀ c ∈ Curv, ∀ w ∈ box,
      ∀ θ, rad θ = 1 → ∀ X, |X| = 1 →
        Spare (f (w 0) c) (w 3) (w 2) χ θ X := by
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.mp
    ((p.near_spare 1 one_ne_zero).and (p.near_spare (-1) (by norm_num)))
  refine ⟨1+e⁻¹, le_add_of_nonneg_right (by positivity), ?_⟩
  intro χ hn hle c hc w hw θ ht X hX
  have he' : 1 < (1+e⁻¹)*e := by
    rw [add_mul, one_mul, inv_mul_cancel₀ he.ne']
    linarith
  have hx : χ < e := lt_of_mul_lt_mul_left (hle.trans_lt he') (by positivity)
  obtain ⟨hp, hm⟩ := h (by simpa [Real.dist_eq, abs_of_nonneg hn] using hx : dist χ 0 < e)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hX with rfl|rfl
  · exact hp (c, w, θ) ⟨hc, hw, ht⟩
  · exact hm (c, w, θ) ⟨hc, hw, ht⟩

end Book

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics
