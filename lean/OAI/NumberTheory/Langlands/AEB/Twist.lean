module

public import OAI.NumberTheory.Langlands.AEB.Schur
public import OAI.NumberTheory.Langlands.AutCore
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.HilbRep.SmoothTwist
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.MGL.Level
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Twisting HC modules

Multiplication by `|det|^s` preserves the function conditions.
It also preserves simplicity and isomorphism of submodules:
each command changes by a nondegenerate affine transformation.
This doesn't even need compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

open LieTheory.Langlands

set_option autoImplicit false

open Filter Topology MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

variable {K : Subgroup (ArchGL n F)}
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)}

variable {f : MGL n (Adele F) → ℂ}

section

variable (s : ℂ)

lemma twist_apply (f : G → ℂ) (g : G) : twist s f g = nu s g * f g := rfl

lemma twist_injective : Function.Injective (twist (n := n) (F := F) s) :=
  fun _ _ h => funext fun g => mul_left_cancel₀ (nu_ne_zero g s) (congrFun h g)

lemma twist_zero : twist (n := n) (F := F) 0 = LinearMap.id :=
  LinearMap.ext fun _ => funext fun _ => by rw [twist_apply, nu_zero, one_mul]; rfl

lemma map_twist_zero : W.map (twist 0) = W := by rw [twist_zero, Submodule.map_id]

lemma map_map_twist (t : ℂ) :
    (W.map (twist t)).map (twist s) = W.map (twist (s + t)) := by
  rw [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun f => funext fun g => by
    rw [LinearMap.comp_apply, twist_apply, twist_apply, twist_apply, nu_add, mul_assoc]

lemma right_twist (f : G → ℂ) (g : G) :
    right g (twist s f) = nu s g • twist s (right g f) :=
  funext fun _ => by
    rw [right_apply, twist_apply, Pi.smul_apply, twist_apply, smul_eq_mul, right_apply,
      map_mul, mul_comm (nu s _) (nu s g), mul_assoc]

lemma coe_normPow (g : G) :
    (HeckeChar.normPow F s (classDet n F g) : ℂ) = nu s g := by
  rw [HeckeChar.coe_normPow, classDet_apply, IdeleClass.modulus_mk]
  rw [← detNorm_adele, Complex.ofReal_log (detNorm_pos g).le, nu_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (detNorm_pos g).ne'), mul_comm]

lemma nu_level {m : ℕ} {g : G} (hg : g ∈ levelK n F m) : nu s g = 1 := by
  rw [nu_apply, detNorm_of_mem_adelK (levelK_le_adelK hg), Complex.ofReal_one, Complex.one_cpow]

lemma eventually_nu : ∀ᶠ k : FinGL n F in 𝓝 1, nu s k.val = 1 := by
  filter_upwards [(isOpen_finLevel n F one_ne_zero).mem_nhds (Subgroup.one_mem _)] with k hk
  exact nu_level s (m := 1) hk

variable (n F) in
lemma nu_bound : ∃ d : ℕ, ∀ g : G, ‖nu s g‖ ≤ height g ^ d := by
  suffices h : ∃ d : ℕ, ∀ g : G, detNorm g ^ |s.re| ≤ height g ^ d by
    obtain ⟨d, hd⟩ := h
    refine ⟨d, fun g => ?_⟩
    rw [norm_nu]
    rcases le_total 0 s.re with hs|hs
    · simpa only [abs_of_nonneg hs] using hd g
    · simpa only [map_inv, Real.inv_rpow (detNorm_pos g).le,
        abs_of_nonpos hs, Real.rpow_neg (detNorm_pos g).le, inv_inv, height_inv] using hd g⁻¹
  obtain ⟨m, hm⟩ := exists_nat_gt |s.re|
  refine ⟨n * m, fun g => ?_⟩
  refine (Real.rpow_le_rpow (detNorm_pos g).le (detNorm_le_height_pow g) (abs_nonneg _)).trans ?_
  rw [pow_mul, ← Real.rpow_natCast _ m]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (one_le_height g)) hm.le

lemma Base.twisted (h : Base f) : Base (twist s f) where
  continuous := (continuous_nu s).mul h.continuous
  rational γ g := by
    rw [twist_apply, twist_apply, h.rational, map_mul, ← coe_normPow, classDet_rat,
      map_one, Units.val_one, one_mul]
  cusp := by
    simpa only [coe_normPow] using! h.cusp.twist (HeckeChar.normPow F s)
  level := by
    filter_upwards [h.level, eventually_nu s] with _ h₁ h₂
    rw [right_twist, h₁, h₂, one_smul]
  growth := by
    obtain ⟨d, C, hC, hg⟩ := h.growth
    obtain ⟨d', hh⟩ := nu_bound n F s
    refine ⟨d' + d, C, hC, fun g => ?_⟩
    rw [pow_add, mul_left_comm, twist_apply, norm_mul]
    exact mul_le_mul (hh g) (hg g) (norm_nonneg _) (pow_nonneg (height_pos g).le _)

lemma KFinite.twisted (h : KFinite K f) : KFinite K (twist s f) := by
  unfold KFinite at *
  refine (h.map (twist s)).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [right_twist]
  exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨k, rfl⟩, rfl⟩

private lemma nu_smooth : Smooth (fun a : A => nu s (ofArch a)) := by
  simp only [← coe_normPow]
  exact HilbRep.smooth_char (((HeckeChar.normPow F s).comp (classDet n F)).comp
    ⟨ofArch, continuous_ofArch⟩)

lemma ArchSmooth.twisted (h : ArchSmooth f) : ArchSmooth (twist s f) := by
  intro g
  simp only [twist_apply, map_mul]
  exact (isC_const.mul (nu_smooth s)).mul (h g)

/-- Product rule for Lie commands. -/
private lemma D_twist (h : ArchSmooth f) (X : LieAlg A) :
    D X (twist s f) =
      twist s (D X f + leftDeriv X (fun a => nu s (ofArch a)) 1 • f) := by
  funext g
  have hc := (nu_smooth (n := n) (F := F) s 1).differentiable (by simp) 0
  have hd := h.diff g
  rw [twist_apply, Pi.add_apply, Pi.smul_apply]
  simp only [D, leftDeriv, leftD]
  simp only [twist_apply, map_mul (nu s), mul_assoc (nu s g)]
  rw [fderiv_const_mul (hc.fun_mul hd), fderiv_fun_mul hc hd]
  simp only [LieAlg.exp_zero, mul_one, map_one, one_smul, smul_apply,
    add_apply, smul_eq_mul, mul_comm (f g)]

private def weight : Cmd K → ℂ
  | .rt g _ => nu s g
  | .lie _ => 1

private def offset : Cmd K → ℂ
  | .rt _ _ => 0
  | .lie X => leftDeriv X (fun a => nu s (ofArch a)) 1

private lemma simple_shift (h : HC K W) :
    Simple (shift (act K) (weight s) (offset s)) W :=
  h.simple.shift (by intro i; cases i <;> simp [weight]) _

private lemma iso_shift (h : HC K W) :
    Iso (shift (act K) (weight s) (offset s)) (act K) W (W.map (twist s)) := by
  refine Iso.map (twist_injective s) ?_
  rintro (_|X) f hf
  · simp only [shift, act, weight, offset, zero_smul, add_zero, map_smul, right_twist]
  · simp only [shift, act, weight, offset, one_smul, D_twist s (h.smooth hf)]

lemma HC.twisted (h : HC K W) : HC K (W.map (twist s)) where
  simple := (simple_shift s h).iso (iso_shift s h)
  base := by rintro _ ⟨_, hf, rfl⟩; exact (h.base hf).twisted s
  smooth := by rintro _ ⟨_, hf, rfl⟩; exact (h.smooth hf).twisted s
  kfinite := by rintro _ ⟨_, hf, rfl⟩; exact (h.kfinite hf).twisted s

lemma Isomorphic.twisted {V} (e : Isomorphic K W V) (h : HC K W) (h' : HC K V) :
    Isomorphic K (W.map (twist s)) (V.map (twist s)) :=
  (((iso_shift s h).symm (simple_shift s h).stable).trans
    (e.shift h.simple.stable _ _)).trans (iso_shift s h')

lemma Model.twisted {π t} (h : Model K W π t) :
    Model K (W.map (twist s)) π (s + t) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r, map_map_twist ..⟩

end

end OAI.NumberTheory.Langlands.AEB
