module

public import OAI.NumberTheory.Langlands.AEB.Twist
import OAI.NumberTheory.Langlands.AutCentral
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.FiniteIdeleStructure

/-!
# Centering

The finite ideles act on an HC module by scalars (Dixmier).
Their density in the idele class group then gives a central character,
and purely algebraic isomorphisms must even preserve this character.

This allows centering and will also detect the real twist of the label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

open Analysis.Langlands Langlands

set_option autoImplicit false

open Langlands.MGL
open scoped ComplexConjugate NNReal

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "Z" => scalar (Fin n)

variable {K : Subgroup (ArchGL n F)}
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)}

/-- Center acts via c. -/
structure HasWeight (W : Submodule ℂ (G → ℂ)) (c : Idele F → ℂ) : Prop where
  continuous : Continuous c
  value (z : Idele F) {f} (hf : f ∈ W) : right (Z z) f = c z • f

/-- For a dense set of z we can realize right translation by scalar z
on any form via a scalar with archimedean component 1. -/
private lemma induction_scalar {p : Idele F → Prop}
    (hc : IsClosed {z | p z})
    (h : ∀ z w : Idele F, arch (Z w) = (1 : ArchGL n F) →
      (∀ f : G → ℂ, Base f → right (Z z) f = right (Z w) f) → p z)
    (z : Idele F) : p z := by
  have hd := (IdeleClass.denseRange_ofFinite F).preimage
    (IdeleClass.isOpenQuotientMap_mk F).isOpenMap
  refine closure_minimal ?_ hc (hd z)
  rintro z ⟨u, hu⟩
  rw [← IdeleClass.mk_ofFinite] at hu
  let w := Idele.ofFinite F u
  refine h z w ?_ ?_
  · funext v
    change eval v.toPlace (Z (Idele.ofFinite F u)) = 1
    rw [eval_scalar, Idele.ofFinite_infinite, map_one]
  · intro f hf
    obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one (z/w)).mp (by rw [map_div, ← hu, div_self'])
    funext g
    rw [← eq_div_iff_mul_eq'.mp ha, right_apply, right_apply, map_mul, ← mul_assoc,
      ← Matrix.GeneralLinearGroup.scalar_commute _ g, mul_assoc, ← rat_scalar, hf.rational]

private lemma HC.scalar_of_arch (h : HC K W) {w : Idele F}
    (hw : arch (Z w) ∈ K) :
    ∃ a : ℂ, ∀ f ∈ W, right (Z w) f = a • f := by
  obtain ⟨a, ha⟩ := h.scalar (h.op (.rt (Z w) hw)) (by
    intro i x y e
    change act K i (right (Z w) x.val) = right (Z w) y.val
    rw [← e]
    cases i with
    | rt g _ =>
      rw [act, ← right_mul, ← right_mul, Matrix.GeneralLinearGroup.scalar_commute]
    | lie X =>
      funext g
      simp only [act, D, right_apply]
      simp only [mul_assoc, Matrix.GeneralLinearGroup.scalar_commute])
  exact ⟨a, fun f hf => congrArg Subtype.val (ha ⟨f, hf⟩)⟩

lemma HC.weight (h : HC K W) : ∃ c, HasWeight W c := by
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.simple.ne
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hn
  let c (z : Idele F) := right (Z z) f g / f g
  have hc : Continuous c :=
    ((h.base hf).continuous.comp (continuous_const.mul continuous_scalar)).div_const _
  refine ⟨c, hc, fun z f' hf' => funext fun g' => ?_⟩
  revert z
  refine induction_scalar (n := n) (isClosed_eq ?_ ?_) ?_
  · exact (h.base hf').continuous.comp (continuous_const.mul continuous_scalar)
  · exact hc.mul continuous_const
  · intro z w hw e
    obtain ⟨a, ha⟩ := h.scalar_of_arch (w := w) (by rw [hw]; exact K.one_mem)
    have : c z = a := by
      unfold c
      rw [e _ (h.base hf), ha _ hf]
      exact mul_div_cancel_right₀ a hg
    rw [e _ (h.base hf'), ha _ hf', this]

variable {c : Idele F → ℂ}

lemma HasWeight.eq_of_iso (hc : HasWeight W c) (h : HC K W)
    {V c'} (hc' : HasWeight V c') (h' : HC K V) (i : Isomorphic K W V) :
    c = c' := by
  obtain ⟨e, he⟩ := i
  have := h.simple.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  exact funext (induction_scalar (n := n) (isClosed_eq hc.continuous hc'.continuous)
    (fun z w hw hz => by
      let i : Cmd K := .rt (Z w) (by rw [hw]; exact K.one_mem)
      have t := he i x (c z • x) ((hz _ (h.base x.property)).symm.trans (hc.value z x.property))
      change right (Z w) _ = _ at t
      rw [← hz _ (h'.base (e x).property), hc'.value z (e x).property, map_smul] at t
      have hn : e x ≠ 0 := by rw [← map_zero e, Ne, e.injective.eq_iff]; exact hx
      exact smul_left_injective ℂ hn (Subtype.ext t.symm)))

lemma HasWeight.unitary (hc : HasWeight W c) (h : HC K W)
    (hu : Unitarizable K W) : ∀ z, ‖c z‖ = 1 := by
  obtain ⟨b, -, pos, hb, -⟩ := hu
  have := h.simple.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  refine induction_scalar (n := n) (isClosed_eq hc.continuous.norm continuous_const) ?_
  intro z w hw hz
  have t := (hz _ (h.base x.property)).symm.trans (hc.value z x.property)
  have he := hb (Z w) (by rw [hw]; exact K.one_mem) x x (c z • x) (c z • x) t t
  rw [LinearMap.map_smulₛₗ b, LinearMap.smul_apply, map_smul, smul_smul, Complex.conj_mul',
    smul_eq_mul] at he
  have e : (‖c z‖ : ℂ) ^ 2 = 1 := by
    refine mul_right_cancel₀ ?_ (he.trans (one_mul _).symm)
    exact fun e => (pos x hx).ne' (congrArg Complex.re e)
  have : ‖c z‖ ^ 2 = 1 ^ 2 := by rw [one_pow]; exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp this

lemma HasWeight.split_value (hc : HasWeight W c)
    {f} (hf : f ∈ W) (t : Multiplicative ℝ) (g : G) :
    f (split n F t * g) = c (splitUnit n F t) * f g := by
  rw [(split_commute ..).eq]
  exact congrFun (hc.value _ hf) g

private lemma HasWeight.param (hc : HasWeight W c) (hn : W ≠ ⊥) :
    ∃ s : ℂ, ∀ t : Multiplicative ℝ, c (splitUnit n F t) =
      Complex.exp (s * t.toAdd) := by
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let χ : Idele F →* ℂ :=
    { toFun := c
      map_one' := smul_left_injective ℂ hne (by
        dsimp only
        rw [← hc.value _ hf, one_smul, map_one]
        exact funext fun _ => congrArg f (mul_one _))
      map_mul' x y := smul_left_injective ℂ hne (by
        dsimp only
        rw [← hc.value _ hf, map_mul, right_mul, hc.value y hf,
          map_smul, hc.value x hf, smul_smul, mul_comm]) }
  let χu : Idele F →ₜ* ℂˣ :=
    ⟨χ.toHomUnits, Units.continuous_iff.mpr ⟨hc.continuous, by
      change Continuous (fun x => ((χ.toHomUnits x)⁻¹ : ℂˣ).val)
      simp only [← map_inv]
      exact hc.continuous.comp continuous_inv⟩⟩
  obtain ⟨s, hs⟩ := cpowHom_surjective ((χu.comp (splitUnit n F)).comp logEquiv)
  refine ⟨s, fun t => ?_⟩
  rw [← coe_cpowHom_exp, hs]
  change _ = c (splitUnit n F (logEquiv (logEquiv.symm t)))
  rw [logEquiv.apply_symm_apply]

lemma HC.center [NeZero n] (h : HC K W) :
    ∃ s, Centered (W.map (twist s)) := by
  obtain ⟨c, hc⟩ := h.weight
  obtain ⟨s, hs⟩ := hc.param h.simple.ne
  refine ⟨-s, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ t g
  have : c (splitUnit n F t) = nu s (split n F t) := by
    rw [hs, nu_apply, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (detNorm_pos _).ne'),
      ← Complex.ofReal_log (detNorm_pos _).le, detNorm_split, Real.log_exp, mul_comm]
  rw [twist_apply, twist_apply, hc.split_value hf, this, map_mul,
    nu_neg (split n F t), mul_mul_mul_comm, inv_mul_cancel₀ (nu_ne_zero _ _), one_mul]

end OAI.NumberTheory.Langlands.AEB
