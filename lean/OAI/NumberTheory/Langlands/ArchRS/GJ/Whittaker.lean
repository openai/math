module

public import OAI.NumberTheory.Langlands.ArchRS.Tools
public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
public import OAI.NumberTheory.Langlands.RS.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# GJ integral operator on Whittaker models

This file contains:

* `Good`, `eventually_good`: convergence and preservation of a model;
  the operators have jointly spanning image, even restricting to tests
  divisible by any prescribed determinant power.
* `WhFE`: functional equation in expansion form. Follows from
  `PairFE`, so applies to both Fourier signs.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]

open scoped Toolkit
open RS (tilde)

/-- Phrases some operator properties eventually on the right. -/
structure Good (V : Submodule ℂ (MGL n K → ℂ)) (a : LocalChar K) (s : ℂ) : Prop where
  converges : ∀ W ∈ V, Converges a W s
  converges_tilde : ∀ W ∈ V, Converges a⁻¹ (tilde W) s
  mem : ∀ W ∈ V, ∀ P ∈ matGauss n n K, T P a W s ∈ V
  spans (d : ℕ) : V ≤ Submodule.span ℂ
    {Y | ∃ P ∈ detGauss n K d, ∃ W ∈ V, T P a W s = Y}

variable [Toolkit] (χ : Fin n → LocalChar K)

private lemma exists_vector {s : ℂ} {a : LocalChar K} {v : (principal χ).Smooth}
    (hi : Converges a (coeff (ev χ) v) s)
    {P : Test n K} (hp : P ∈ matGauss n n K) :
    ∃ w ∈ kSpace (principal χ), ∀ L : (principal χ).Smooth →L[ℂ] ℂ,
      Converges a (coeff L v) s → T P a (coeff L v) s = coeff L w := by
  have : KTools K := inferInstance
  obtain ⟨d, k, w, hw, h, -⟩ :=
    exists_interp_pair (separates_ev χ) (Toolkit.wc _) hp hp a
  let c i := Z P a (coeff (shift (ev χ) (k i).val) v) s
  refine ⟨∑ i, c i • w i,
    (kSpace _).sum_mem (fun i _ => (kSpace _).smul_mem _ (mem_kSpace.mpr (hw i))),
    fun L hL => ?_⟩
  ext g
  have hL' : Converges a (coeff (shift L g) v) s := by
    rw [funext (coeff_shift L v g)]
    exact hL.translate _
  have hZ : Z P a (coeff (shift L g) v) s = ∑ i, c i * shift L g (w i) := h hi hL'
  rw [T, ← funext (coeff_shift L v g), hZ]
  change _ = shift L g _
  simp

private lemma converges_hilbert (π : HilbRep (MGL n K)) (a : LocalChar K) :
    ∀ᶠ s in comap Complex.re atTop, ∀ (L : π →L[ℂ] ℂ) (v : π.Smooth),
      Converges a (coeff (L.comp π.sVal) v) s := by
  obtain ⟨d, C, hC, h⟩ := ModerateGrowth.op π
  filter_upwards [converges_right n a d] with s hs L v
  refine hs _ ⟨continuous_coeff .., ‖L‖ * C * ‖v.val‖, by positivity, fun g => ?_⟩
  change ‖L (π.ρ g v.val)‖ ≤ _
  calc
    _ ≤ ‖L‖ * ‖π.ρ g v.val‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ((C * localHeight g ^ d) * ‖v.val‖) :=
      mul_le_mul_of_nonneg_left
        (((π.ρ g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h g) (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring

omit [MeasurableSpace K] [BorelSpace K] in
private lemma dense_of_dual {π : HilbRep (MGL n K)}
    {S : Submodule ℂ π.Smooth}
    (h : ∀ L : π →L[ℂ] ℂ, (∀ v ∈ S, L v = 0) → ∀ v ∈ kSpace π, L v = 0) :
    Dense (π.sVal '' (S : Set π.Smooth)) := by
  have : KTools K := inferInstance
  let U := S.map π.sVal.toLinearMap
  suffices π.sVal '' (kSpace π : Set π.Smooth) ⊆ closure (U : Set π) from fun x =>
    closure_minimal this isClosed_closure (KTools.dense_hilbert π x)
  rintro _ ⟨v, hv, rfl⟩
  change v.val ∈ U.topologicalClosure
  rw [← U.orthogonal_orthogonal_eq_closure]
  intro x hx
  exact h (innerSL ℂ x) (fun w hw =>
    (U.mem_orthogonal' x).mp hx _ ⟨w, hw, rfl⟩) _ hv

private lemma good_image (L : (principal χ).Smooth →L[ℂ] ℂ) (a : LocalChar K)
    (V : Submodule ℂ (MGL n K → ℂ))
    (hV : ∀ W, W ∈ V ↔ ∃ v ∈ kSpace (principal χ), coeff L v = W) :
    ∀ᶠ s in comap Complex.re atTop, Good V a s := by
  have : KTools K := inferInstance
  let L' := shift L (long n K)
  filter_upwards [converges_coeff L a, converges_coeff L' a⁻¹, converges_coeff (ev χ) a,
    converges_hilbert (principal χ) a] with s hc hc' hi hb
  constructor
  · intro W hW
    obtain ⟨v, -, rfl⟩ := (hV _).mp hW
    exact (hc v).1
  · intro W hW
    obtain ⟨v, -, rfl⟩ := (hV _).mp hW
    unfold tilde
    simpa only [L', Function.comp_def, coeff_shift] using (hc' v).2
  · intro W hW P hp
    obtain ⟨v, -, rfl⟩ := (hV _).mp hW
    obtain ⟨w, hw, h⟩ := exists_vector χ (hi v).1 hp
    exact (hV _).mpr ⟨w, hw, (h L (hc v).1).symm⟩
  intro d
  let R := Submodule.span ℂ {Y | ∃ P ∈ detGauss n K d, ∃ W ∈ V, T P a W s = Y}
  let S := kSpace (principal χ) ⊓ R.comap (coeff L).toLinearMap
  suffices kSpace (principal χ) ≤ S by
    intro W hW
    obtain ⟨v, hv, rfl⟩ := (hV _).mp hW
    exact (this hv).2
  apply KTools.stable_dense_principal inf_le_left
  · intro v hv k
    refine ⟨kSpace_stable hv.1 k, ?_⟩
    change coeff L _ ∈ R
    let B : (MGL n K → ℂ) →ₗ[ℂ] (MGL n K → ℂ) :=
      ⟨⟨fun W x => W (x * k.val), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    rw [← funext (fun g => coeff_mul L v g k.val)]
    suffices R ≤ R.comap B from this hv.2
    apply Submodule.span_le.mpr
    rintro _ ⟨P, hp, W, hW, rfl⟩
    change (fun x => T P a W s (x * k.val)) ∈ R
    simp_rw [T_mul]
    exact R.smul_mem _ (Submodule.subset_span
      ⟨_, left_mem_detGauss k.prop hp, W, hW, rfl⟩)
  apply dense_of_dual
  intro M hM v hv
  by_contra hne
  let L₀ := M.comp (principal χ).sVal
  have hn : coeff L₀ v 1 ≠ 0 := by rw [coeff_one]; exact hne
  obtain ⟨P, hp, hz⟩ := exists_Z_det_ne (dense_matGauss _ _) (hb M v)
    (continuous_coeff ..) hn d
  obtain ⟨w, hw, h⟩ := exists_vector χ (hi v).1 (detGauss_le hp)
  have hs : w ∈ S := ⟨hw, Submodule.subset_span
    ⟨P, hp, _, (hV _).mpr ⟨v, hv, rfl⟩, h L (hc v).1⟩⟩
  have e := congrFun (h L₀ (hb M v)) 1
  simp only [T, one_mul, coeff_one] at e
  exact hz (e.trans (hM w hs))

variable [PrincipalWh] {ψ : AddCharacter K}

omit [MeasurableSpace K] [BorelSpace K] in
private lemma image (hψ : ψ ≠ 1) :
    ∃ L, ∀ W, W ∈ KWhittaker ψ (principal χ) ↔
      ∃ v ∈ kSpace (principal χ), coeff L v = W := by
  obtain ⟨L, hL, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (PrincipalWh.ne_bot χ hψ)
  exact ⟨L, fun _ => mem_kWh_iff (PrincipalWh.unique χ) hψ hL hn⟩

lemma eventually_good (hψ : ψ ≠ 1) (a : LocalChar K) :
    ∀ᶠ s in comap Complex.re atTop, Good (KWhittaker ψ (principal χ)) a s := by
  obtain ⟨L, hL⟩ := image χ hψ
  exact good_image χ L a _ hL

/-- Whittaker expansion; simultaneous meromorphic continuations for
the operators on original and tilded Whittaker functions. -/
def WhFE (V : Submodule ℂ (MGL n K → ℂ)) (P Q : Test n K)
    (a : LocalChar K) (γ : Mer) : Prop :=
  ∀ W ∈ V, ∃ (d : ℕ) (Y : Fin d → MGL n K → ℂ) (c : Fin d → Mer),
    (∀ i, Y i ∈ V) ∧
    ∀ᶠ s in comap Complex.re atTop,
      (∀ i, c i ∈ Mer.Reg s) ∧ T P a W s = ∑ i, c i s • Y i ∧
      (∀ i, Mer.reflect 1 (γ * c i) ∈ Mer.Reg s) ∧
      T Q a⁻¹ (tilde W) s = ∑ i, Mer.reflect 1 (γ * c i) s • tilde (Y i)

variable {χ}

lemma PairFE.whFE {P Q : Test n K} {a : LocalChar K} {γ : Mer}
    (h : PairFE (principal χ) P Q a γ) (hψ : ψ ≠ 1) :
    WhFE (KWhittaker ψ (principal χ)) P Q a γ := by
  have : KTools K := inferInstance
  intro W hW
  obtain ⟨L, hL⟩ := image χ hψ
  obtain ⟨v, -, rfl⟩ := (hL _).mp hW
  obtain ⟨d, w, c, hw, hi, hj⟩ := h v
  refine ⟨d, fun i => coeff L (w i), c,
    fun i => (hL _).mpr ⟨_, mem_kSpace.mpr (hw i), rfl⟩, ?_⟩
  filter_upwards [hi, hj, converges_coeff L a, converges_coeff L a⁻¹]
    with s hi hj hc hc'
  refine ⟨hi.1, ?_, hj.1, ?_⟩
  · ext g
    rw [T, ← funext (coeff_shift L v g), Finset.sum_apply]
    have h0 : Converges a (coeff L v ∘ MulEquiv.refl _) s := (hc v).1
    exact hi.2 _ (h0.shift _)
  · ext g
    let g' := long n K * contragredient g
    have e : (fun x => tilde (coeff L v) (g*x)) =
        coeff (shift L g') v ∘ contragredient := by
      ext; simp [g', tilde, coeff_shift, mul_assoc]
    rw [T, e, Finset.sum_apply]
    exact hj.2 _ ((hc' v).2.shift _)

end OAI.NumberTheory.Langlands.ArchRS.GJ
