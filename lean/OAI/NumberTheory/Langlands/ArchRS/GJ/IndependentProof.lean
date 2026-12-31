module

public import OAI.NumberTheory.Langlands.ArchRS.Tools
public import OAI.NumberTheory.Langlands.ArchRS.Independent
import OAI.NumberTheory.Langlands.Mellin

/-!
# Independence of gamma factors, via GJ

For two principal series with a common nonzero quotient, take a nonzero
matrix coefficient coming from both. Use the GJ functional equation with
this coefficient (and the same coefficient composed with contragredient).
There is some test with zeta integral not identically zero. Comparing
gives the desired equality.

This module assumes the GJ inputs `Toolkit` (in particular Tate theory,
arch Lie induction/evaluation and moderate growth, not Whittaker theory).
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

/-- Agreement on the right. -/
def Matches (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (I : Mer) : Prop :=
  I =ᶠ[comap Complex.re atTop] Z P a W

variable {a : LocalChar K} {W : MGL n K → ℂ} {P Q : Test n K}

lemma Matches.unique {I J} (hi : Matches P a W I) (hj : Matches P a W J) : I = J :=
  Mer.ext_right (hi.trans hj.symm)

lemma Matches.agrees {I} (hi : Matches P a W I)
    {r : ℝ} (hc : ∀ s : ℂ, r < s.re → Converges a W s)
    {s : ℂ} (hs : r < s.re) :
    I s = Z P a W s := by
  have h : AnalyticOnNhd ℂ (Z P a W) {t | r < t.re} := fun t ht =>
    analyticAt_Z ((Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ht)).mono hc)
  exact (Mer.agrees_of_eq_right h hi hs).2

lemma exists_matches_nonzero [GaussTools K] (hw : Continuous W) (hw₁ : W 1 ≠ 0)
    (hc : ∀ᶠ s in comap Complex.re atTop, Converges a W s) :
    ∃ P ∈ matGauss n n K, ∀ I, Matches P a W I → I ≠ 0 := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp (eventually_comap.mp hc)
  replace hr : ∀ s : ℂ, r < s.re → Converges a W s := fun s hs => hr _ hs.le _ rfl
  obtain ⟨s, hs⟩ : ∃ s : ℂ, r < s.re := ⟨r + 1, by simp⟩
  obtain ⟨P, hp, hne⟩ := exists_Z_det_ne (dense_matGauss _ _) (hr s hs) hw hw₁ 0
  refine ⟨P, detGauss_le hp, ?_⟩
  rintro _ h rfl
  exact hne (h.agrees hr hs).symm

variable {π : HilbRep (MGL n K)}

lemma Expansion.matches {θ : MGL n K ≃* MGL n K}
    {ι : Type} [Fintype ι] {w : ι → π.Smooth} {c : ι → Mer} {v : π.Smooth}
    (h : Expansion θ P a v w c) (L : π.Smooth →L[ℂ] ℂ)
    (hc : ∀ᶠ s in comap Complex.re atTop, Converges a (coeff L v ∘ θ) s) :
    Matches P a (coeff L v ∘ θ) (∑ i, Mer.const (L (w i)) * c i) := by
  filter_upwards [h, hc] with s hs hi
  rw [Mer.sum_apply (fun i _ => (Mer.Reg s).mul_mem (Mer.const_mem_Reg ..) (hs.1 i)), hs.2 L hi]
  exact Finset.sum_congr rfl fun _ _ => (Mer.const_mul_apply ..).trans (mul_comm ..)

lemma PairFE.matches [ModerateGrowth] {γ : Mer} (h : PairFE π P Q a γ)
    (L : π.Smooth →L[ℂ] ℂ) (v : π.Smooth) :
    ∃ I, Matches P a (coeff L v) I ∧
      Matches Q a⁻¹ (coeff L v ∘ contragredient) (Mer.reflect 1 (γ * I)) := by
  obtain ⟨_, w, c, -, hi, hj⟩ := h v
  refine ⟨_, hi.matches L ((converges_coeff L a).mono fun _ h => (h v).1), ?_⟩
  rw [Finset.mul_sum, map_sum]
  have e (i) : Mer.reflect 1 (γ * (Mer.const (L (w i)) * c i)) =
      Mer.const (L (w i)) * Mer.reflect 1 (γ * c i) := by
    rw [mul_left_comm, map_mul, Mer.reflect_const]
  simp_rw [e]
  exact hj.matches L ((converges_coeff L a⁻¹).mono fun _ h => (h v).2)

variable [Toolkit]
open scoped Toolkit

lemma quotient_matches {χ : Fin n → LocalChar K} (hχ : (principal χ).SmoothTo π)
    (L : π.Smooth →L[ℂ] ℂ) {v} (hv : v ∈ kSpace π) (hp : P ∈ matGauss n n K) :
    ∃ I, Matches P a (coeff L v) I ∧
      Matches (matFT (stdCharacter K) P) a⁻¹ (coeff L v ∘ contragredient)
        (Mer.reflect 1 ((twistGamma χ a).val * I)) := by
  have : KTools K := inferInstance
  obtain ⟨f, hd, he⟩ := hχ
  obtain ⟨w, -, hw⟩ := kSpace_lift hd he hv
  rw [← hw, ← coeff_comp L he]
  exact (pairFE χ hp a).matches _ _

private lemma unique_twistGamma [Nontrivial π] {χ χ' : Fin n → LocalChar K}
    (h : (principal χ).SmoothTo π) (h' : (principal χ').SmoothTo π) (a : LocalChar K) :
    twistGamma χ a = twistGamma χ' a := by
  have : KTools K := inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0⟩ := (KTools.dense_hilbert π).exists_mem_open
    (isClosed_singleton (X := π) (x := 0)).isOpen_compl ⟨x, hx⟩
  let L := (innerSL ℂ (π.sVal v)).comp π.sVal
  have hw : coeff L v 1 ≠ 0 := by
    rw [coeff_one]
    exact fun hw => hv0 (inner_self_eq_zero.mp hw)
  obtain ⟨P, hp, hne⟩ := exists_matches_nonzero (continuous_coeff ..) hw
    ((converges_coeff L a).mono fun _ h => (h v).1)
  obtain ⟨I, hi, hi'⟩ := quotient_matches (a := a) h L hv hp
  obtain ⟨J, hj, hj'⟩ := quotient_matches (a := a) h' L hv hp
  obtain rfl := hi.unique hj
  apply MerUnits.val_injective
  apply mul_right_cancel₀ (hne I hi)
  simpa using congrArg (Mer.reflect 1) (hi'.unique hj')

theorem independentOfToolkit : GammaIndependent where
  twistGamma_eq {n K} _ _ _ _ _ _ _ h h' a := by
    borelize K
    exact unique_twistGamma h h' a

end OAI.NumberTheory.Langlands.ArchRS.GJ
