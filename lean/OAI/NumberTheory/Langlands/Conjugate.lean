module

public import OAI.NumberTheory.Langlands.MerRegular
public import OAI.NumberTheory.Langlands.MerUnits.Gamma
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Complex conjugation as an involution on meromorphic functions
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands

namespace Mer

theorem tendsto_punct_conj (z : ℂ) : Tendsto conj (𝓝[≠] z) (𝓝[≠] conj z) :=
  Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    (fun _ h => fun h' => h ((starRingEnd ℂ).injective h'))

theorem analyticAt_conj_conj {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at *
  filter_upwards [Complex.continuous_conj.continuousAt.eventually hf] with w hw
  exact differentiableAt_conj_conj_iff.mpr hw

theorem nf_conj_conj {f : ℂ → ℂ} {z : ℂ} (h : MeromorphicNFAt f (conj z)) :
    MeromorphicNFAt (conj ∘ f ∘ conj) z ∧
    meromorphicOrderAt (conj ∘ f ∘ conj) z = meromorphicOrderAt f (conj z) := by
  rcases id h with hf | ⟨n, g, hg, hne, he⟩
  · have h' : conj ∘ f ∘ conj =ᶠ[𝓝 z] 0 := by
      filter_upwards [Complex.continuous_conj.continuousAt.eventually hf] with w hw
      simp [hw]
    exact ⟨.inl h', (meromorphicOrderAt_eq_top_iff.mpr
      (h'.filter_mono nhdsWithin_le_nhds)).trans
        (meromorphicOrderAt_eq_top_iff.mpr (hf.filter_mono nhdsWithin_le_nhds)).symm⟩
  · have hg' := analyticAt_conj_conj hg
    have hn' : (conj ∘ g ∘ conj) z ≠ 0 := by simp [hne]
    have he' : conj ∘ f ∘ conj =ᶠ[𝓝 z] (· - z) ^ n • (conj ∘ g ∘ conj) := by
      filter_upwards [Complex.continuous_conj.continuousAt.eventually he] with w hw
      simp [hw, smul_eq_mul]
    have hnf : MeromorphicNFAt (conj ∘ f ∘ conj) z := .inr ⟨n, _, hg', hn', he'⟩
    refine ⟨hnf, Eq.trans (b := ↑n) ?_ ?_⟩

    · exact (meromorphicOrderAt_eq_int_iff hnf.meromorphicAt).mpr
        ⟨_, hg', hn', he'.filter_mono nhdsWithin_le_nhds⟩
    · exact ((meromorphicOrderAt_eq_int_iff h.meromorphicAt).mpr
        ⟨_, hg, hne, he.filter_mono nhdsWithin_le_nhds⟩).symm

def conjAux (f : Mer) : Mer :=
  ⟨conj ∘ f ∘ conj, fun _ => (nf_conj_conj (f.nf _)).1⟩

/-- Conjugate by complex conjugation. -/
def conjugate : Mer →+* Mer where
  toFun := conjAux
  map_zero' := ext fun _ => map_zero conj
  map_one' := ext fun _ => map_one conj
  map_add' f g := by
    apply eq_of_eventuallyEq (z := 0)
    refine EventuallyEq.trans ?_ (eventuallyEq_add _ _ _).symm
    filter_upwards [(tendsto_punct_conj 0).eventually (eventuallyEq_add f g _)] with z hz
    exact (congrArg conj hz).trans (map_add conj _ _)
  map_mul' f g := by
    apply eq_of_eventuallyEq (z := 0)
    refine EventuallyEq.trans ?_ (eventuallyEq_mul _ _ _).symm
    filter_upwards [(tendsto_punct_conj 0).eventually (eventuallyEq_mul f g _)] with z hz
    exact (congrArg conj hz).trans (map_mul conj _ _)

@[simp] theorem conjugate_apply (f : Mer) (z : ℂ) :
    conjugate f z = conj (f (conj z)) := rfl

@[simp] theorem meromorphicOrderAt_conjugate (f : Mer) (z : ℂ) :
    meromorphicOrderAt (conjugate f) z = meromorphicOrderAt f (conj z) :=
  (nf_conj_conj (f.nf _)).2

@[simp] theorem conjugate_mem_Reg (f : Mer) (z : ℂ) :
    conjugate f ∈ Reg z ↔ f ∈ Reg (conj z) := by simp [mem_Reg_iff]

@[simp] theorem conjugate_conjugate (f : Mer) : conjugate (conjugate f) = f := by ext; simp

@[simp] theorem conjugate_const (c : ℂ) : conjugate (const c) = const (conj c) := rfl

theorem conjugate_translate (f : Mer) (b : ℂ) :
    conjugate (translate b f) = translate (conj b) (conjugate f) := by ext; simp

theorem conjugate_reflect (f : Mer) (b : ℂ) :
    conjugate (reflect b f) = reflect (conj b) (conjugate f) := by ext; simp

end Mer
namespace MerUnits

/-- Conjugate by complex conjugation. -/
def conjugate : MerUnits →* MerUnits := Units.map Mer.conjugate.toMonoidHom

@[simp] theorem val_conjugate (f : MerUnits) :
    val (conjugate f) = Mer.conjugate (val f) := rfl

@[simp] theorem conjugate_apply (f : MerUnits) (z : ℂ) :
    conjugate f z = conj (f (conj z)) := rfl

@[simp] theorem ord_conjugate (f : MerUnits) (z : ℂ) :
    (conjugate f).ord z = f.ord (conj z) := by
  rw [ord_eq_iff, ← meromorphicOrderAt_eq]
  exact Mer.meromorphicOrderAt_conjugate (val f) z

@[simp] theorem conjugate_conjugate (f : MerUnits) : conjugate (conjugate f) = f := by ext; simp

@[simp] theorem conjugate_const (c : ℂˣ) :
    conjugate (const c) = const (Units.map (starRingEnd ℂ).toMonoidHom c) := by ext; simp

theorem conjugate_translate (f : MerUnits) (b : ℂ) :
    conjugate (translate b f) = translate (conj b) (conjugate f) := by ext; simp

theorem conjugate_reflect (f : MerUnits) (b : ℂ) :
    conjugate (reflect b f) = reflect (conj b) (conjugate f) := by ext; simp

@[simp] theorem conjugate_expLinear (a : ℂ) :
    conjugate (expLinear a) = expLinear (conj a) := by ext; simp [← Complex.exp_conj]

@[simp] theorem conjugate_X : conjugate X = X := by ext; simp

@[simp] theorem conjugate_Gamma : conjugate Gamma = Gamma := by
  ext; simp [Complex.Gamma_conj]

@[simp] theorem conjugate_Gammaℝ : conjugate Gammaℝ = Gammaℝ := by
  rw [Gammaℝ, map_mul, conjugate_expLinear]
  have hl : conj (Complex.log Real.pi) = Complex.log Real.pi := by
    rw [← Complex.ofReal_log Real.pi_pos.le]
    simp
  rw [map_div₀, map_neg, hl, map_ofNat]
  congr 1
  ext z
  simp [← Complex.Gamma_conj, map_ofNat]

@[simp] theorem conjugate_Gammaℂ : conjugate Gammaℂ = Gammaℂ := by
  simp [Gammaℂ_eq, conjugate_translate]

end MerUnits
end OAI.NumberTheory.Langlands
