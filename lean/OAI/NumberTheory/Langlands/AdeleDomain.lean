module

public import OAI.NumberTheory.Langlands.PoissonAdelic
public import OAI.NumberTheory.Langlands.PureSB
import OAI.NumberTheory.Langlands.PureScalar
import OAI.NumberTheory.Langlands.PureRapid
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.Adele.GlobalStdCharacter

/-!
# Adelic covolume and Poisson
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Adele

open _root_.MeasureTheory

theorem StrictDomain.volume_eq_one {D} (hd : StrictDomain K D) : haar K D = 1 := by
  obtain ⟨f, hf, h⟩ := exists_tensor_theta_one K Unit
  have hψ := stdCharacter_isGlobal K
  have hg := hf.fourier hψ
  exact hψ.volume_aux hd (hf.fourierGlobalVec hψ) (hf.fourierGlobalVec_fourier hψ)
    hf.continuous hg.continuous hf.integrable hg.integrable
    (hf.rapid.continuous_periodize hf.continuous)
    (hg.rapid.continuous_periodize hg.continuous)
    hf.rapid.summable_diagonal hg.rapid.summable_diagonal
    (by rw [h]; exact one_ne_zero)

variable (K)

theorem hasDomain : ∃ D : Set (Adele K), MeasurableSet D ∧ IsCompact (closure D) ∧
    haar K D = 1 ∧ ∀ x, ∃! a, algebraMap K (Adele K) a + x ∈ D := by
  obtain ⟨D, hd⟩ := exists_strictDomain K
  exact ⟨D, hd.measurableSet, hd.compact, hd.volume_eq_one, hd.unique⟩

end Adele

open _root_.MeasureTheory Adele

theorem AddCharacter.IsGlobal.poisson {ψ : AddCharacter (Adele K)} (hψ : ψ.IsGlobal)
    {ι : Type*} [Fintype ι] {f : (ι → Adele K) → ℂ} (hc : Continuous f)
    (hi : Integrable f (Measure.pi (fun _ => Adele.haar K)))
    (cp : Continuous (fun x => ∑' a : ι → K, f ((algebraMap K _ ∘ a) + x)))
    (hs : Summable (fun a => ψ.fourierGlobalVec f (algebraMap K _ ∘ a))) :
    ∑' a, f (algebraMap K _ ∘ a) =
      ∑' a, ψ.fourierGlobalVec f (algebraMap K _ ∘ a) := by
  obtain ⟨D, hd⟩ := exists_strictDomain K
  simpa [measureReal_def, hd.volume_eq_one] using hψ.poisson_aux hd hc hi cp hs

namespace IsPureSB

variable {ι : Type} [Fintype ι] {f : (v : Place K) → (ι → v.Comp) → ℂ}
  {ψ : AddCharacter (Adele K)}

theorem summable_diagonal (hf : IsPureSB f) :
    Summable (fun a => tensor f (algebraMap K _ ∘ a)) :=
  hf.rapid.summable_diagonal

theorem poisson_global (hf : IsPureSB f) (hψ : ψ.IsGlobal) :
    ∑' a, tensor f (algebraMap K _ ∘ a) =
      ∑' a, ψ.fourierGlobalVec (tensor f) (algebraMap K _ ∘ a) := by
  refine hψ.poisson hf.continuous hf.integrable (hf.rapid.continuous_periodize hf.continuous) ?_
  rw [hf.fourierGlobalVec hψ]
  exact (hf.fourier hψ).summable_diagonal

theorem poisson (hf : IsPureSB f) (hψ : ψ.IsGlobal) :
    ∑' a, tensor f (algebraMap K _ ∘ a) =
      ∑' a, tensor (fun v => (ψ.loc v).fourierVec (f v)) (algebraMap K _ ∘ a) := by
  rw [hf.poisson_global hψ, hf.fourierGlobalVec hψ]

end IsPureSB
end OAI.NumberTheory.Langlands
