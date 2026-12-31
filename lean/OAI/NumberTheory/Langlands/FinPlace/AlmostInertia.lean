module

public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FinPlace.InertiaFix
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Inertia at almost all places
-/

public section

open Filter NumberField

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma eventually_inertia_normalCore (U : OpenSubgroup (AbsGal K)) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ σ ∈ AbsGal.inertia v.Comp,
      v.loc.galMap σ ∈ U.toSubgroup.normalCore := by
  obtain ⟨M, _, f, hf, e⟩ := ClosureHom.exists_range U
  let := f.base.toAlgebra
  have : FiniteDimensional K M := hf
  have : NumberField M := NumberField.of_module_finite K M
  rw [← e]
  simp_rw [← unramOf_iff_loc]
  exact almost_every_unram _

lemma eventually_inertia (U : OpenSubgroup (AbsGal K)) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ σ ∈ AbsGal.inertia v.Comp,
      v.loc.galMap σ ∈ U :=
  (eventually_inertia_normalCore U).mono fun _ h σ hσ =>
    U.toSubgroup.normalCore_le (h σ hσ)

lemma eventually_map_inertia (f : K →+* L) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ w : FinPlace L, w.restrict f = v →
      ∀ b : ClosureHom v.Comp w.Comp, Continuous b.base →
        (AbsGal.inertia w.Comp).map b.galMap.toMonoidHom = AbsGal.inertia v.Comp := by
  filter_upwards [almost_every_unram f] with v hv
  intro w he b hb
  let := f.toAlgebra
  exact b.map_inertia_of_unram hb ((ramIndex_comp (K := K) he).trans (hv w he))

lemma eventually_map_inertia' (f : K →+* L) :
    ∀ᶠ w : FinPlace L in cofinite, ∀ v : FinPlace K, w.restrict f = v →
      ∀ b : ClosureHom v.Comp w.Comp, Continuous b.base →
        (AbsGal.inertia w.Comp).map b.galMap.toMonoidHom = AbsGal.inertia v.Comp := by
  filter_upwards [almost_every_ramIdx f] with w hw
  intro v he b hb
  let := f.toAlgebra
  exact b.map_inertia_of_unram hb ((ramIndex_comp (K := K) he).trans hw)

end OAI.NumberTheory.Langlands.FinPlace
