module

public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
import OAI.NumberTheory.Langlands.FinPlace.Different
import OAI.NumberTheory.Langlands.FinPlace.Indices

public section

open Filter NumberField

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma almost_every_ramIdx (f : K →+* L) :
    ∀ᶠ w : FinPlace L in cofinite, w.ramIdxOf f = 1 := by
  let := f.toAlgebra
  have hn : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  filter_upwards [eventually_multiplicity hn] with w hw
  rw [multiplicity_rel_different, diffExp, ramIndex_comp rfl] at hw
  have : 0 < w.ramIdx K := ramIdx_pos ..
  change w.ramIdx K = 1
  omega

lemma almost_every_unram (f : K →+* L) :
    ∀ᶠ v : FinPlace K in cofinite, v.UnramOf f := by
  have h := (eventually_cofinite.mp (almost_every_ramIdx f)).image (fun w => w.restrict f)
  refine h.subset fun v hv => ?_
  by_contra he
  exact hv fun w hw => by_contra fun h => he ⟨w, h, hw⟩

end OAI.NumberTheory.Langlands.FinPlace
