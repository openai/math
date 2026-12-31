module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonDevice

-- internal

/-!
# Face estimator API

Depends only on beam, chart and scale data (not on either payload or the
collision calculation).

Small interface over the construction in `Device`, which also provides
internal lemmas to `Spectrum`. Here basic properties, no need to bring
in ray calculus or helicity formulas as public imports.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open Ep (K)

/-- Read the variation of a beam, with chart/scale adjustment from c.
See `Obs` for conventions. -/
def observe [Epoch] [Cur] (b : Base) (s : Sight) (f : Face)
    (δ : Base) (c : GFix) (df : FaceCoef) : Obs := /-impl-/
  Device.Panel.obs ⟨b, s, f⟩ ⟨δ, c, df⟩

/-- Basic bounds, polynomial and trace properties. -/
theorem observe_ok :
    Usually (∀ (b : ℋ Base) (s : ℋ Sight) (f : ℋ Face),
      Base.Ok b → Sight.Ok s b → Face.Ok f b s →
      ∀ (δ : ℋ Base) (c : ℋ GFix) (df : ℋ FaceCoef),
      Base.Sized δ 0.001 → GFix.Sized c 0.001 → Face.OkVar f df →
      Obs.Ok (observe b s f δ c df) s) := /-impl-/ by
  apply ladder.mono
  intro _ _ b s f hb hs hf δ c df hδ hc he
  have h : Device.Ready ⟨b, s, f⟩ ⟨δ, c, df⟩ := ⟨⟨hb, hs, hf⟩, hδ, hc, he⟩
  exact h.obs_ok

/-- The bias at the origin (candidate for resetting) has an internal moderate linear stencil. -/
theorem bias_stencil :
    Usually (∀ (b : ℋ Base) (s : ℋ Sight) (f : ℋ Face),
      Base.Ok b → Sight.Ok s b → Face.Ok f b s →
      ∃ L : ℋ (BiasInput →L[ℝ] ℝ), K.Bd 1.02 L ∧
        Ev (∀ δ c df, (observe b s f δ c df).bias 0 = L (biasInput δ c df))) := /-impl-/ by
  apply ladder.mono
  intro _ _ b s f hb hs hf
  have h : Device.Good ⟨b, s, f⟩ := ⟨hb, hs, hf⟩
  obtain ⟨L, hL, he⟩ := h.bias_stencil
  refine ⟨L, hL, ?_⟩
  evt [he]
  intro δ c df
  exact he ⟨δ, c, df⟩

/-- The nominal principal multiplier is a subpower unit. -/
theorem M_ok :
    Usually (∀ (b : ℋ Base) (s : ℋ Sight) (f : ℋ Face),
      Base.Ok b → Sight.Ok s b → Face.Ok f b s →
      ∀ x : ℋ (X 4), World x →
      K.Sym (0.8 * Ep.l) 0 (M s f) x ∧ K.Lo 0 (M s f x)) := /-impl-/ by
  apply ladder.mono
  intro _ _ b s f hb hs hf x hx
  have h : Device.Good ⟨b, s, f⟩ := ⟨hb, hs, hf⟩
  exact h.M_ok hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
