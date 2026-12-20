module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Base
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.BaseRaw
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Reflect
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Twist
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorReflect

/-!
# Aliasing by generic replacement

Supply alias base principle using FreeReplacement on the generic functor,
then coherent base change along the resulting generic equivalence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet

theorem provideBase [Strictifier] [FreeReplacement] [Reflection] : Base where
  aliasing {V W} _ _ _ _ H := by
    obtain ⟨G, _, _, _, _, _, p, _, _, _, _, _, _, h, _, _, _, _, fib, α, a⟩ :=
      FreeReplacement.aliasing H.g
    let := p.reflect_biexact
    let := p.liftRectangle
    have := p.liftRect
    let := p.pullLength
    have := p.pullLength_lengthPreserving
    have := p.reflect_ranked
    have := p.reflect_productLength

    -- Section from triangle lift (using H.g composed identity).
    obtain ⟨q, _, _, _, _, e, -⟩ :=
      a.lift (Map.Trans.refl (H.g.comp V.G.idMap))
        (Map.Trans.isId_refl _).isIso (Map.Trans.monoidal_refl _)
    obtain ⟨O, strict, rawMap, o, eqv⟩ := raw_base p q e
    let F := rawMap.changeG p o
    have : F.c.IsEquiv := eqv
    have : F.g.IsEquiv := inferInstanceAs p.IsEquiv
    let := core F
    have := reflect_dense F
    let r : Strong O.coh V := strong F
    have : r.c.IsEquiv := eqv
    have : r.g.IsEquiv := inferInstanceAs p.IsEquiv
    have : r.g.IsoFib := inferInstanceAs p.IsoFib
    have := reflect_trimmed r
    have tr : r.Trim := (Strong.WeakTrim.of_equiv r).upgrade

    obtain ⟨H', oh, b⟩ := twist (H.comp r) (g := h) α a.isIso a.monoidal
    exact ⟨O.coh, _, _, _, r, tr, H'.changeG h oh, fib, α, a, b⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
