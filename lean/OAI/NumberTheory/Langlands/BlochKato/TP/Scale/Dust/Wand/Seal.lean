module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shadow

/-!
# Wand compatibility with shadows

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust


namespace Wand

variable {f : F.A.End} (h : a.Wand f)
  {V : Fabric R T} {j : F.A ⟶d V.A} {p} (s : a.Shadow p V j)
  {f' : V.A.End}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma «seal» (comm : ∀ x, j.f (f.f x) = f'.f (j.f x)) (v) :
    s.seal.f (h.liftBridge.f v) = f'.f (s.seal.f v) := by
  obtain ⟨v,rfl⟩ := a.gate_surj v
  exact comm (a.prior.f v)

lemma seal_slot (comm : ∀ x, j.f (f.f x) = f'.f (j.f x))
    {r} (c : F.Carries F f r) (d : V.Carries V f' r) {u} (e : t + r ≤ u) (v) :
    (s.seal_goes.map K u).f (((h.carriesBridge c).map K e).f v) =
      (d.map K e).f ((s.seal_goes.map K t).f v) := by
  obtain ⟨v,rfl⟩ := a.bridge.rf_surj _ _ v
  simp only [Fabric.Goes.map_rf, Fabric.Carries.map_rf]
  exact congrArg _ (Subtype.ext (h.seal s comm v.val))

end Wand

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
