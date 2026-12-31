module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Rate
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.BlochKato.Price.Laws
import OAI.NumberTheory.Langlands.TFun.EquivBack

/-! # Stabilization theorem statement -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac

/-- Any small O-linear tensor category (tp conventions) has a site
presentation up to O-linear tensor equivalence. -/
class Stabilization : Prop where
  present {O : Type} [CommRing O] (C : Venue O) :
    ∃ (D : Site O) (u : D.Frame) (F : TFun C (D.venue u)),
      VLinear F ∧ F.IsEquiv

theorem Stabilization.ranked [Stabilization] {O : Type} [CommRing O]
    (C : Venue O) (r : Rank C) :
    ∃ (D : Site O) (u : D.Frame) (t : D.Rate) (F : TFun C (D.venue u)),
      VLinear F ∧ F.IsEquiv ∧ r.Keeps (t.rank u) F := by
  obtain ⟨D, u, F, l, h⟩ := Stabilization.present C
  let r' := r.pull (F.inverse h)
  refine ⟨D, u, r'.rate, F, l, h, ?_⟩
  intro X Y f
  refine (r'.pool_eq (F.map f)).trans ?_
  exact (r.same ((F.η h).app X) ((F.η h).app Y)
    ((F.η h).natural f)).symm

end OAI.NumberTheory.Langlands.BlochKato.Price
