module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Indices
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorEvaluation

/-!
# PowerFrame slots draft
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

attribute [local linStar] cross_ns.linRule

lemma draft : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ (c : ℕ),
    ∀ {u v L} (W : Token F y k P c u) (Y : Token F y k P c v),
    u ≤ L → v ≤ L → ∀ h,
    ∃ (t : ★ TensorExpr) (_ : Finite (IxOf X t))
      (J : Type) (_ : DecidableEq J) (_ : Fintype J) (_ : FrameIx J)
      (e : Layout (IxOf X t) J (IxOf X W.e) (IxOf X Y.e)),
      FinStock t ∧ h ≤ Fintype.card J ∧
      ☆(X.X.bud * Period.cost t) ≤ (L : ★ ℕ) ∧ c * ☆(Period.cost t) ≤ (L : ★ ℕ) ∧
      center P t = slotData e (center P W.e) (center P Y.e) ∧
      (∀ a, rider f a t = slotData e (rider f a W.e) (rider f a Y.e)) ∧
      ∀ A, TensorConnection (inc F) X t y A → ∀ D, compatible e W.pen Y.pen D (covK A D) := by
  eventually M =>
  intro _ _ X H f F k G y P sun c u v L W Y hu hv h
  have := ‡indexWorld
  obtain ⟨U,_,us,count,unit⟩ := ‡rack sun h
  obtain ⟨t,_,m,st,paid,tag⟩ := ‡curtain sun us unit W Y hu hv
  refine ⟨t,inferInstance,IxOf X U,inferInstance,inferInstance,inferInstance,
    m.eqv,st,count,by transfer [paid.1]; assumption,paid.2,?_,?_,?_⟩
  · unfold slotData frame loom center
    lin_transfer [tag,unit]
    rintro ⟨rfl,rfl⟩ ⟨a,rfl⟩
    unfold slots
    rw [TensorExpr.eval_plus,TensorExpr.eval_plus,TensorExpr.eval_tens,eval_unitsExpr]
    rfl
  · intro a
    unfold slotData frame loom rider
    lin_transfer [tag,unit]
    rintro ⟨rfl,rfl⟩ ⟨b,rfl⟩
    simp only [MumfordTate.gammaOn,MonoidHom.comp_apply]
    unfold slots
    rw [TensorExpr.eval_plus,TensorExpr.eval_plus,TensorExpr.eval_tens,eval_unitsExpr]
    rfl
  · intro A da D
    obtain ⟨B,b⟩ := (‡writing sun W.gem.stock).1
    obtain ⟨C,d⟩ := (‡writing sun Y.gem.stock).1
    have := ‡finite_index sun.limited
    obtain ⟨v,hv⟩ := ‡exists_tempo sun.place D
    have eq : A D = (fromBlocks 0 0 0 (fromBlocks (B D) 0 0
        (Period.cross 0 (C D)))).submatrix m.eqv m.eqv := by
      apply Matrix.map_injective (inc F).injective
      simp only [← submatrix_map,fromBlocks_map,cross_map,
        Matrix.map_zero _ (_root_.map_zero _),da D v hv,b D v hv,d D v hv]
      lin_transfer [tag,unit]
      rintro ⟨rfl,rfl⟩ ⟨a,rfl⟩
      unfold slots
      rw [lieAction_plus,lieAction_plus,lieAction_tens,pulse_unitsExpr]
      rfl
    rw [covK,eq]
    exact compatible_of_slots m.eqv D _ _ (W.reads b D) (Y.reads d D)

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
