module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Step
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorEvaluation

/-!
# Flat power comparison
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

lemma lift : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ {e} [Finite (IxOf X e)] {x : IxOf X e → F} {v A},
    TensorConnection (inc F) X e y A → FieldDatum k P e x v →
    ∀ r, Standard r →
      ∃ (t : ★ TensorExpr) (_ : Finite (IxOf X t)) (p : Z X t)
        (z : IxOf X t → F) (C : Coeff F (IxOf X t)),
        ShotAt e v r t p ∧
        (center P t).val *ᵥ (inc F ∘ z) = zComplex ∘ asVec ℤ _ p ∧
        TensorConnection (inc F) X t y C ∧
        ∀ D, covK A D x = 0 → covK C D z = 0 := by
  eventually M =>
  intro _ _ X H f F k G y P sun e _ x v A dot gem r sr
  have := ‡indexWorld
  have := ‡finite_index sun.limited
  refine Standard.induction ?_ ?_ sr
  · obtain ⟨t,p,h,u,one⟩ : ∃ (t : ★ TensorExpr) (p : Z X t), ShotAt e v 0 t p ∧ ☆(t = .one) ∧ ☆(p = 1) := by
      transfer; exact ⟨.one,beam e v 0,⟨rfl,HEq.rfl⟩,rfl,beam_zero ..⟩
    have st := ‡shot_stock h gem.stock standard_zero
    have := ‡finite_track sun.limited sun.good st
    obtain ⟨C,c⟩ := (‡writing sun st).1
    refine ⟨t,inferInstance,p,1,C,h,?_,c,?_⟩
    · rw [show inc F ∘ (1 : IxOf X t → F) = 1 from funext fun _ => _root_.map_one _]
      unfold center zComplex
      lin_transfer [u,one]
      rintro rfl rfl
      erw [TensorExpr.eval_one,Units.val_one,one_mulVec]
      ext; simp
    · intro D _
      obtain ⟨d,hd⟩ := ‡exists_tempo sun.place D
      have eq : C D = 0 := by
        apply Matrix.map_injective (inc F).injective
        beta_reduce
        rw [c D d hd, Matrix.map_zero _ (_root_.map_zero _)]
        lin_transfer [u]
        rintro rfl
        rfl
      ext i
      simp [covK,eq,cov_apply]
  · intro r sr ih
    obtain ⟨s,_,w,a,B,h,comp,b,idle⟩ := ih
    obtain ⟨t,p,m,h',tag,vec⟩ := ‡step h
    have st := ‡shot_stock h' gem.stock (sr.add standard_one)
    have := ‡finite_track sun.limited sun.good st
    obtain ⟨C,c⟩ := (‡writing sun st).1
    refine ⟨t,inferInstance,p,pack m.eqv x a,C,h',?_,c,?_⟩
    · have eq : center P t = glReindex m.eqv.symm
          (glTens (glSum (center P e,1),center P s)) := by
        unfold center
        lin_transfer [tag]
        rintro ⟨rfl,rfl⟩
        rw [TensorExpr.eval_tens,TensorExpr.eval_plus,TensorExpr.eval_one]
        rfl
      rw [eq,vec,pack_map,pack_action,gem.comparison,comp,pack_map]
    · intro D zero
      obtain ⟨d,hd⟩ := ‡exists_tempo sun.place D
      have eq : C D = (Period.cross (fromBlocks (A D) 0 0 0) (B D)).submatrix m.eqv m.eqv := by
        apply Matrix.map_injective (inc F).injective
        beta_reduce
        rw [c D d hd, ← submatrix_map,cross_map,fromBlocks_map,dot D d hd,b D d hd]
        simp only [Matrix.map_zero _ (_root_.map_zero _)]
        lin_transfer [tag]
        rintro ⟨rfl,rfl⟩
        rfl
      rw [covK,eq]
      exact pack_flat _ _ _ _ zero (idle D zero)

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
