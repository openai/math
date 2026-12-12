module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Cost
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorEvaluation

/-!
# Augment invariant with constants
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

open OrderBound

lemma litter : ∀ᵂ M, ∀ {k : ★ ℝ}, Huge k → ∀ {F : CField} (C : Set F) [Fintype C],
    (∀ z ∈ C, FieldCondition k z) → ∀ {J : Type} [Fintype J],
    Fintype.card C ≤ Fintype.card J →
    ∃ (x : J → F) (i : J → ★ ℤ), inc F ∘ x = zComplex ∘ i ∧
      C ⊆ Set.range x ∧ ∀ j, Holds (Poly k) (zReal (i j)) := by
  eventually M =>
  intro k hk F C _ h J _ c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  let x := Function.extend e Subtype.val (0 : J → F)
  have dust (j) : FieldCondition k (x j) := by
    have hj : x j ∈ Set.range x := Set.mem_range_self _
    rw [show Set.range x = _ from Set.range_extend e.injective _ _] at hj
    rcases hj with ⟨a,b⟩|⟨_,_,b⟩ <;> rw [← b]
    · exact h _ a.property
    · refine ⟨0, by simp, (Poly.zero hk).of_le ?_⟩
      transfer; simp
  choose i hi cost using dust
  refine ⟨x,i,funext hi,fun z hz => ⟨e ⟨z,hz⟩,e.injective.extend_apply ..⟩,
    fun j => (cost j).of_le ?_⟩
  change |(i j : ★ℝ)| ≤ _
  transfer; exact le_rfl

lemma invariant : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ {e} [Finite (IxOf X e)], FinStock e → ∀ {w : Z X e}, ☆(MumfordTate.FixesTensor G e w) →
      Stays f e w := by
  eventually M =>
  intro _ _ X H f F k G y P s e _ stock w keep g
  obtain ⟨h,-,r⟩ := s.pay e stock
  unfold rider stone
  lin_transfer [keep,r]
  intro k r
  simpa using! (r.keeps w).mp k g

section
variable {K T I J : Type} [CommRing K]
  [Fintype T] [Fintype I] [Fintype J] [DecidableEq T] [DecidableEq I] [DecidableEq J]

lemma pair (m : T ≃ I ⊕ J) (g : GL I K) (x y) :
    (glReindex m.symm (glSum (g,1))).val *ᵥ (Sum.elim x y ∘ m) =
      Sum.elim (g.val *ᵥ x) y ∘ m := by
  rw [glReindex_val,reindex_apply,Equiv.symm_symm,glSum_val,
    submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,
    Function.comp_id,fromBlocks_mulVec_sumElim_diag,Units.val_one,one_mulVec]

end

lemma attach : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ (c : ℕ),
    ∀ {e} [Finite (IxOf X e)] {t : IxOf X e → F} {w A},
    TensorConnection (inc F) X e y A →
    FieldDatum k P e t w → ☆(MumfordTate.FixesTensor G e w) →
    ∀ {C : Set F}, C.Finite → (∀ z ∈ C, FieldCondition k z) →
      ∃ B, ∃ Y : Token F y k P c B,
        Stays f Y.e Y.v ∧
        ∀ D, Y.pen.X D Y.z = 0 → covK A D t = 0 ∧ ∀ z ∈ C, D z = 0 := by
  eventually M =>
  intro _ _ X H f F k G y P sun c e _ t w A dot gem keeps C cf dust
  let := cf.fintype
  obtain ⟨U,_,us,count,unit⟩ := ‡rack sun (Fintype.card C)
  obtain ⟨x,i,xcomp,xall,cheap⟩ := ‡litter sun.huge C dust count
  have := ‡indexWorld
  obtain ⟨T,b,h⟩ : ∃ (T : ★ TensorExpr) (b : iEquiv (IxOf X T) (IxOf X e ⊕ IxOf X U)),
      ☆(Tag X.X.n (e.plus U) T b) := by
    transfer; exact ⟨_,_,.hit⟩
  obtain ⟨m,rfl⟩ := ‡mirrored _ _ b
  have st : FinStock T := by
    refine ((gem.stock.add us).add standard_one).of_le ?_
    transfer [h]; rw [h.1,Period.stock]
  have := ‡finite_track sun.limited sun.good st
  let z := Sum.elim t x ∘ m.eqv
  obtain ⟨v,ev⟩ := ‡(asVec_surjective ℤ) (IxOf X T)
    (Sum.elim (asVec ℤ (IxOf X e) w) i ∘ m.eqv)
  have new : FieldDatum k P T z v := by
    refine ⟨st,(‡price sun.huge v).mpr ?_,?_⟩
    · rw [ev]
      intro j
      rw [Function.comp_apply]
      rcases m.eqv j with j|j
      · exact (‡price sun.huge w).mp gem.cheap j
      · exact cheap j
    · have eq : center P T = glReindex m.eqv.symm (glSum (center P e,1)) := by
        unfold center
        lin_transfer [h,unit]
        rintro ⟨rfl,rfl⟩ ⟨a,rfl⟩
        rw [TensorExpr.eval_plus,eval_unitsExpr]
        rfl
      unfold z
      rw [eq,ev,← Function.comp_assoc,Sum.comp_elim,pair,
        gem.comparison,xcomp, ← Function.comp_assoc,Sum.comp_elim]
  have stable : Stays f T v := by
    intro g
    have eq : rider f g T = glReindex m.eqv.symm (glSum (rider f g e,1)) := by
      unfold rider
      lin_transfer [h,unit]
      rintro ⟨rfl,rfl⟩ ⟨a,rfl⟩
      simp only [MumfordTate.gammaOn,MonoidHom.comp_apply]
      rw [TensorExpr.eval_plus,eval_unitsExpr]
      rfl
    rw [eq,ev,← Function.comp_assoc,Sum.comp_elim,pair]
    rw [‡invariant sun gem.stock keeps g]
  obtain ⟨a,hv⟩ := new.cheap
  obtain ⟨B,ab,paid⟩ := ‡paid_some sun.limited st c a
  have cut := ((cost_pow sun.huge a).of_le hv).mono (Nat.cast_le.mpr ab)
  obtain ⟨⟨R,r⟩,p,rp⟩ := ‡writing sun st
  refine ⟨B,⟨T,z,v,new,p,rp,fun j => cut.of_le (‡bead v j),paid⟩,stable,?_⟩
  intro D zero
  have := ‡finite_index sun.limited
  obtain ⟨d,hd⟩ := ‡exists_tempo sun.place D
  have eq : R D = (fromBlocks (A D) 0 0 0).submatrix m.eqv m.eqv := by
    apply Matrix.map_injective (inc F).injective
    simp only [← submatrix_map,fromBlocks_map,
      Matrix.map_zero _ (_root_.map_zero _),dot D d hd,r D d hd]
    lin_transfer [h,unit]
    rintro ⟨rfl,rfl⟩ ⟨a,rfl⟩
    rw [lieAction_plus,pulse_unitsExpr]
    rfl
  have s : covK R D (Sum.elim t x ∘ m.eqv) = 0 := (rp r D z).symm.trans zero
  rw [covK,eq,cov_through,cov_sum,cov_apply D 0,zero_mulVec,add_zero] at s
  have r0 (j) : Sum.elim (covK A D t) (D ∘ x) j = 0 := by
    obtain ⟨j,rfl⟩ := m.eqv.surjective j
    exact congrFun s j
  refine ⟨funext fun j => r0 (.inl j), ?_⟩
  intro c hc
  obtain ⟨j,rfl⟩ := xall hc
  exact r0 (.inr j)

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
