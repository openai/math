module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TangentData

/-!
# Tensor operations on graded connection data
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

lemma compatible_sum : ∀ᵂ M, ∀ {S : Scale} [IndexWorld M]
    (I J : Type) [FrameIx I] [FrameIx J]
    {X : TangentFamily S (ixOf I)} {Y : TangentFamily S (ixOf J)}
    {g w A h t B}, CompatibleData I X g w A → CompatibleData J Y h t B →
    CompatibleData (I ⊕ J) (X.sum Y) (Sum.elim g h) (Sum.elim w t) (cPlus A B) := by
  eventually M =>
  rintro _ _ I J _ _ _ _ _ _ _ _ _ _ x y
  constructor
  · rintro p (r|r) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · rw [(x.label p r).1, (x.label p r).2]
      have e := toIx_inl I J r
      transfer +merge [e]
      rw [e]; exact ⟨rfl,rfl⟩
    · rw [(y.label p r).1, (y.label p r).2]
      have e := toIx_inr I J r
      transfer +merge [e]
      rw [e]; exact ⟨rfl,rfl⟩
  · rintro p D (r|r) (s|s) <;> simp [cPlus]
    · rw [x.conn p D r s]
      have a := toIx_inl I J r
      have b := toIx_inl I J s
      transfer +merge [a,b]; rw [a,b]; rfl
    · have a := toIx_inl I J r
      have b := toIx_inr I J s
      transfer +merge [a,b]; rw [a,b]; rfl
    · have a := toIx_inr I J r
      have b := toIx_inl I J s
      transfer +merge [a,b]; rw [a,b]; rfl
    · rw [y.conn p D r s]
      have a := toIx_inr I J r
      have b := toIx_inr I J s
      transfer +merge [a,b]; rw [a,b]; rfl

/-- Internal Kronecker selector. -/
private abbrev select [M : World] {i : Ix} (r s : i.E) (z : ★ℂ) : ★ℂ :=
  ☆(if r = s then z else 0)

private lemma select_ok : ∀ᵂ M, ∀ {S : Scale} (I : Type) [DecidableEq I] [FrameIx I]
    (r s : I) (z : S.K),
    ((if r = s then z else 0 : S.K) : ★ℂ) = select (toIx I r) (toIx I s) z := by
  eventually M =>
  intro _ I _ _ r s z
  by_cases e : r = s
  · rw [ite_eq_left e,e]
    transfer
    rw [ite_eq_left rfl]
  · rw [ite_eq_right e,ZeroMemClass.coe_zero]
    have n : ¬ toIx I r = toIx I s := (toIx I).injective.ne e
    transfer [n]
    rw [ite_eq_right n]

lemma compatible_tensor : ∀ᵂ M, ∀ {S : Scale} [IndexWorld M]
    (I J : Type) [DecidableEq I] [DecidableEq J] [FrameIx I] [FrameIx J]
    {X : TangentFamily S (ixOf I)} {Y : TangentFamily S (ixOf J)}
    {g w A h t B}, CompatibleData I X g w A → CompatibleData J Y h t B →
    CompatibleData (I × J) (X.tensor Y) (fun r => g r.1 + h r.2) (fun r => w r.1 + t r.2)
      (cTensor A B) := by
  eventually M =>
  rintro S _ I J _ _ _ _ _ _ _ _ _ _ _ _ x y
  constructor
  · rintro p ⟨r,s⟩
    have e := toIx_prod I J r s
    simp only [Int.cast_add]
    rw [(x.label p r).1,(y.label p s).1,(x.label p r).2,(y.label p s).2]
    transfer +merge [e]; rw [e]; exact ⟨rfl,rfl⟩
  · rintro p D ⟨r,s⟩ ⟨t,u⟩
    have a := toIx_prod I J r s
    have b := toIx_prod I J t u
    have q := ‡select_ok (S := S)
    simp only [cTensor,cross,of_apply,AddMemClass.coe_add]
    rw [q,q,x.conn p D r t,y.conn p D s u]
    transfer +merge [a,b]; rw [a,b]; rfl

lemma compatible_unit : ∀ᵂ M, ∀ [IndexWorld M] (S : Scale), CompatibleData Unit (TangentFamily.unit S) 0 0 0 := by
  eventually M =>
  intros
  constructor
  · intros; simp only [Pi.zero_apply,Int.cast_zero]
    transfer; exact ⟨rfl,rfl⟩
  · intros; simp; transfer; rfl

lemma compatible_dual : ∀ᵂ M, ∀ {S : Scale} (I : Type) [FrameIx I]
    {X : TangentFamily S (ixOf I)} {g w A}, CompatibleData I X g w A →
    CompatibleData I X.dual (-g) (-w) (cDual A) := by
  eventually M =>
  intro _ _ _ _ _ _ _ x
  constructor
  · intro p r
    simp only [Pi.neg_apply,Int.cast_neg]
    rw [(x.label p r).1,(x.label p r).2]
    transfer; exact ⟨rfl,rfl⟩
  · intro p D r s
    simp [cDual]
    rw [x.conn p D s r]
    transfer; rfl

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
