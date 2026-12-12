module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.JumpData

/-!
# Tangent data for tensor expressions
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

def tensorData (X : SystemData) (e : TensorExpr)
    (x : X.X.H.Mark) (j : EmbeddingReturn X.X.H) (v : X.i → ℂ) : TangentData (e.idx X.X.n) :=
  ⟨j.shot (pan X.X.V e), wt e X.X.grade, wt e X.X.weight,
    lieAction e (X.X.ω.atVec (X.X.place x) v)⟩

section
variable (X : SystemData) (e f : TensorExpr) (x : X.X.H.Mark) (j : EmbeddingReturn X.X.H) (v : X.i → ℂ)

lemma tensorData_one : tensorData X .one x j v = TangentData.unit := by
  have h : j.shot (pan X.X.V .one) = PointComparison.unit := j.shot_unit
  rw [tensorData,h]; rfl

lemma tensorData_plus :
    tensorData X (e.plus f) x j v = (tensorData X e x j v).sum (tensorData X f x j v) := by
  have h : j.shot (pan X.X.V (e.plus f)) = _ :=
    j.shot_sum (pan X.X.V e) (pan X.X.V f)
  rw [tensorData,h]; rfl

lemma tensorData_tens :
    tensorData X (e.tens f) x j v = (tensorData X e x j v).tensor (tensorData X f x j v) := by
  have h : j.shot (pan X.X.V (e.tens f)) = _ :=
    j.shot_tensor (pan X.X.V e) (pan X.X.V f)
  rw [tensorData,h]; rfl
end

abbrev JumpContext.tensorFamily [M : World] [Arith M] {S : Scale} {X : InternalSystem}
    (g : JumpContext S X) (e : ★TensorExpr) : TangentFamily S (X.track e) :=
  fun p D => ✧(tensorData X e ⬡(g.x) ⬡(g.j p) ⬡(g.v D))

lemma realizable_tensorFamily : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ} [IndexWorld M] [LocalComparison S.twist]
    {X : InternalSystem} (g : JumpContext S X), RealizableFamily Ω l d g.root →
    ∀ (e : ★TensorExpr) (n : ℕ),
      Standard ☆(stock e) → (n : ★ℕ) = ☆(cost e) → RealizableFamily Ω l (d*n) (g.tensorFamily e) := by
  eventually M =>
  intro _ _ S Ω l d _ _ X g root
  suffices main : ∀ s, Standard s → ∀ (e : ★TensorExpr), ☆(stock e) = s →
      ∃ n : ℕ, (n : ★ℕ) = ☆(cost e) ∧ RealizableFamily Ω l (d*n) (g.tensorFamily e) by
    intro e n es en
    obtain ⟨m,em,h⟩ := main _ es e rfl
    rwa [Nat.cast_injective (en.trans em.symm)]
  intro s hs
  refine Standard.strong_induction ?_ hs
  · intro s _ ih
    rintro e rfl
    have cases : e = ☆TensorExpr.x ∨ e = ☆TensorExpr.one ∨
        (∃ a b : ★TensorExpr, e = ☆(a.plus b)) ∨
        (∃ a b : ★TensorExpr, e = ☆(a.tens b)) ∨
        (∃ a : ★TensorExpr, e = ☆a.dual) := by
      transfer
      cases e <;> simp
    rcases cases with rfl|rfl|⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,rfl⟩
    · refine ⟨1,by transfer; rfl,?_⟩
      rw [mul_one]
      exact ‡pass root ⟨by transfer; rfl, by intros; transfer; rfl⟩
    · refine ⟨1,by transfer; rfl,?_⟩
      refine ‡pass (‡realizable_unit root.rich) ⟨by transfer; rfl,?_⟩
      intros; transfer; exact heq_of_eq (tensorData_one ..).symm
    · obtain ⟨n,en,h⟩ := ih _ (by transfer; rw [stock]; omega) a rfl
      obtain ⟨m,em,k⟩ := ih _ (by transfer; rw [stock]; omega) b rfl
      refine ⟨max n m,?_,?_⟩
      · rw [Nat.cast_max,en,em]; transfer; rfl
      refine ‡pass (‡realizable_sum
        (h.weaken le_rfl (Nat.mul_le_mul_left d (le_max_left ..)))
        (k.weaken le_rfl (Nat.mul_le_mul_left d (le_max_right ..)))) ⟨by transfer; rfl,?_⟩
      intros; transfer; exact heq_of_eq (tensorData_plus ..).symm
    · obtain ⟨n,en,h⟩ := ih _ (by transfer; rw [stock]; omega) a rfl
      obtain ⟨m,em,k⟩ := ih _ (by transfer; rw [stock]; omega) b rfl
      refine ⟨n+m,?_,?_⟩
      · rw [Nat.cast_add,en,em]; transfer; rfl
      rw [mul_add]
      refine ‡pass (‡realizable_tensor h k) ⟨by transfer; rfl,?_⟩
      intros; transfer; exact heq_of_eq (tensorData_tens ..).symm
    · obtain ⟨n,en,h⟩ := ih _ (by transfer; rw [stock]; omega) a rfl
      refine ⟨n, en.trans (by transfer; rfl), ?_⟩
      exact ‡pass (‡realizable_dual h) ⟨by transfer; rfl,by intros; transfer; rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
