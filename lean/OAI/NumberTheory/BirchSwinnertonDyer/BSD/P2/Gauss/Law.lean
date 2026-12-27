module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Rank criterion, specification and necessity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

variable {d : Type} {p : SVal d}

/-- The binary sum constant allowed for scalar arrays. -/
def Allows (p : SVal d) (s : Finset (Point d)) (k : ℝ) : Prop :=
  ∀ {I} (F : Format (Point d) I), F.On s → ∀ u v,
    p F (u + v) ≤ k * max (p F u) (p F v)

structure Regular (p : SVal d) : Prop extends Scalar p where
  bound (s : Finset (Point d)) : ∃ k : ℝ, 1 ≤ k ∧ Allows p s k

theorem Geometric.regular [Fintype d] (hp : Geometric p) : Regular p where
  toScalar := hp.toScalar
  bound s := ⟨tagCost s, Real.one_le_rpow (by norm_num) (le_max_of_le_left zero_le_one), hp.add s⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]

/-- Laws to require in rank criterion, which does not need geometric
assumptions (nor even finiteness of d). -/
structure Extension (p : SVal d) (val : AVal d C) : Prop where
  scalar {I} (F : Format (Point d) I) {Y Z : C} (g : Y ⟶ Z) (a : I → ℚ) :
    val F (fun i => a i • g) = p F a * rk g
  restrict {I J} [Fintype I] {F : Format (Point d) I} {G : Format (Point d) J}
      {Y Z Y' Z' : C} {A : I → (Y ⟶ Z)} {B : J → (Y' ⟶ Z')} :
    Gets F A G B → val G B ≤ val F A
  add (s : Finset (Point d)) : ∃ k : ℝ, 1 ≤ k ∧
    ∀ {I} (F : Format (Point d) I), F.On s →
    ∀ {Y Z : C} (A B : I → (Y ⟶ Z)),
      val F (A + B) ≤ k * max (val F A) (val F B)
  mul {I J} (F : Format (Point d) I) (G : Format (Point d) J)
      {Y Z Y' Z' : C} (A : I → (Y ⟶ Z)) (B : J → (Y' ⟶ Z')) :
    val (F.prod G) (fun ij => A ij.1 ⊗ₘ B ij.2) = val F A * val G B

theorem Extension.safe {w : AVal d C} (h : Extension p w) (X : C) : Safe p X := by
  rintro T Y Z g ⟨a,b,f⟩
  rw [Test.price, Test.budget, ← rk_id, ← h.scalar, ← h.scalar]
  refine h.restrict ⟨fun z => if z.1 = z.2.1 then 1 else 0,
    fun z => a z.2.2.1, fun z => b z.2.2.2,
    Sep.eq_test (G:=T.F) _ _ (fun e => e.1) (fun e => e.2.1),
    fun e => congrArg a (e.2.2.1 rfl), fun e => congrArg b (e.2.2.2 rfl), ?_⟩
  intro
  simp [f,Fintype.sum_prod_type]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
