module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Criterion


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped NNReal

/-- Permanence of safety under evaluating grades.
We check the two-sum rank criterion, adding up across grades with their weights.
Formulated for a family of exact functors. -/
theorem Safe.of_grades
    {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
    {I : Type*} {D : I → Type*}
    [∀ i, Category* (D i)] [∀ i, Abelian (D i)] [∀ i, Linear ℚ (D i)] [∀ i, Length (D i)]
    {d : Type} {p : SVal d} (hp : Scalar p)
    (F : ∀ i, C ⥤ D i) [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (len_eq : ∀ Y, HasSum (fun i => w i * len ((F i).obj Y)) (len Y))
    {X} (h : ∀ i, Safe p ((F i).obj X)) : Safe p X := by
  apply Safe.of_criterion hp
  intro T j _ _
  let P := T.standard X
  refine ⟨P, fun U => ?_⟩
  rw [Test.Ports.gap, dirDist]
  change _ * (len _ - len _) ≤ _
  refine hasSum_le (fun i => ?_)
    (((len_eq _).sub (len_eq _)).mul_left _) ((len_eq _).mul_left _)
  have b := (h i).criterion (P.map (F i)) j (U.fmap (F i))
  rw [P.map_gap] at b
  rw [← mul_sub, mul_left_comm _ (w i), mul_left_comm _ (w i)]
  exact mul_le_mul_of_nonneg_left b (hw i)

/-- Permanence for positively weighted Pieces. -/
theorem Gaussian.pieces
    {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
    (g : Gaussian C)
    {I : Type*} [AddCommMonoid I] (d : Multiplicative I →* ℝ≥0ˣ) :
    Gaussian (Pieces d C) := by
  intro points _ _
  obtain ⟨p,hp,hr,h⟩ := g points
  exact ⟨p,hp,hr,fun X => Safe.of_grades hp.toScalar (Pieces.eval d C)
    (Pieces.weight d) (fun i => (Pieces.weight_pos d i).le)
    (fun Y => by
      unfold HasSum
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.eventually_ge_atTop Y.support] with s hs
      exact (Pieces.len_sum Y hs).symm)
    (fun _ => h _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
