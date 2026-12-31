module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.Integrate

/-!
# Finite pointwise expansion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag

open CategoryTheory AG Space

variable {k : Type} [Field k] {T X : Space k}

variable [IsAlgClosed k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] [OpDetectAPI k]

lemma pinpoint_test (x : pt k ⟶ X) (p : BProper x) (f : BFlat x 0)
    (y : pt k ⟶ X) [Decidable (x = y)] :
    A.pull y ((flatOp x).integral 1) = if x = y then 1 else 0 := by
  split
  · subst y
    have S : IsPullback (𝟙 _) (𝟙 _) x x := by
      have : Mono x := ⟨fun _ _ _ => Subsingleton.elim ..⟩
      exact .of_horiz_isIso_mono ⟨rfl⟩
    rw [Op.pull_integral _ p S, FlatBasic.flatOp_base f, FlatBasic.flatOp_id,
      map_one, Op.integral_def, A.one_def, Op.thenAs_unit _ (.id _), Op.post_id _ (.id _)]
  next h =>
    have zero : (1 : A (pb x y)) = 0 := by
      refine OpDetectAPI.zero (Op.HasDegree.one _) fun v => (h ?_).elim
      exact congrArg (v ≫ ·) (pb.condition x y)
    rw [Op.pull_integral _ p (pb.isPullback ..), map_one, zero, map_zero]

variable {ι : Type*} [Fintype ι] (x : ι → (pt k ⟶ X))
  (h : Function.Bijective x) (p : ∀ i, BProper (x i)) (f : ∀ i, BFlat (x i) 0)
include h p f

lemma pinpoints : ∑ i, (flatOp (x i)).integral 1 = 1 := by
  classical
  rw [← sub_eq_zero]
  apply OpDetectAPI.zero
  · refine (Op.graded _ 0).sub_mem (Submodule.sum_mem _ ?_) (Op.HasDegree.one _)
    intro i _
    exact (f i).degree.integral (Op.HasDegree.one _)
  · intro y
    obtain ⟨i,rfl⟩ := h.surjective y
    rw [map_sub, map_one, map_sum]
    simp_rw [pinpoint_test _ (p _) (f _)]
    simp [h.injective.eq_iff]

lemma pinpoint_op (α : Op (toPt X)) (r : BRep (toPt X))
    (e : ∀ i, α.thenAs (flatOp (x i)) (show x i ≫ toPt _ = 𝟙 _ from rfl) = Op.unit _) :
    α = ∑ i, (Op.unit _).post (x i) rfl := by
  let u := Op.thenAsₗ (Category.id_comp _) α
  have g : u 1 = α := Op.thenAs_unit _ r
  rw [← g, ← pinpoints x h p f, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold u
  rw [Op.integral_def, A.one_def, Op.thenAs_unit _ (p i).rep]
  change α.thenAs _ _ = _
  rw [Op.thenAs_post _ _ r (p i) (.id _) _ _
    (show x i ≫ toPt _ = 𝟙 _ from rfl) rfl, e]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag
