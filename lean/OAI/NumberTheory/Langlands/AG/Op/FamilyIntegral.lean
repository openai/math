module

public import OAI.NumberTheory.Langlands.AG.BivTuple
public import OAI.NumberTheory.Langlands.AG.Integrate

/-! # Fubini for tuples -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)]
  {X Y Z T : Space k} {f : Y ⟶ X} {g : T ⟶ Z}

lemma integral_outer (α : Op f) (β : Op g) (hf : BProper f) (hg : BProper g) (x y) :
    (α.outer β).integral (A.pull prod.fst x * A.pull prod.snd y) =
      A.pull prod.fst (α.integral x) * A.pull prod.snd (β.integral y) := by
  change (α.outer β).integral (A.pull (prod.map (𝟙 Y) g ≫ prod.fst) x * A.pull prod.snd y) = _
  erw [A.pull_comp, outer,integral_thenAs _ _ (hf.base (prod.map_fst_pb _ _)) (hg.base (prod.map_snd_pb _ _)),
    integral_pull_mul _ (hg.base (prod.map_snd_pb _ _)), ← pull_integral β hg]
  change integral _ (_ * A.pull (prod.map f (𝟙 Z) ≫ prod.snd) _) = _
  rw [A.pull_comp,mul_comm,integral_pull_mul _ (hf.base (prod.map_fst_pb _ _)),
    mul_comm, ← pull_integral α hf]

variable {ι : Type} [fi : Fintype ι] {P Q : ι → Space k}

lemma integral_family {g : ∀ i, P i ⟶ Q i} (a : ∀ i, Op (g i))
    (h : ∀ i, BProper (g i)) (u : ∀ i, A (P i)) :
    (family a).integral (∏ i, A.pull (pi.π P i) (u i)) =
      ∏ i, A.pull (pi.π Q i) ((a i).integral (u i)) := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    have := pi.map_iso g isEmptyElim
    rw [family_empty, Fintype.prod_empty, Fintype.prod_empty]
    exact BEquiv.integral_one _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    let a' (j : {j // j ≠ i}) := a j
    let x := ∏ j : {j // j ≠ i}, A.pull (pi.π _ j) (u j)
    have b := BProper.pi_map (fun j : {j // j ≠ i} => h j)
    have e := pull_integral ((a i).outer (family a')) ((h i).prod_map b)
      (pi.separate_pb i g) (A.pull prod.fst (u i) * A.pull prod.snd x)
    rw [integral_outer _ _ (h i) b,ih i a' (fun j => h j)] at e
    simp only [x,map_mul,map_prod,← A.pull_comp] at e
    rw [family_step a i rfl,Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.prod_eq_mul_prod_subtype_ne _ i]
    exact e.symm

lemma integral_tuple (a : ∀ i, Op (P i).toPt)
    (h : ∀ i, BProper (P i).toPt) (u : ∀ i, A (P i)) :
    (tuple a).integral (∏ i, A.pull (pi.π P i) (u i)) =
      ∏ i, (a i).integral (u i) := by
  have e := pull_integral (family a) (BProper.pi_map h) (center_pb _)
    (∏ i, A.pull (pi.π P i) (u i))
  rw [A.pull_id,integral_family _ h,map_prod] at e
  refine e.symm.trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [← A.pull_comp]
  exact A.pull_id _

end OAI.NumberTheory.Langlands.AG.Op
