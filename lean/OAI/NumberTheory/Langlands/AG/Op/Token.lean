module

public import OAI.NumberTheory.Langlands.AG.BivTuple
public import OAI.NumberTheory.Langlands.AG.Integrate

/-! # Mass-one tokens multiply -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)]
    {X Y Z T : Space k} {f : Y ⟶ X}

structure Token (α : Op f) (x : A Y) : Prop where
  proper : BProper f
  integral : α.integral x = 1

namespace Token

variable {α : Op f} {x : A Y}

lemma base (m : α.Token x) {p : T ⟶ Y} {g : T ⟶ Z} {q : Z ⟶ X}
    (s : IsPullback p g f q) : (α.base s).Token (A.pull p x) := by
  refine ⟨m.proper.base s, ?_⟩
  rw [← pull_integral α m.proper s, m.integral,map_one]

lemma equiv (e : BEquiv f) : e.op.Token 1 := ⟨e.proper,e.integral_one⟩

lemma thenAs {g : Z ⟶ Y} {h : Z ⟶ X} {β : Op g} {y : A Z}
    (m : α.Token x) (n : β.Token y) (e : g ≫ f = h) :
    (α.thenAs β e).Token (A.pull g x * y) := by
  subst h
  refine ⟨n.proper.comp m.proper, ?_⟩
  rw [integral_thenAs _ _ m.proper n.proper,
      integral_pull_mul _ n.proper,n.integral,mul_one,m.integral]

lemma outer {g : T ⟶ Z} {β : Op g} {y : A T}
    (m : α.Token x) (n : β.Token y) :
    (α.outer β).Token (A.pull prod.fst x * A.pull prod.snd y) := by
  change (α.outer β).Token (A.pull (prod.map (𝟙 Y) g ≫ prod.fst) x * A.pull prod.snd y)
  rw [A.pull_comp, Op.outer]
  exact (m.base _).thenAs (n.base _) _

variable {ι : Type} [fi : Fintype ι] {P Q : ι → Space k}

lemma family {g : ∀ i, P i ⟶ Q i} {a : ∀ i, Op (g i)} {u : ∀ i, A (P i)}
    (m : ∀ i, (a i).Token (u i)) :
    (Op.family a).Token (∏ i, A.pull (pi.π P i) (u i)) := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    have := pi.map_iso g isEmptyElim
    rw [Op.family_empty, Finset.univ_eq_empty, Finset.prod_empty]
    exact equiv _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [Op.family_step a i rfl,Fintype.prod_eq_mul_prod_subtype_ne _ i]
    have n := ((m i).outer (ih i fun j => m j)).base (pi.separate_pb i g)
    simp only [map_mul,map_prod,← A.pull_comp] at n
    exact n

lemma tuple {a : ∀ i, Op (P i).toPt} {u : ∀ i, A (P i)}
    (m : ∀ i, (a i).Token (u i)) :
    (Op.tuple a).Token (∏ i, A.pull (pi.π P i) (u i)) := by
  have n := (family m).base (center_pb _)
  rwa [A.pull_id] at n

end Token
end OAI.NumberTheory.Langlands.AG.Op
