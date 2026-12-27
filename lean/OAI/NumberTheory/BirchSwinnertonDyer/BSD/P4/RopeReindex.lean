module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Itinerary

/-!
# Reindexing words and expressions

Along a quiver map. Evaluation matches evaluation in the
pulled-back representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory

variable {α β : Type*} {E : α → α → Type*} {F : β → β → Type*}
variable (f : α → β) (g : ∀ {i j}, E i j → F (f i) (f j))
variable {a b c : α}

namespace Word

@[simp] def reindex : {b : α} → Word E a b → Word F (f a) (f b)
  | _, nil => nil
  | _, snoc w e => (w.reindex).snoc (g e)

@[simp] lemma reindex_single (e : E a b) :
    (single e).reindex f g = single (g e) := rfl

@[simp] lemma reindex_comp (w : Word E a b) (x : Word E b c) :
    (w.comp x).reindex f g = (w.reindex f g).comp (x.reindex f g) := by
  induction x <;> simp [*]

variable (w : Word E a b)

@[simp] lemma length_reindex : (w.reindex f g).length = w.length := by
  induction w <;> simp [*]

lemma all_reindex (p : ∀ {i j}, F i j → Prop) :
    (w.reindex f g).All p ↔ w.All fun e => p (g e) := by
  induction w <;> simp [*]


lemma on_reindex (p : β → Prop) :
    (w.reindex f g).On p ↔ w.On (p ∘ f) := by
  rw [on_iff,on_iff,all_reindex]
  rfl

lemma weight_reindex {M : Type*} [AddMonoid M] (p : ∀ {i j}, F i j → M) :
    (w.reindex f g).weight p = w.weight (fun e => p (g e)) := by
  induction w <;> simp [*]

lemma bounds_reindex (lo hi : ∀ {i j}, F i j → ℝ) (l k d D) :
    (w.reindex f g).Bounds lo hi l k d D ↔
      w.Bounds (fun e => lo (g e)) (fun e => hi (g e)) l k d D := by
  constructor
  · rintro ⟨a,b,c,d⟩
    rw [length_reindex] at a; rw [weight_reindex] at b c d
    exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩
    constructor
    · simpa
    · rwa [weight_reindex]
    · rwa [weight_reindex]
    · rwa [weight_reindex]

variable {C : Type*} [Category* C]

@[instance_reducible]
def Val.pre (V : Val F C) : Val E C where
  X i := V.X (f i)
  unit i := V.unit (f i)
  step e := V.step (g e)
  idem _ := V.idem _
  unit_step e := V.unit_step (g e)
  step_unit e := V.step_unit (g e)

lemma eval_reindex (V : Val F C) :
    (w.reindex f g).eval V = w.eval (V.pre f g) := by
  induction w with
  | nil => rfl
  | snoc w e ih => rw [reindex,eval,ih]; rfl

end Word


namespace Expr
variable (p : Expr E a b)

/-- Map along a quiver homomorphism. -/
def reindex : Expr F (f a) (f b) :=
  p.map fun s => (s.1,s.2.reindex f g)

@[simp] lemma card_reindex : (p.reindex f g).card = p.card :=
  Multiset.card_map ..

@[simp] lemma reindex_zero : reindex f g (0 : Expr E a b) = 0 := by simp [reindex]

@[simp] lemma reindex_add (q : Expr E a b) :
    reindex f g (p+q) = p.reindex f g + q.reindex f g := Multiset.map_add ..

@[simp] lemma reindex_sum {ι : Type*} (s : Finset ι) (q : ι → Expr E a b) :
    reindex f g (∑ i ∈ s, q i) = ∑ i ∈ s, (q i).reindex f g := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] lemma reindex_neg : p.neg.reindex f g = (p.reindex f g).neg := by
  simp only [reindex,neg,Multiset.map_map]
  rfl

@[simp] lemma reindex_one (w : Word E a b) : (one w).reindex f g = one (w.reindex f g) := by
  simp [reindex,one]

@[simp] lemma reindex_single (e : E a b) : (single e).reindex f g = single (g e) :=
  reindex_one ..

@[simp] lemma reindex_comp (q : Expr E b c) :
    (p.comp q).reindex f g = (p.reindex f g).comp (q.reindex f g) := by
  simp [comp,reindex,Multiset.map_bind,Multiset.bind_map]


lemma all_reindex (Q : Word F (f a) (f b) → Prop) :
    (p.reindex f g).All Q ↔ p.All fun w => Q (w.reindex f g) := by
  simp [reindex, All]

lemma edges_reindex (Q : ∀ {i j}, F i j → Prop) :
    (∀ {i j} (e : F i j), (p.reindex f g).Uses e → Q e) ↔
      (∀ {i j} (e : E i j), p.Uses e → Q (g e)) := by
  simp [← all_edges, all_reindex, Word.all_reindex]

lemma bounds_reindex (lo hi : ∀ {i j}, F i j → ℝ) (l k d D) :
    (p.reindex f g).Bounds lo hi l k d D ↔
      p.Bounds (fun e => lo (g e)) (fun e => hi (g e)) l k d D := by
  constructor
  · rintro ⟨a,b⟩
    rw [card_reindex] at a
    simp only [all_reindex,Word.bounds_reindex] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨by simpa,by simpa only [all_reindex,Word.bounds_reindex]⟩

variable {C : Type*} [Category* C] [Preadditive C]

lemma eval_reindex (V : Word.Val F C) :
    (p.reindex f g).eval V = p.eval (V.pre f g) := by
  induction p using Multiset.induction with
  | empty => simp
  | cons s p ih =>
    simp only [reindex,Multiset.map_cons,eval_cons,Word.eval_reindex] at ih ⊢
    rw [ih]

end Expr
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
