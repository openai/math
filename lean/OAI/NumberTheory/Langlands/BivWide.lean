module

public import OAI.NumberTheory.Langlands.AG.Space.Wide
public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Integrate
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Fiber product operations in arbitrary finite arity

We use a fixed recursion order; only state the recursion for removing the
distinguished first index (avoids needing here a coherence proof using
interchange). For projective bundle products this suffices: integration of
products determines the operation uniquely there.
-/

public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {X : Space k} {ι : Type} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}

open Space.wide

section
variable [Finite ι]

lemma BProper.wide (h : ∀ i, BProper (f i)) : BProper (π f) :=
  stable BProper (fun f _ => BProper.iso f) BProper.comp BProper.base f h

lemma BRep.wide (h : ∀ i, BRep (f i)) : BRep (π f) :=
  stable BRep (fun f _ => BRep.iso f) BRep.comp BRep.base f h

namespace Op

open Classical in
def wide {ι : Type} [Finite ι] {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}
    (α : ∀ i, Op (f i)) : Op (π f) :=
  if h : Nonempty ι then
    let i := Classical.choice h
    (wide (f := fun j : Tail i => f j) (fun j => α j)).thenAs
      ((α i).base (isPullback f i)) (rest_π f _)
  else
    have := not_nonempty_iff.mp h
    (BEquiv.iso (π f)).op
termination_by Nat.card ι
decreasing_by exact tail_lt i

variable (α : ∀ i, Op (f i))

lemma wide_empty [IsEmpty ι] : wide α = (BEquiv.iso _).op := by
  rw [wide, dite_eq_right (not_nonempty_iff.mpr inferInstance)]

lemma wide_step [h : Nonempty ι] (i : ι) (e : i = Classical.choice h) :
    wide α = (wide (fun j : Tail i => α j)).thenAs
      ((α i).base (isPullback f i)) (rest_π f _) := by
  subst i
  rw [wide, dite_eq_left h]

end Op
end

namespace Op
variable [ft : Fintype ι]

lemma wide_degree (α : ∀ i, Op (f i)) {d : ι → ℤ}
    (h : ∀ i, (α i).HasDegree (d i)) :
    (wide α).HasDegree (∑ i, d i) := by
  classical
  induction ι, ft using Space.wide.inductionF with
  | empty => rw [wide_empty, Finset.univ_eq_empty, Finset.sum_empty]; exact BEquiv.op_degree _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [wide_step α i rfl, Fintype.sum_eq_add_sum_subtype_ne d i, add_comm]
    exact (ih i _ (fun j => h j)).thenAs ((h i).base _) _

lemma integral_wide (α : ∀ i, Op (f i)) (hf : ∀ i, BProper (f i)) (a : ∀ i, A (Y i)) :
    (wide α).integral (∏ i, A.pull (proj f i) (a i)) = ∏ i, (α i).integral (a i) := by
  classical
  induction ι, ft using Space.wide.inductionF with
  | empty => rw [wide_empty, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty,
      BEquiv.integral_one]
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    let g (j : Tail i) := f j
    have hg : ∀ j, BProper (g j) := fun j => hf j
    have hw := BProper.wide hg
    have ht := (hf i).base (isPullback f i)
    let b : A (Space.wide g) := ∏ j, A.pull (proj g j) (a j)
    have hb : ∏ j, A.pull (proj f j) (a j) =
        A.pull (tail f i) b * A.pull (proj f i) (a i) := by
      unfold b
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm, map_prod]
      simp only [← A.pull_comp]
      rfl
    have hind : (wide (f := g) (fun j => α j)).integral b =
        ∏ j : Tail i, (α j).integral (a j) := ih i _ hg _
    rw [wide_step α i rfl, hb, integral_thenAs _ _ hw ht,
      integral_pull_mul _ ht, ← pull_integral _ (hf i), mul_comm b,
      integral_pull_mul _ hw, hind]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun j => (α j).integral (a j)) i).symm

end Op

lemma Op.wide_base [fi : Finite ι] (α : ∀ i, Op (f i)) (hf : ∀ i, BRep (f i))
    {T : Space k} {a : T ⟶ X} {U : ι → Space k}
    {g : ∀ i, U i ⟶ T} {b : ∀ i, U i ⟶ Y i}
    (sq : ∀ i, IsPullback (b i) (g i) (f i) a) :
    (wide α).base (map_isPullback sq) =
      wide (fun i => (α i).base (sq i)) := by
  induction ι, fi using Space.wide.induction with
  | empty => rw [wide_empty, wide_empty, BEquiv.op_base]
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    let f' (j : Tail i) := f j
    let g' (j : Tail i) := g j
    have hw : BRep (π f') := BRep.wide (fun j => hf j)
    have s := map_isPullback (fun j : Tail i => sq j)
    let c := Space.wide.map g f a b (fun j => (sq j).w)
    let d := Space.wide.map g' f' a (fun j => b j) (fun j => (sq j).w)
    have t : IsPullback c (tail g i) (tail f i) d :=
      .of_bot (map_isPullback sq) rfl s
    rw [wide_step α i rfl, Op.thenAs_base _ _ hw ((hf i).base (isPullback f i)) s t (rest_π g _),
      ih i _ (fun j => hf j) (fun j => sq j),
      wide_step (fun j => (α j).base (sq j)) i rfl,
      Op.base_base, Op.base_base]
    rfl

end OAI.NumberTheory.Langlands.AG
