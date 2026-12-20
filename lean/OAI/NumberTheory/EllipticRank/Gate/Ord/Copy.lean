module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Lift
public import OAI.NumberTheory.RankCircuits.Flow.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow
open scoped Classical

abbrev along {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {I : Type} : (I → A) →+ (I → B) := Deck.rows f I

namespace Shard.Lift
variable {t : Stage} {r s : Shard} (u : Lift r s)
variable (a b : Shape (t.g r)) {F : Flow}

/-- Repeat deck and glue. -/
def copy (x : Deck F a.Label) : Deck F (t.adjust s a).Label :=
  (x.block u.I).map (u.glue a).toAddMonoidHom

abbrev scatter (i : u.I) : a.Label →+ (t.adjust s a).Label :=
  (u.glue a).toAddMonoidHom.comp (.single (fun _ => a.Label) i)

lemma scatter_at (i : u.I) (x : a.Label) (j) :
    u.scatter a i x j = if (u.rep t j).1 = i then x (u.rep t j).2 else 0 := by
  change (Pi.single i x : u.I → a.Label) (u.rep t j).1 (u.rep t j).2 = _
  rw [Pi.single_apply]
  split <;> rfl

lemma copy_sum (x : Deck F a.Label) :
    u.copy a x = ∑ i, x.map (u.scatter a i) := by
  simp only [copy, Deck.block, Deck.pi_eq, Deck.sum_map, Deck.map_map]

lemma copy_one (x : Deck F a.Label) : (one r).copy a x = x := by
  rw [copy_sum,Fintype.sum_unique]
  apply Eq.trans _ (Deck.map_id x)
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext j
  rw [scatter_at,ite_eq_left (Subsingleton.elim ..)]
  rfl

lemma copy_same (v : Lift r s) (h : u.Same v) (x : Deck F a.Label) :
    u.copy a x = v.copy a x := by
  obtain ⟨e,h⟩ := h
  rw [copy_sum,copy_sum, ← Equiv.sum_comp e (fun i => x.map (v.scatter a i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext j
  have eq : v.rep t j = (e (u.rep t j).1,(u.rep t j).2) := by simp [rep,h]
  rw [scatter_at,scatter_at,eq]
  simp

lemma copy_trans {p : Shard} (v : Lift s p) (x : Deck F a.Label) :
    v.copy (t.adjust s a) (u.copy a x) = (u.trans v).copy a x := by
  rw [copy_sum,copy_sum,copy_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Deck.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Deck.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext k
  rw [AddMonoidHom.comp_apply,scatter_at,scatter_at,scatter_at]
  change _ = (@ite _ (((v.rep t k).1,(u.rep t (v.rep t k).2).1) = (i,j)) (Classical.propDecidable _)
    (z (u.rep t (v.rep t k).2).2) 0)
  simp [ite_and]

lemma copy_along (f : a.Sig →+ b.Sig) (x : Deck F a.Label) :
    u.copy b (x.map (along f)) = (u.copy a x).map (along f) := by
  rw [copy_sum,copy_sum,Deck.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Deck.map_map,Deck.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext j
  change u.scatter b i _ j = f (u.scatter a i z j)
  rw [scatter_at,scatter_at]
  split
  · rfl
  · rw [map_zero]

abbrev copier : Deck F a.Label →+ Deck F (t.adjust s a).Label where
  toFun := u.copy a
  map_zero' := by simp [copy_sum]
  map_add' x y := by simp [copy_sum,Finset.sum_add_distrib]

lemma copy_add (x y : Deck F a.Label) :
    u.copy a (x+y) = u.copy a x + u.copy a y :=
  map_add (u.copier a) x y

lemma copy_fsum {J : Type} (D : Finset J) (x : J → Deck F a.Label) :
    u.copy a (∑ j ∈ D, x j) = ∑ j ∈ D, u.copy a (x j) :=
  map_sum (u.copier a) x D

lemma copy_ent [Laws F] (x : Deck F a.Label) :
    (u.copy a x).ent = u.size * x.ent := by
  rw [copy,Deck.ent_map_eq _ ((u.glue a).injective),Deck.ent_block]

lemma copy_mono {x y : Deck F a.Label} (h : x ≤ y) :
    u.copy a x ≤ u.copy a y :=
  Deck.map_mono _ (Deck.block_mono _ h)
