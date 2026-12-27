module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Axes

/-!
# Batches of disjoint blocks in the polar tree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace Series

open Polar
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree (Path root)

structure Profile where
  n : ℕ
  alt : ℤ

instance : Countable Profile :=
  Function.Injective.countable (f := fun a => (a.n,a.alt)) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)

def Profile.p (a : Profile) : ℝ := a.alt / (a.n : ℝ)

def profile (S : Series σ) (b : Block I) (j : ℤ) : Profile :=
  ⟨S.n b j, S.alt b j⟩

structure Batch (S : Series σ) (m : Mass C) (A : Act σ X) (d : ℕ) where
  ex : S.Exact m A
  pos : 0 < m X
  b : Path d → Block I
  valid : A.Valid (⋃ i, (b i).s)
  disjoint : Pairwise fun i k => Disjoint (b i).s (b k).s

variable {S : Series σ} {m : Mass C}

theorem Exact.sample (ex : S.Exact m A) (pos : 0 < m X)
    {P : Block I → Prop} (h : ∃ᶠ b in fresh I, P b) (d) :
    ∃ G : S.Batch m A d, ∀ i, P (G.b i) := by
  obtain ⟨c,hc,k⟩ := through_again ex.valid.law
  obtain ⟨b,g,t⟩ := fresh_family (h.and_eventually (fresh_avoid hc)) (Path d)
  refine ⟨⟨ex,pos,b, ⟨k _ ?_⟩, t⟩,fun _ => (g _).1⟩
  apply Set.iUnion_subset
  intro i x hx
  exact Or.inr (Set.disjoint_left.mp (g i).2.symm hx)

namespace Batch

variable {d : ℕ} (G : S.Batch m A d)

lemma atB (i) : A.Valid (G.b i).s := G.valid.mono (Set.subset_iUnion (fun i => (G.b i).s) i)

/-- Common term profile on the batch. -/
def Common (j) (a) := ∀ i, S.profile (G.b i) j = a

def order (d) : List (Path d) := Finset.univ.toList

lemma mem_order (i : Path d) : i ∈ order d := by simp [order]

def grid (j) := Tray.box (fun i => S.tray C (G.b i) j) (order d)

def axis (j : ℤ) (i : Path d) : (G.grid j).Repeat (S.tray C (G.b i) j) :=
  Tray.axis _ i (order d) (mem_order i)

def leaf (B : Act σ Y) (j) (c) (i) :=
  ((G.axis j i).rows Y).cut (S.probe (G.b i) B j c)

def result (B : Act σ Y) (j) (c) := root (G.leaf B j c)

namespace Common

variable {G} {j : ℤ} {a : Profile} (h : G.Common j a)
include h

lemma n (i) : S.n (G.b i) j = a.n := congrArg Profile.n (h i)

lemma frac (i) : S.frac (G.b i) j = a.p := congrArg Profile.p (h i)

lemma grid_pos (k : 0 < (a.n : ℝ)) : 0 < ((G.grid j).n : ℝ) := by
  rw [Nat.cast_pos]
  exact Tray.box_pos _ _ (fun i => (Nat.cast_pos.mp k).trans_eq (h.n i).symm)

lemma card (i) :
    Fintype.card (G.axis j i).ι * (a.n : ℝ) = (G.grid j).n := by
  rw [← h.n i]
  exact_mod_cast (G.axis j i).card.symm

open scoped BigOperators

lemma readout {c : ℝ} {u v : Path d → ℝ}
    (big : (G.grid j).n * c ≤ 𝔼 i, u i)
    (scale : ∀ i, u i = Fintype.card (G.axis j i).ι * v i)
    (empty : (a.n : ℝ) = 0 → ∀ i, 0 ≤ v i) :
    a.n * c ≤ 𝔼 i, v i := by
  rcases (Nat.cast_nonneg (α := ℝ) a.n).eq_or_lt with e|p
  · rw [← e, zero_mul]
    exact Finset.expect_nonneg (fun i _ => empty e.symm i)
  apply le_of_mul_le_mul_left _ (h.grid_pos p)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left big p.le).trans ?_
  rw [Finset.mul_expect, Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => ?_
  rw [scale, ← h.card i]
  exact le_of_eq (by ring)

variable [Uncountable I] [S.Bond C]

lemma interval : a.p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Path d))
  rw [← h.frac i]
  exact G.ex.frac_mem G.pos (G.atB i) j

lemma sub_tree (c) {l} {f : Path l → Path d} (hf : Function.Injective f) (x) :
    m.size (root (G.leaf A j c ∘ f) x) = z a.p x * ((G.grid j).n * m X) := by
  obtain ⟨q,k⟩ := independent G.ex G.b (fun _ => j) G.disjoint G.valid (order d)
    (Finset.nodup_toList _)
  rw [← m.tray]
  exact Cube.root_size (q := q) (fun i => (k i (mem_order i)).2 c)
    (fun i => (k i (mem_order i)).1.trans (h.frac i)) hf x

lemma size (c x) :
    m.size (G.result A j c x) = z a.p x * ((G.grid j).n * m X) :=
  h.sub_tree c Function.injective_id x

end Common
end Batch
end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
