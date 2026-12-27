module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Resolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Deck
import Mathlib.Algebra.Module.BigOperators

/-!
# Maps along a link for the obstruction complex

Cone resolutions from Resolution. Along a path, the past support
(indices on the resolution) and envelope (coefficients allowed)
expand; maps are inclusions. We get the link factorizations and
`pq` on cohomology for every link and every degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor

open SharedCat

universe r
variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {S : Series σ} {a b c : Block I}
variable {d : Block I} {p u p' u' s : Set I} {i j k : ℤ}

abbrev Batch (S : Series σ) (a : Block I) (α : Mat R) :=
  α → RoomSpace S a

variable {α β γ : Mat R}

def mv (A : Matrix β α R) : Batch S a α →+ Batch S a β where
  toFun x j := ∑ i, A j i • x i
  map_zero' := by ext1; simp
  map_add' _ _ := by ext1; simp [smul_add,Finset.sum_add_distrib]

lemma mv_apply (A : Matrix β α R) (x : Batch S a α) (j) :
    mv A x j = ∑ i, A j i • x i := rfl

lemma mv_mv (A : Matrix γ β R) (B : Matrix β α R) (x : Batch S a α) :
    mv A (mv B x) = mv (A*B) x := by
  ext1
  simp only [mv_apply, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

lemma mv_zero (x : Batch S a α) : mv (0 : Matrix β α R) x = 0 := by
  ext1; simp [mv_apply]

@[instance_reducible]
def deck (S : Series σ) (a : Block I) : Deck R where
  M := Batch S a
  act := mv
  one _ := by ext1; simp [mv_apply,Matrix.one_apply]
  mul _ _ _ := (mv_mv ..).symm
  plus _ _ _ := by ext1; simp [mv_apply,add_smul,Finset.sum_add_distrib]

/-- Vertical differential on batches. -/
def V : Batch S a α →+ Batch S a α where
  toFun x j := v (x j)
  map_add' _ _ := funext fun _ => map_add ..
  map_zero' := funext fun _ => map_zero _

lemma V_apply (x : Batch S a α) (i) : V x i = v (x i) := rfl

def room (p u : Set I) (k : ℤ) : AddSubgroup (Batch S a α) where
  carrier := {x | ∀ j, Room p u k (x j)}
  zero_mem' _ := Room.zero
  add_mem' hx hy j := (hx j).add (hy j)
  neg_mem' hx j := (hx j).neg

variable {x : Batch S a α}

lemma enlarge (hp : p ⊆ p') (hu : u ⊆ u') (hx : x ∈ room p u k) :
    x ∈ room p' u' k :=
  fun l => (hx l).mono hp hu

lemma Active.mv_mem (g : Active a p u s) {A : Matrix β α R}
    (h : Supp σ s A) (hx : x ∈ room p u k) :
    mv A x ∈ room p u k :=
  fun l => Room.sum (fun m _ => g.left (hx m) (h l m))

lemma Active.V_mv (g : Active a p u s) {A : Matrix β α R}
    (h : Supp σ s A) (hx : x ∈ room p u k) :
    V (mv A x) = mv A (V x) := by
  ext1
  rw [V_apply,mv_apply,mv_apply,map_sum]
  exact Finset.sum_congr rfl fun m _ => g.linear (hx m) (h _ m)

def page (S : Series σ) (a : Block I) (p u : Set I) (k : ℤ) :
    Page (deck S a) where
  Hi _ := room p u k ⊓ V.ker
  Lo _ := (room p u (k+1)).map V

lemma page_mono (hp : p ⊆ p') (hu : u ⊆ u') :
    page S a p u k ≤ page S a p' u' k :=
  ⟨fun _ _ hx => ⟨enlarge hp hu hx.1,hx.2⟩, fun _ _ hx =>
    let ⟨y,hy,e⟩ := hx; ⟨y,enlarge hp hu hy,e⟩⟩

lemma Active.safe (g : Active a p u s) : (page S a p u k).Safe σ s where
  hi {α β A} ha x hx :=
    ⟨g.mv_mem ha hx.1, show V (mv A x) = 0 by
      have e : V x = 0 := hx.2
      rw [g.V_mv ha hx.1,e,map_zero]⟩
  lo {α β A} ha x hx := by
    rcases hx with ⟨y,hy,rfl⟩
    exact ⟨mv A y,g.mv_mem ha hy,g.V_mv ha hy⟩

/-- Conditions at vertex b, including leg start. -/
structure Station (a b : Block I) (p u : Set I) : Prop where
  off : Disjoint a.s u
  sub : p ⊆ u
  active : Active a p u b.s

lemma Station.first : Station a a ∅ ∅ := by
  constructor <;> simp [Active]

lemma Station.later (hoff : Disjoint a.s (p ∪ b.s)) (hp : Disjoint p b.s) :
    Station a b p (p ∪ b.s) :=
  ⟨hoff,Set.subset_union_left, Set.subset_union_right.trans Set.subset_union_right,
    fun _ => ⟨Set.subset_union_right, Set.disjoint_union_right.mpr
      ⟨(hoff.mono_right Set.subset_union_right).symm, hp.symm⟩⟩⟩

lemma Active.or {t : Set I} (g : Active a p u s) (g' : Active a p u t) :
    Active a p u (s ∪ t) :=
  ⟨Set.union_subset g.1 g'.1, fun h =>
    ⟨Set.union_subset (g.2 h).1 (g'.2 h).1,
      Set.disjoint_union_left.mpr ⟨(g.2 h).2,(g'.2 h).2⟩⟩⟩

lemma Active.more (g : Active a p u s) (le : u ⊆ u') :
    Active a p u' s :=
  ⟨g.1.trans (Set.union_subset_union_right _ le), fun h =>
    ⟨(g.2 h).1.trans le, (g.2 h).2⟩⟩

lemma active_of (h : s ⊆ u) (hd : Disjoint s (a.s ∪ p)) :
    Active a p u s :=
  ⟨h.trans Set.subset_union_right, fun _ => ⟨h,hd⟩⟩

/-- One link. Old supports p,u; new p', p'∪c. -/
structure Passage (a b c d : Block I) (p u p' : Set I) : Prop where
  old : Station a b p u
  past : u ⊆ p'
  extra : d.s ⊆ p'
  fresh : Disjoint d.s u
  left : Disjoint a.s (p' ∪ c.s)
  right : Disjoint p' c.s

namespace Passage

variable (g : Passage a b c d p u p')

include g

lemma next : Station a c p' (p' ∪ c.s) :=
  .later g.left g.right

lemma pp : p ⊆ p' := g.old.sub.trans g.past
lemma uu : u ⊆ p' ∪ c.s := g.past.trans Set.subset_union_left
lemma du : d.s ⊆ p' ∪ c.s := g.extra.trans Set.subset_union_left

lemma d_fresh : Disjoint d.s (a.s ∪ u) :=
  Set.disjoint_union_right.mpr ⟨g.left.symm.mono_left g.du,g.fresh⟩
lemma c_fresh : Disjoint c.s (a.s ∪ u) :=
  Set.disjoint_union_right.mpr ⟨g.left.symm.mono_left Set.subset_union_right,
    g.right.symm.mono_right g.past⟩

lemma mid : Active a p p' (b.s ∪ d.s) :=
  (g.old.active.more g.past).or (active_of g.extra (g.d_fresh.mono_right
    (Set.union_subset_union_right _ g.old.sub)))

/-- In particular the middle complex has the three-block action. -/
lemma middle : Active a p (p' ∪ c.s) (b.s ∪ d.s ∪ c.s) :=
  (g.mid.more Set.subset_union_left).or (active_of Set.subset_union_right (g.c_fresh.mono_right
    (Set.union_subset_union_right _ g.old.sub)))

/-- p q test on coefficient cohomology. -/
lemma annihilate (pos : S.Positive)
    {r s : R} (hr : r ∈ σ.R (b.s ∪ d.s)) (hs : s ∈ σ.R (d.s ∪ c.s))
    {x : RoomSpace S a} (hx : Room p u k x) (e : v x = 0) :
    ∃ y, Room p' (p' ∪ c.s) (k+1) y ∧ v y = r • s • x := by
  have hx' := hx.mono Set.Subset.rfl g.past
  have h := (g.mid.left hx' hr).mono g.pp Set.Subset.rfl
  have h' : v (r • x) = 0 := by rw [g.mid.linear hx' hr,e,smul_zero]
  obtain ⟨y,hy,ey⟩ := h.acyclic (d.infinite.nonempty.mono g.extra) pos h'
  have ds := Set.disjoint_union_left.mpr ⟨g.d_fresh,g.c_fresh⟩
  refine ⟨_,(hy.mono Set.Subset.rfl Set.subset_union_left).right
    (σ.mono (Set.union_subset_union_left _ g.extra) hs), ?_⟩
  rw [hx.flip ds hs, v_right (ds.mono_right Set.subset_union_left) hs, ey, smul_comm]

lemma pq (pos : S.Positive) {P Q : Matrix (Mat.unit R) (Mat.unit R) R}
    (hp : Supp σ (b.s ∪ d.s) P) (hq : Supp σ (d.s ∪ c.s) Q)
    {x : Batch S a (Mat.unit R)} (hx : x ∈ (page S a p u k).Hi _) :
    mv P (mv Q x) ∈ (page S a p' (p' ∪ c.s) k).Lo _ := by
  obtain ⟨y,hy,e⟩ := g.annihilate pos (hp () ()) (hq () ()) (hx.1 ())
    (congrFun (show V x = 0 from hx.2) ())
  refine ⟨fun _ => y, fun _ => hy, funext fun | () => ?_⟩
  rw [mv_apply, Fintype.sum_unique, mv_apply, Fintype.sum_unique]
  exact e

end Passage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor
