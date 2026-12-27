module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RObj.Eval
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.SetTheory.Cardinal.Arithmetic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P3.Global

universe r

open SharedCat

variable {I : Type} {R : Type r} [Ring R]

/-! ## Blocks -/

/-- A countably infinite set of axes. -/
@[ext]
structure Block (I : Type) where
  s : Set I
  countable : s.Countable
  infinite : s.Infinite

namespace Block

variable (B : Block I)

instance : Countable B.s := B.countable
instance : Infinite B.s := B.infinite.to_subtype

/-- Union of two blocks. -/
def union (C : Block I) : Block I :=
  ⟨_, B.countable.union C.countable, B.infinite.mono Set.subset_union_left⟩

@[simp] theorem union_s (C : Block I) : (B.union C).s = B.s ∪ C.s := rfl

/-- Choose a block inside an infinite set. -/
theorem exists_subset {U : Set I} (h : U.Infinite) : ∃ B : Block I, B.s ⊆ U := by
  obtain ⟨s, hs, hc, hi⟩ := h.exists_subset_countable_infinite
  exact ⟨⟨_, hc, hi⟩, hs⟩

theorem exists_pairwiseDisjoint [Infinite I] :
    ∃ b : I → Block I, Pairwise fun i j => Disjoint (b i).s (b j).s := by
  have h : Cardinal.mk (I × ℕ) ≤ Cardinal.mk I := by
    simp [Cardinal.mk_prod]
  obtain ⟨f⟩ : Nonempty (I × ℕ ↪ I) := h
  refine ⟨fun i => ⟨Set.range (fun n => f (i,n)), Set.countable_range _, ?_⟩, ?_⟩
  · apply Set.infinite_range_of_injective
    intro x y e
    simpa using f.injective e
  · intro i j h
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    exact h (Prod.mk.inj (f.injective he.symm)).1

end Block

/-! ## Rings and restrictions -/

/-- A system of subrings indexed by supports. Entries with disjoint supports commute.
Used in this generality even if the axes have additional structure such as an order. -/
structure Supports (I : Type) (R' : Type r) [Ring R'] where
  R : Set I → Subring R'
  mono : Monotone R
  commute {s t : Set I} (hst : Disjoint s t) {x y : R'} (hx : x ∈ R s) (hy : y ∈ R t) :
    Commute x y

-- Ambient ring variable called `R`. Supports notation `σ.R s`.

variable (σ : Supports I R) {s t u : Set I}

/-- Inclusion on nested supports. Functorial by definitional equality. -/
@[instance_reducible]
def Supports.incl (h : s ⊆ t) : σ.R s →+* σ.R t := Subring.inclusion (σ.mono h)

@[simp] lemma Supports.coe_incl (h : s ⊆ t) (x : σ.R s) :
    (σ.incl h x : R) = (x : R) := rfl

lemma Supports.incl_comp (h : s ⊆ t) (h' : t ⊆ u) :
    (σ.incl h').comp (σ.incl h) = σ.incl (h.trans h') := rfl

variable {C : Type*} [Category* C]

/-- Left module over `σ.R s`. -/
abbrev Supports.Mod (s : Set I) := RObj (σ.R s) AddCommGrpCat.{max 1 r}

/-- Restrict an action from ambient ring to a smaller support. -/
abbrev Supports.on [Preadditive C] (s : Set I) (X : RObj R C) :
    RObj (σ.R s) C := X.res (σ.R s).subtype

/-- Restrict action to smaller support. -/
abbrev Supports.res [Preadditive C] (X : RObj (σ.R t) C) (h : s ⊆ t) :
    RObj (σ.R s) C := X.res (σ.incl h)

/-! ## Systems -/

/-- Extend matrix coefficients on increasing a support. -/
abbrev Supports.extend (h : s ⊆ t) : CochainComplex (Mat (σ.R s)) ℤ ⥤
    CochainComplex (Mat (σ.R t)) ℤ :=
  (Mat.prolong (σ.incl h)).mapHomologicalComplex _

structure System where
  /-- Matrix complex for each block. -/
  K (B : Block I) : CochainComplex (Mat (σ.R B.s)) ℤ
  below (B : Block I) (j : ℤ) (h : j < 0) : IsEmpty ((K B).X j)
  trans (A B : Block I) (h : Disjoint A.s B.s) :
    HomotopyEquiv
      ((σ.extend Set.subset_union_left).obj (K A))
      ((σ.extend Set.subset_union_right).obj (K B))

namespace System

variable {σ} (S : System σ)

section

variable [Preadditive C] [HasFiniteBiproducts C]

/-- Evaluate the complex. -/
@[instance_reducible]
def eval (B : Block I) : RObj (σ.R B.s) C ⥤ CochainComplex C ℤ where
  obj X := (X.eval.mapHomologicalComplex _).obj (S.K B)
  map f := ((RObj.evalMap f).mapHomologicalComplex _).app (S.K B)

/-- Evaluate a transfer equivalence. -/
def transfer (A B : Block I) (h : Disjoint A.s B.s) (X : RObj (σ.R (A.s ∪ B.s)) C) :
    HomotopyEquiv
      ((S.eval A).obj (σ.res X Set.subset_union_left))
      ((S.eval B).obj (σ.res X Set.subset_union_right)) :=
  X.eval.mapHomotopyEquiv (S.trans A B h)

lemma transfer_natural (A B : Block I) (h : Disjoint A.s B.s)
    {X Y : RObj (σ.R (A.s ∪ B.s)) C} (f : X ⟶ Y) :
    (S.transfer A B h X).hom ≫
      (S.eval B).map ((RObj.restrict (σ.incl Set.subset_union_right)).map f) =
    (S.eval A).map ((RObj.restrict (σ.incl Set.subset_union_left)).map f) ≫
      (S.transfer A B h Y).hom :=
  ((RObj.evalMap f).mapHomologicalComplex _).naturality (S.trans A B h).hom

end

variable [Abelian C]

/-- Cohomology after evaluation. -/
@[instance_reducible]
def H (B : Block I) (j : ℤ) : RObj (σ.R B.s) C ⥤ C :=
  S.eval B ⋙ HomologicalComplex.homologyFunctor _ _ j

/-- Transfer isomorphism. -/
def transferH (A B : Block I) (h : Disjoint A.s B.s) (j : ℤ)
    (X : RObj (σ.R (A.s ∪ B.s)) C) :
    (S.H A j).obj (σ.res X Set.subset_union_left) ≅
      (S.H B j).obj (σ.res X Set.subset_union_right) :=
  (S.transfer A B h X).toHomologyIso j

/-- Cohomology on an object with full action. -/
abbrev hw (W : RObj R C) (B : Block I) (j : ℤ) :=
  (S.H B j).obj (σ.on B.s W)

end System


/-- Chain of mutually disjoint blocks (vertices). -/
structure PathSpine (I : Type) (n : ℕ) where
  v : Fin (n+1) → Block I
  vv : Pairwise (fun i j => Disjoint (v i).s (v j).s)

/-- Such a chain with additional blocks assigned to each consecutive pair. -/
structure PathShape (I : Type) (n : ℕ) extends PathSpine I n where
  a : Fin n → Block I
  va (i j) : Disjoint (v i).s (a j).s
  aa : Pairwise (fun i j => Disjoint (a i).s (a j).s)

variable {n : ℕ}

theorem PathSpine.vv_succ (p : PathSpine I n) (i : Fin n) :
    Disjoint (p.v i.castSucc).s (p.v i.succ).s :=
  p.vv Fin.castSucc_lt_succ.ne

/-- Module data at a link from `X` to `Y` with additional block `A`.
Maps satisfy g p q f = 0 (`q` applied before `p`). -/
structure Supports.Link (X A Y : Block I) (M : σ.Mod X.s) (L : σ.Mod Y.s) where
  N : σ.Mod (X.s ∪ A.s ∪ Y.s)
  f : M ⟶ σ.res N (Set.subset_union_left.trans Set.subset_union_left)
  g : σ.res N Set.subset_union_right ⟶ L
  pq (p : σ.R (X.s ∪ A.s)) (q : σ.R (A.s ∪ Y.s)) :
    f.hom ≫ N.act (σ.incl (Set.union_subset_union_left _ Set.subset_union_right) q) ≫
      N.act (σ.incl Set.subset_union_left p) ≫ g.hom = 0

namespace System

variable {σ} (S : System σ)

/-- Map of cohomology groups along a link. -/
def linkH {X A Y : Block I} {M : σ.Mod X.s} {L : σ.Mod Y.s}
    (l : σ.Link X A Y M L) (h : Disjoint X.s Y.s) (j : ℤ) :
    (S.H X j).obj M ⟶ (S.H Y j).obj L :=
  let N := σ.res l.N (Set.union_subset_union_left Y.s Set.subset_union_left)
  (S.H X j).map l.f ≫ (S.transferH X Y h j N).hom ≫ (S.H Y j).map l.g

/-- Path vanishing in degree j. We say "the composite is zero" by following
an element `z` of cohomology and requiring that it always ends up zero. -/
def Vanishes (j : ℤ) (p : PathShape I n) : Prop :=
  ∀ (M : ∀ i, σ.Mod (p.v i).s)
    (L : ∀ i : Fin n, σ.Link (p.v i.castSucc) (p.a i) (p.v i.succ)
      (M i.castSucc) (M i.succ))
    (z : ∀ i, (S.H (C := AddCommGrpCat) (p.v i) j).obj (M i)),
    (∀ i : Fin n, S.linkH (L i) (p.vv_succ i) j (z i.castSucc) = z i.succ) →
    z (Fin.last n) = 0

def PathCondition : Prop :=
  ∃ d : ℤ → ℕ, ∀ j : ℤ, 0 ≤ j →
    0 < d j ∧ ∀ n ≥ d j, ∀ p : PathShape I n, S.Vanishes j p

end System

namespace PathShape

variable {b m : ℕ}

def slot (h : b + m ≤ n) : Fin m ↪ Fin n where
  toFun i := (i.natAdd b).castLE h
  inj' _ _ e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

abbrev point (h : b + m ≤ n) : Fin (m+1) ↪ Fin (n+1) :=
  slot (Nat.succ_le_succ h)

def segment (p : PathShape I n) (h : b + m ≤ n) : PathShape I m where
  v i := p.v (point h i)
  a i := p.a (slot h i)
  vv _ _ ne := p.vv ((point h).injective.ne ne)
  va _ _ := p.va ..
  aa _ _ ne := p.aa ((slot h).injective.ne ne)

end PathShape

namespace System
open PathShape

lemma all_longer {σ : Supports I R} {S : System σ} {j} {m}
    (h : ∀ p : PathShape I m, S.Vanishes j p) (mn : m ≤ n) (p : PathShape I n) :
    S.Vanishes j p := by
  intro M L z hz
  have fit : 0+m ≤ n := by omega
  let t := point fit (Fin.last m)
  have vanish : z t = 0 :=
    h (p.segment fit) (fun i => M (point fit i)) (fun i => L (slot fit i))
      (fun i => z (point fit i)) (fun i => hz (slot fit i))
  suffices ∀ i, t ≤ i → z i = 0 from this _ (Fin.le_last t)
  intro i hi
  induction i using Fin.induction with
  | zero => rwa [← hi.antisymm (Fin.zero_le t)]
  | succ i ih =>
    rcases hi.eq_or_lt with e|g
    · rwa [← e]
    rw [← hz,ih (Nat.le_of_lt_succ g)]
    exact (S.linkH (L i) (p.vv_succ i) j).hom.map_zero

end System

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
