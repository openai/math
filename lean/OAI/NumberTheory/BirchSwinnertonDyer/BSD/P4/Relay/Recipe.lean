module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Path
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay
open SharedCat

/-- Room at each vertex of a face. -/
@[instance_reducible] def room (I : Face) (i : I) : Room := ⟨I, i, i.property⟩

/-- Matrix of signed sums of paths. -/
def Fan (I J : Face) := ∀ i : I, ∀ j : J, Expr Step (room I i) (room J j)

variable {I J K : Face}

namespace Fan

def entry (f : Fan I J) (i : I) (j : J) := f i j

instance : AddCommMonoid (Fan I J) := inferInstanceAs (AddCommMonoid (∀ i : I, ∀ j : J,
  Expr Step (room I i) (room J j)))

instance : Neg (Fan I J) := ⟨fun f i j => (f.entry i j).neg⟩

instance : Sub (Fan I J) := ⟨fun f g => f + -g⟩

def entryHom (i : I) (j : J) : Fan I J →+ Expr Step (room I i) (room J j) where
  toFun f := f.entry i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma entry_zero (i : I) (j : J) : (0 : Fan I J).entry i j = 0 := rfl

@[simp] lemma entry_add (f g : Fan I J) (i : I) (j : J) :
    (f+g).entry i j = f.entry i j + g.entry i j := rfl

@[simp] lemma entry_neg (f : Fan I J) (i : I) (j : J) :
    (-f).entry i j = (f.entry i j).neg := rfl

@[simp] lemma entry_sub (f g : Fan I J) (i : I) (j : J) :
    (f-g).entry i j = f.entry i j + (g.entry i j).neg := rfl

@[simp] lemma entry_sum {α : Type*} (s : Finset α) (f : α → Fan I J) (i : I) (j : J) :
    (∑ k ∈ s, f k).entry i j = ∑ k ∈ s, (f k).entry i j :=
  map_sum (entryHom i j) f s

def comp (f : Fan I J) (g : Fan J K) : Fan I K :=
  fun i k => ∑ j : J, (f.entry i j).comp (g.entry j k)

lemma entry_comp (f : Fan I J) (g : Fan J K) (i : I) (k : K) :
    (f.comp g).entry i k = ∑ j : J, (f.entry i j).comp (g.entry j k) := rfl

variable {C : Type*} [Category* C] [Preadditive C] (R : Packet C)

/-- Evaluate an individual entry. -/
def atRoot (f : Fan I J) (i : I) (j : J) : R.X I ⟶ R.X J :=
  (f.entry i j).eval R.val

def eval (f : Fan I J) : R.X I ⟶ R.X J :=
  ∑ i : I, ∑ j : J, f.atRoot R i j

@[simp] lemma eval_zero : (0 : Fan I J).eval R = 0 := by
  simp [eval, atRoot]

@[simp] lemma eval_add (f g : Fan I J) : (f+g).eval R = f.eval R + g.eval R := by
  simp [eval, atRoot, Finset.sum_add_distrib]

@[simp] lemma eval_neg (f : Fan I J) : (-f).eval R = -f.eval R := by
  simp [eval, atRoot]

@[simp] lemma eval_sub (f g : Fan I J) : (f-g).eval R = f.eval R - g.eval R := by
  change (f + -g).eval R = _
  simp [sub_eq_add_neg]

def evalHom : Fan I J →+ (R.X I ⟶ R.X J) where
  toFun := eval R
  map_zero' := eval_zero R
  map_add' := eval_add R

@[simp] lemma eval_sum {α : Type*} (s : Finset α) (f : α → Fan I J) :
    (∑ k ∈ s, f k).eval R = ∑ k ∈ s, (f k).eval R :=
  map_sum (evalHom R) f s

@[reassoc] lemma root_atRoot (f : Fan I J) (i : I) (j : J) :
    R.root I i ≫ f.atRoot R i j = f.atRoot R i j :=
  (f.entry i j).unit_eval R.val

@[reassoc] lemma atRoot_root (f : Fan I J) (i : I) (j : J) :
    f.atRoot R i j ≫ R.root J j = f.atRoot R i j :=
  (f.entry i j).eval_unit R.val

@[reassoc] lemma root_eval (f : Fan I J) (i : I) :
    R.root I i ≫ f.eval R = ∑ j : J, f.atRoot R i j := by
  rw [eval, Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp [Preadditive.comp_sum, root_atRoot]
  · intro k _ ne
    rw [Preadditive.comp_sum]
    have h := (R.proj I).comp_of_disjoint (sector_chamber I i) (sector_chamber I k)
      (chamber_disjoint (fun e => ne (Subtype.ext e.symm)))
    change R.root I i ≫ R.root I k = 0 at h
    exact Finset.sum_eq_zero fun j _ => by
      rw [← root_atRoot R f k j, ← Category.assoc, h, Limits.zero_comp]
  · simp

lemma project (f : Fan I J) (i : I) (j : J) :
    R.root I i ≫ f.eval R ≫ R.root J j = f.atRoot R i j := by
  rw [root_eval_assoc, Preadditive.sum_comp, Finset.sum_eq_single j]
  · exact atRoot_root ..
  · intro k _ ne
    have h := (R.proj J).comp_of_disjoint (sector_chamber J k) (sector_chamber J j)
      (chamber_disjoint (fun e => ne (Subtype.ext e)))
    change R.root J k ≫ R.root J j = 0 at h
    rw [← atRoot_root R f i k, Category.assoc, h, Limits.comp_zero]
  · simp

lemma atRoot_comp (f : Fan I J) (g : Fan J K) (i : I) (k : K) :
    (f.comp g).atRoot R i k = ∑ j : J, f.atRoot R i j ≫ g.atRoot R j k := by
  simp [atRoot, entry_comp]

@[simp] lemma eval_comp (f : Fan I J) (g : Fan J K) :
    (f.comp g).eval R = f.eval R ≫ g.eval R := by
  rw [eval, eval, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [atRoot_comp]
  rw [Finset.sum_comm, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv => rhs; rw [← atRoot_root R f i j]
  rw [Category.assoc, root_eval, Preadditive.comp_sum]

@[reassoc]
lemma naturality {R R' : Packet C} (m : R.Map R') (f : Fan I J) :
    f.eval R ≫ m.f J = m.f I ≫ f.eval R' := by
  simp only [eval, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => m.expr_f _

/-- Complexity and delay assertions on an individual fan.
`n` is the exclusive upper bound on vertex indices.
`l` bounds both path length and log-cardinality per entry. -/
structure Good (s : Scale) (f : Fan I J) (n l : ℕ) (lo hi : ℝ) : Prop where
  plain : ∀ i j, (f.entry i j).All fun p => p.All Step.Plain
  vertices : ∀ i j, (f.entry i j).All fun p => p.On fun x => x.I ⊆ Finset.range n
  len : ∀ i j, (f.entry i j).All fun p => p.length ≤ l
  delays : ∀ i j, (f.entry i j).All fun p => Delays s p lo hi
  card : ∀ i j, (f.entry i j).card ≤ 2^l

/-- Diagonal path matrix, empty word. -/
def unit (I : Face) : Fan I I := fun i j =>
  if h : i = j then by subst j; exact Expr.one .nil else 0

variable {x : ℕ}

def leaf (e : Adds x I J) : Fan I J := fun i j =>
  if h : i.val = j.val then Expr.single (.leaf x e h) else 0

def rm (e : Adds x I J) : Fan J I := fun i j =>
  if h : i.val = j.val then Expr.single (.drop x e h) else 0

def swap (e : Adds x I J) : Fan I J := fun _ j =>
  if h : x = j.val then Expr.single (.switch (show Adds j.val I J from h ▸ e)) else 0

def ins (e : Adds x I J) : Fan I J := leaf e + swap e

end Fan

/-! ## Canonical formulas -/

abbrev Piece (n m : ℤ) := Fan (initial n) (initial m)

/-- A prefix of the product projector; `k` tests applied in increasing order
`0,1,...,k-1`. Zero on faces missing a tested vertex. -/
def prefixProj (I : Face) : ℕ → Fan I I
  | 0 => .unit I
  | k+1 =>
    if h : k ∈ I then
      let e := Adds.of_mem h
      (prefixProj I k).comp (Fan.unit I - (Fan.rm e).comp (Fan.leaf e))
    else 0

namespace Recipe

/-- Full residual projector. -/
def residual (n : ℤ) : Piece n n := prefixProj (initial n) n.toNat

/-- Layer-top leaf projector (omit the last vertex). -/
def pre (n : ℤ) : Piece n n := prefixProj (initial n) (n.toNat-1)

/-- Iteration error map, each path has exactly one switch. -/
def error (n : ℤ) : Piece n n :=
  - ∑ j ∈ Finset.range (n.toNat-1),
    if h : j ∈ initial n then
      let e := Adds.of_mem h
      (prefixProj (initial n) j).comp ((Fan.rm e).comp (Fan.swap e))
    else 0

/-- Iterative approximation to top projection:
`pre + error·pre + ⋯ + error^(k-1)·pre`. -/
def approx (n : ℤ) : ℕ → Piece n n
  | 0 => 0
  | k+1 => pre n + (error n).comp (approx n k)

variable (s : Scale)

/-- A strict bound on the number of switches in a feasible path
within one layer. -/
def fuel (n : ℤ) : ℕ :=
  (⌊s.horizon / s.lo⌋₊ + 1) * (n.toNat + 1)

/-- Layer-top projection Π. -/
def latch (n : ℤ) : Piece n n := approx n (fuel s n)

lemma adds (n : ℤ) (h : 0 ≤ n) :
    Adds n.toNat (initial n) (initial (n+1)) := by
  convert initial_add n.toNat using 1 <;> rw [Int.toNat_of_nonneg h]

/- The following are the operations in the last direction,
with `n` indexing the smaller face. -/

def leaf (n : ℤ) : Piece n (n+1) :=
  if h : 0 ≤ n then Fan.leaf (adds n h) else 0

def swap (n : ℤ) : Piece n (n+1) :=
  if h : 0 ≤ n then Fan.swap (adds n h) else 0

def ins (n : ℤ) : Piece n (n+1) := leaf n + swap n

def rm (n : ℤ) : Piece (n+1) n :=
  if h : 0 ≤ n then Fan.rm (adds n h) else 0

/-- Unsheared projection to new. -/
def projRawNew (n : ℤ) : Piece n n :=
  (latch s n).comp (residual n)

/-- Projection to old, unchanged by shear. -/
def projOld (n : ℤ) : Piece (n+1) n :=
  (latch s (n+1)).comp (rm n)

/-- Unsheared local section from old.
(The local section from new is `residual`.) -/
def secRawOld (n : ℤ) : Piece n (n+1) :=
  (residual n).comp (leaf n)

def wRaw (n : ℤ) : Piece n n :=
  - ((swap n).comp (projOld s n))

/-- Correction W. -/
def w (n : ℤ) : Piece n n := (residual n).comp (wRaw s n)

/-- Raw new-to-new block P. -/
def p (n : ℤ) : Piece n (n+1) :=
  ((residual n).comp (ins n)).comp (projRawNew s (n+1))

/-- Raw old-to-old block U. -/
def u (n : ℤ) : Piece n (n+1) :=
  ((secRawOld n).comp (ins (n+1))).comp (projOld s (n+1))

/-- Raw old-to-new block J. -/
def j (n : ℤ) : Piece n (n+1+1) :=
  ((secRawOld n).comp (ins (n+1))).comp (projRawNew s (n+1+1))

/-- Projection in final coordinates from degree n+1 to new. -/
def projNew (n : ℤ) : Piece (n+1) (n+1) :=
  projRawNew s (n+1) - (projOld s n).comp (p s n)

/-- Local section from old in final coordinates. -/
def secOld (n : ℤ) : Piece n (n+1) :=
  secRawOld n + p s n

/- Perturbation blocks Δ, indexed by source lane, named as in
`P3.Paired.Blocks`: a (old to old), b (old to new), c (new to new),
p (new to old). Note the minus sign in Δp. -/

def deltaA (n : ℤ) : Piece n (n+1) :=
  (w s n).comp (u s n)

def deltaB (n : ℤ) : Piece n (n+1+1) :=
  (w s n).comp (j s n - (u s n).comp (p s (n+1)))

def deltaC (n : ℤ) : Piece n (n+1) :=
  (w s n).comp (p s n)

def deltaP (n : ℤ) : Piece n n :=
  -w s n

/-- Coarse polynomial cost, with `n` typically the vertex bound. -/
def cost (n : ℕ) : ℕ :=
  10000 * (⌊s.horizon / s.lo⌋₊ + 1) * (n+1)^4

end Recipe
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer
