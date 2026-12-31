module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Averaging definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-!
## Finite bracketings for binary constructions
-/

section

/-- A binary bracketing of one or more inputs. Used to reduce proofs about
many-fold averaging to binary stability properties, without needing to discuss
associativity up to isomorphism. -/
inductive Fold (ι : Type) : Type
  | leaf (i : ι)
  | pair (s t : Fold ι)

namespace Fold

variable {ι : Type}

/-- Leaves of a bracketing. -/
@[instance_reducible] def Path : Fold ι → Type
  | .leaf _ => Unit
  | .pair s t => s.Path ⊕ t.Path

instance (t : Fold ι) : Nonempty t.Path := by
  induction t with
  | leaf => exact ⟨()⟩
  | pair _ _ hs => exact hs.elim fun p => ⟨.inl p⟩

instance instFintype : (t : Fold ι) → Fintype t.Path
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .pair s t =>
    letI := instFintype s
    letI := instFintype t
    inferInstanceAs (Fintype (s.Path ⊕ t.Path))

def label : (t : Fold ι) → t.Path → ι
  | .leaf i => fun _ => i
  | .pair s t => Sum.elim s.label t.label

@[simp] theorem label_leaf (i : ι) (p) : (leaf i).label p = i := rfl

@[simp] theorem label_inl (s t : Fold ι) (p : s.Path) :
    (pair s t).label (.inl p) = s.label p := rfl
@[simp] theorem label_inr (s t : Fold ι) (p : t.Path) :
    (pair s t).label (.inr p) = t.label p := rfl

def size (t : Fold ι) : ℕ := Fintype.card t.Path

@[simp] theorem size_leaf (i : ι) : (leaf i).size = 1 :=
  Fintype.card_unit

@[simp] theorem size_pair (s t : Fold ι) :
    (pair s t).size = s.size + t.size :=
  Fintype.card_sum

theorem exists_bijective (ι : Type) [Finite ι] [Nonempty ι] :
    ∃ t : Fold ι, Function.Bijective t.label := by
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) (hs : s.Nonempty) :
      ∃ t : Fold ι, t.size = s.card ∧ ∀ i ∈ s, ∃ p, t.label p = i := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => exact ⟨leaf i, by simp, fun j hj => ⟨(), (Finset.mem_singleton.mp hj).symm⟩⟩
    | cons i s h hs ih =>
      obtain ⟨t, ht, hl⟩ := ih
      refine ⟨pair (leaf i) t, by simp [ht, Nat.add_comm], fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl|hj
      · exact ⟨.inl (), rfl⟩
      · obtain ⟨p,hp⟩ := hl _ hj
        exact ⟨.inr p, hp⟩

  obtain ⟨t, h, hl⟩ := aux _ Finset.univ_nonempty
  exact ⟨t, Fintype.bijective_iff_surjective_and_card _ |>.mpr
    ⟨fun i => hl i (Finset.mem_univ i), h⟩⟩

def canonical (ι : Type) [Finite ι] [Nonempty ι] : Fold ι :=
  (exists_bijective ι).choose

theorem bijective (ι : Type) [Finite ι] [Nonempty ι] :
    Function.Bijective (canonical ι).label :=
  (exists_bijective ι).choose_spec

end Fold

end

/-!
## Bracketed sums of bundles
-/

section

open scoped Ac

namespace Fold

variable {R : Arith} {ι : Type}

/-- Sum along the leaves of a bracketing. -/
@[instance_reducible] def bundle : Fold ι → (ι → R.Bundle) → R.Bundle
  | .leaf i, X => X i
  | .pair s t, X => (s.bundle X).bip (t.bundle X)

/-- Sum of cuts along the leaves. -/
def cut : (t : Fold ι) → (X : ι → R.Bundle) → ((i : ι) → (X i).Cut) →
    (t.bundle X).Cut
  | .leaf i, _, c => c i
  | .pair s t, X, c => (s.cut X c).prod (t.cut X c)

def incl :
    (t : Fold ι) → (X : ι → R.Bundle) → (p : t.Path) →
      Mor (X (t.label p)).obj (t.bundle X).obj
  | .leaf _, _, _ => aid _
  | .pair s _, X, .inl p => s.incl X p ≫ₐ bip.inl
  | .pair _ t, X, .inr p => t.incl X p ≫ₐ bip.inr

def desc {Y : R.C} : (t : Fold ι) → (X : ι → R.Bundle) →
    ((i : ι) → Mor (X i).obj Y) → Mor (t.bundle X).obj Y
  | .leaf i, _, f => f i
  | .pair s t, X, f => bip.desc (s.desc X f) (t.desc X f)

theorem incl_desc (t : Fold ι) (X : ι → R.Bundle) {Y : R.C}
    (f : (i : ι) → Mor (X i).obj Y) (p : t.Path) :
    t.incl X p ≫ₐ t.desc X f = f (t.label p) := by
  induction t with
  | leaf => exact Mor.aid_seq _
  | pair s t ihs iht =>
    cases p <;> erw [incl, desc, Mor.seq_assoc]
    · rw [bip.inl_desc]; apply ihs
    · rw [bip.inr_desc]; apply iht

end Fold

end

/-!
## Weighted finite averages
-/

section

open scoped Ac

/-- Averaging setup: bracketed sum, with a common neutral tensor factor. -/
structure Avg (R : Arith) (ι : Type) where
  tree : Fold ι
  bijective : Function.Bijective tree.label
  ribbon : R.Bundle

namespace Avg

variable {R : Arith} {ι : Type} (a : Avg R ι)

/-- Normalization conditions. -/
structure Valid : Prop where
  neutral : a.ribbon.Neutral
  rank : a.ribbon.rank = 1 / Nat.card ι

def of [Finite ι] [Nonempty ι] (Z : R.Bundle) : Avg R ι :=
  ⟨.canonical ι, Fold.bijective ι, Z⟩

variable (X : ι → R.Bundle)

@[instance_reducible]
def bundle : R.Bundle :=
  a.tree.bundle (fun i => a.ribbon.tensor (X i))

def cut (c : (i : ι) → (X i).Cut) : (a.bundle X).Cut :=
  a.tree.cut (fun i => a.ribbon.tensor (X i))
    (fun i => (tLeft a.ribbon.gen).sub (c i))

/-- Inclusion at a leaf, with transported label. -/
def atPath (p : a.tree.Path) (i : ι) (h : a.tree.label p = i) :
    Mor (a.ribbon.tensor (X i)).obj (a.bundle X).obj :=
  h ▸ a.tree.incl (fun i => a.ribbon.tensor (X i)) p

def incl (i : ι) : Mor (a.ribbon.tensor (X i)).obj (a.bundle X).obj :=
  a.atPath X _ i (a.bijective.2 i).choose_spec

theorem incl_label (p : a.tree.Path) :
    a.incl X (a.tree.label p) =
      a.tree.incl (fun i => a.ribbon.tensor (X i)) p := by
  have aux (q : a.tree.Path) (h : a.tree.label q = a.tree.label p) :
      a.atPath X q _ h = a.tree.incl (fun i => a.ribbon.tensor (X i)) p := by
    obtain rfl := a.bijective.1 h
    rfl
  exact aux _ _

variable (Y : ι → R.Bundle)

/-- Matrix with one allowed entry per column. -/
def map (σ : ι → ι) (f : (i : ι) → Mor (X i).obj (Y (σ i)).obj) :
    Mor (a.bundle X).obj (a.bundle Y).obj :=
  a.tree.desc _ (fun i => a.ribbon.obj ◁ₐ f i ≫ₐ a.incl Y _)

theorem incl_map (σ : ι → ι) (f : (i : ι) → Mor (X i).obj (Y (σ i)).obj) (i : ι) :
    a.incl X i ≫ₐ a.map X Y σ f = a.ribbon.obj ◁ₐ f i ≫ₐ a.incl Y (σ i) := by
  obtain ⟨p,rfl⟩ := a.bijective.2 i
  rw [incl_label, map, Fold.incl_desc]

end Avg

end

/-!
## Averaging hubs
-/

section

variable {ι : Type} {R : Arith}

namespace Hub

/-- Tensor by a bundle on the left. -/
@[instance_reducible]
def amp (x : Hub R) (Z : R.Bundle) : Hub R where
  X := Z.tensor x.X
  L i := (tLeft Z.gen).sub (x.L i)
  slot F f := (tLeft Z.gen).sub (x.slot F f)

@[instance_reducible]
def bip (x y : Hub R) : Hub R where
  X := x.X.bip y.X
  L i := (x.L i).prod (y.L i)
  slot F f := (x.slot F f).prod (y.slot F f)

end Hub

@[instance_reducible]
def Fold.hub (t : Fold ι) (x : ι → Hub R) : Hub R where
  X := t.bundle fun i => (x i).X
  L w := t.cut _ fun i => (x i).L w
  slot F f := t.cut _ fun i => (x i).slot F f

@[instance_reducible]
def Avg.hub (a : Avg R ι) (x : ι → Hub R) : Hub R :=
  a.tree.hub fun i => (x i).amp a.ribbon

end

/-!
## Padding index offsets

For Følner averaging (`mixed:assembled`) we can use cells in the full signed
index group, translating naively by the desired hop index. Choose one padding
prime and correct all degrees there.
-/

section

namespace Ix

def pad (q : Nat.Primes) (W w : ℝ) (x : Ix) : Ix :=
  x + Finsupp.single q (W - x.degree - w)

@[simp] theorem degree_pad (q : Nat.Primes) (W w : ℝ) (x : Ix) :
    (pad q W w x).degree = W - w := by
  rw [pad, map_add, Finsupp.degree_single]
  linarith

theorem pad_apply {p q : Nat.Primes} (hne : p ≠ q) (W w : ℝ) (x : Ix) :
    pad q W w x p = x p := by simp [pad, hne]

theorem pad_hop (q : Nat.Primes) {W w : ℝ} {x : Ix} (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hW : w + x.degree ≤ W) : Hop W w (pad q W w x) where
  nn := add_nonneg hx (Finsupp.single_nonneg.mpr (by linarith))
  tgt := hw
  sub_degree := by rw [degree_pad]; linarith

theorem pad_add (q : Nat.Primes) (W : ℝ) (x : Ix) {y : Ix}
    {w w' : ℝ} (h : Hop w w' y) :
    pad q W w' (x + y) = pad q W w x + y := by
  rw [pad, pad, map_add,
    show W - (x.degree + y.degree) - w' = W - x.degree - w by linarith [h.sub_degree],
    add_right_comm]

end Ix

end

theorem Avg.finite {S : Arith} {ι : Type} (a : Avg S ι) : Finite ι :=
  Finite.of_equiv a.tree.Path (Equiv.ofBijective a.tree.label a.bijective)

theorem Avg.nonempty {S : Arith} {ι : Type} (a : Avg S ι) : Nonempty ι :=
  Nonempty.map a.tree.label inferInstance

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
