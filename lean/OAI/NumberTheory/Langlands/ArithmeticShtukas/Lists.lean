module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep

/-!
# The two lists of modifications

Data required of the lists and their indexing types; see Paper 5, especially `prop:prefix`. Construction elsewhere.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

/-- A rank one species; positive iff `down = true`. -/
@[ext]
structure Letter (Emb : Type) where
  factor : Emb
  down : Bool
deriving DecidableEq

variable {n : ℕ} {Emb : Type}

namespace Letter

/-- Interpret a letter as a rank one step. -/
def toStep (n : ℕ) [NeZero n] (a : Letter Emb) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n Emb :=
  ⟨a.factor, a.down, 1, Nat.one_pos, Nat.pos_of_ne_zero (NeZero.ne n)⟩

/-- Change sign. -/
def rev (a : Letter Emb) : Letter Emb :=
  ⟨a.factor, !a.down⟩

/-- Relabel factors. -/
def map {Emb' : Type} (f : Emb → Emb') (a : Letter Emb) : Letter Emb' :=
  ⟨f a.factor, a.down⟩

/-- The low pair `w wᵛ`. -/
def pair (w : List (Letter Emb)) : List (Letter Emb) :=
  w ++ w.reverse.map rev

variable (a : Letter Emb) {Emb' : Type} (f : Emb → Emb')

@[simp] lemma rev_factor : a.rev.factor = a.factor := rfl
@[simp] lemma rev_down : a.rev.down = !a.down := rfl
@[simp] lemma rev_rev : a.rev.rev = a := by ext <;> simp

@[simp] lemma map_factor : (a.map f).factor = f a.factor := rfl
@[simp] lemma map_down : (a.map f).down = a.down := rfl

variable (n) [NeZero n]

@[simp] lemma toStep_factor : (a.toStep n).factor = a.factor := rfl
@[simp] lemma toStep_down : (a.toStep n).down = a.down := rfl
@[simp] lemma toStep_rank : (a.toStep n).rank = 1 := rfl

end Letter

/-- Requirement (2) of the prefix proposition: deleting `a` and inserting a translate
permits a new cut restoring the multiplicities. We require this for every permutation. -/
def HasPrefixCuts (w : List (Letter Emb)) : Prop :=
  ∀ (θ : Equiv.Perm Emb) (a : Letter Emb) (k : ℤ)
    (u v u' v' : List (Letter Emb)),
    w = u ++ [a] ++ v → u ++ v = u' ++ v' →
    ∃ s t, u' ++ [a.map (θ ^ k : Equiv.Perm Emb)] ++ v' = s ++ t ∧
      (t ++ s.map (Letter.map θ.symm)).Perm w

/-- Data of low and high lists for the determinant construction. -/
structure Lists (n : ℕ) (Emb : Type) where
  /-- Number of high pairs per embedding. -/
  L : ℕ
  /-- High list: concatenate determinant blocks. -/
  blocks : List (Letter Emb)
  /-- Low list: concatenate outward/return pairs. -/
  outbounds : List (List (Letter Emb))
  L_pos : 0 < L
  even : Even (n * L)
  count_blocks [DecidableEq Emb] : ∀ a, blocks.count a = L
  count_out [DecidableEq Emb] : ∀ a, outbounds.flatten.count a = n * L / 2
  nodup : ∀ w ∈ outbounds, (w.map Letter.factor).Nodup
  cuts : HasPrefixCuts (outbounds.flatMap Letter.pair)

namespace Lists

variable (d : Lists n Emb)

/-- High list. -/
def high : List (Letter Emb) := d.blocks.flatMap (List.replicate n)

/-- Low list. -/
def low : List (Letter Emb) := d.outbounds.flatMap Letter.pair

/-- High block indices, in order. -/
abbrev Block := Fin d.blocks.length

/-- Number of high legs. -/
abbrev N := d.blocks.length * n

/-- High leg indices, in order. -/
abbrev High := Fin d.N

/-- Low leg indices, in order. -/
abbrev Low := Fin d.low.length

/-- All leg indices (before auxiliaries). -/
abbrev Leg := d.Low ⊕ d.High

/-- Block/leg indexing. -/
def pos : d.Block × Fin n ≃ d.High := finProdFinEquiv

/-- Requested species of a high leg. -/
def highLetter (i : d.High) : Letter Emb := d.blocks.get (d.pos.symm i).1

/-- Requested species. -/
def letter : d.Leg → Letter Emb := Sum.elim d.low.get d.highLetter

/-- Natural order of legs. -/
def order : List d.Leg := List.ofFn Sum.inl ++ List.ofFn Sum.inr

@[simp] lemma highLetter_pos (b : d.Block) (i : Fin n) :
    d.highLetter (d.pos (b, i)) = d.blocks.get b := by
  rw [highLetter, Equiv.symm_apply_apply]

@[simp] lemma letter_inl (i : d.Low) : d.letter (.inl i) = d.low.get i := rfl
@[simp] lemma letter_inr (i : d.High) : d.letter (.inr i) = d.highLetter i := rfl

end Lists

/-- Existence (`prop:prefix`). -/
def ListsExist : Prop :=
  ∀ (n : ℕ) [NeZero n] (Emb : Type) [Finite Emb],
    ∃ L₀, ∀ L ≥ L₀, Even (n * L) → ∃ d : Lists n Emb, d.L = L

end OAI.NumberTheory.Langlands.ArithmeticShtukas
