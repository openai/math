module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Mosaic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Matrix

/-!
# Panels and strands

Paper 1 chart end data: an alphabet, a port, a state and scores.
The same data can be used at the lower or upper end, but the actual
scores are reversed at the upper end.

A strand is a 'thin' (at most one nonzero in any row or column) matrix
between panel spaces, with compatible state on its support and size
bounds on entries. In a legal layout this makes it a no-cost restriction.
We will also need sums of a bounded number of strands.

We formulate algebraic bookkeeping on the `Canvas` that remembers just the
probe structure, a binary guard state, and restrictions on objects and arrows
of the port category. In particular we do not yet need to define a connector
price here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

universe u
open scoped Ac
open Measurements

variable {C : Ac.{0}}

structure Canvas (C : Ac.{0}) where
  data : ProbeData.{u}
  guard : State data Bool
  ok : C → Prop
  allows {X Y : C} : Mor X Y → ℝ → Prop
  /-- Coding states to keep panels small. -/
  code : Abc → Type
  unpack (a) : code a ≃ State data a

namespace Canvas

variable (K : Canvas C)

def Free {X Y : C} (e : IsoA X Y) : Prop :=
  K.allows e.hom 0 ∧ K.allows e.inv 0


structure Valid [Tensor C] : Prop where
  guard : Mosaic K.guard K.guard
  unit : K.ok (tUnit C)
  bip_ok {X Y} : K.ok X → K.ok Y → K.ok (bip X Y)
  tensor {X Y} : K.ok X → K.ok Y → K.ok (X ⊗ₒ Y)
  zero {X Y} (hx : K.ok X) (hy : K.ok Y) (c) : K.allows (0 : Mor X Y) c
  id {X} (hx : K.ok X) : K.allows (aid X) 0
  mono {X Y} {f : Mor X Y} {a b} : a ≤ b → K.allows f a → K.allows f b
  seq {X Y Z} (hx : K.ok X) (hy : K.ok Y) (hz : K.ok Z) {f : Mor X Y} {g : Mor Y Z} {a b} :
    K.allows f a → K.allows g b → K.allows (f ≫ₐ g) (a+b)
  mul {X X' Y Y'} (hx : K.ok X) (hx' : K.ok X') (hy : K.ok Y) (hy' : K.ok Y')
      {f : Mor X Y} {g : Mor X' Y'} {a b} :
    K.allows f a → K.allows g b → K.allows (f ⊗ₐ g) (a+b)
  inl {X Y} (hx : K.ok X) (hy : K.ok Y) : K.allows (bip.inl : Mor X (bip X Y)) 0
  inr {X Y} (hx : K.ok X) (hy : K.ok Y) : K.allows (bip.inr : Mor Y (bip X Y)) 0
  fst {X Y} (hx : K.ok X) (hy : K.ok Y) : K.allows (bip.fst : Mor (bip X Y) X) 0
  snd {X Y} (hx : K.ok X) (hy : K.ok Y) : K.allows (bip.snd : Mor (bip X Y) Y) 0
  assoc {X Y Z} (hx : K.ok X) (hy : K.ok Y) (hz : K.ok Z) : K.Free (tAssoc X Y Z)
  braid {X Y} (hx : K.ok X) (hy : K.ok Y) : K.Free (tBraid X Y)
  lunit {X} (hx : K.ok X) : K.Free (tLUnit X)
  runit {X} (hx : K.ok X) : K.Free (tRUnit X)

end Canvas

structure Panel (K : Canvas C) where
  space : Space C
  score : space.abc → ℝ
  encoded : K.code space.abc

namespace Panel

variable {K : Canvas C}

@[instance_reducible] def of (K : Canvas C) (space : Space C) (score : space.abc → ℝ)
    (state : State K.data space.abc) : Panel K :=
  ⟨space, score, (K.unpack _).symm state⟩

def state (X : Panel K) : State K.data X.space.abc := K.unpack _ X.encoded

@[simp] lemma state_of (space : Space C) (score) (state : State K.data space.abc) :
    (of K space score state : Panel K).state = state :=
  (K.unpack _).apply_symm_apply _

structure Good (X : Panel K) : Prop where
  port : K.ok X.space.port
  state : Mosaic K.guard X.state

@[instance_reducible] def shift (X : Panel K) (t : ℝ) : Panel K :=
  { X with score := fun x => X.score x + t }

@[instance_reducible] def sum (X Y : Panel K) : Panel K :=
  of K (X.space.pad Y.space) (Sum.elim X.score Y.score) (Mosaic.paste K.guard X.state Y.state)

variable [Tensor C]

instance : Mul (Panel K) where
  mul X Y :=
    of K (X.space * Y.space) (fun x => X.score x.1 + Y.score x.2)
      (X.state.pull Prod.fst ⊔ Y.state.pull Prod.snd)

instance : One (Panel K) := ⟨of K 1 0 ⊥⟩

variable (X Y : Panel K)

omit [Tensor C] in
@[simp] theorem shift_state (t) : (X.shift t).state = X.state := rfl
omit [Tensor C] in
theorem sum_state : (X.sum Y).state = Mosaic.paste K.guard X.state Y.state :=
  state_of ..
theorem mul_state : (X * Y).state = X.state.pull Prod.fst ⊔ Y.state.pull Prod.snd :=
  state_of ..
theorem one_state : (1 : Panel K).state = ⊥ := state_of ..

omit [Tensor C] in
theorem shift_space (t) : (X.shift t).space = X.space := rfl
omit [Tensor C] in
theorem sum_space : (X.sum Y).space = X.space.pad Y.space := rfl
theorem mul_space : (X * Y).space = X.space * Y.space := rfl
theorem one_space : (1 : Panel K).space = 1 := rfl

variable {X Y : Panel K}

omit [Tensor C] in
theorem Good.shift (hx : X.Good) (t) : (X.shift t).Good := ⟨hx.port, hx.state⟩

theorem Good.sum (hx : X.Good) (hy : Y.Good) (h : K.Valid) : (X.sum Y).Good :=
  ⟨h.bip_ok hx.port hy.port, (sum_state ..).symm ▸ Mosaic.mosaic_paste h.guard hx.state hy.state⟩

theorem Good.mul (hx : X.Good) (hy : Y.Good) (h : K.Valid) : (X * Y).Good :=
  ⟨h.tensor hx.port hy.port, (mul_state X Y).symm ▸ (hx.state.pull _).sup (hy.state.pull _)⟩

theorem Good.one (h : K.Valid) : (1 : Panel K).Good :=
  ⟨h.unit, (one_state (K := K)).symm ▸ Mosaic.bot⟩

end Panel

/-- Thin compatible restriction between panels. -/
structure Strand {K : Canvas C} (X Y : Panel K) (f : Mat X.space Y.space) : Prop where
  row {x y y'} : f x y ≠ 0 → f x y' ≠ 0 → y = y'
  col {x x' y} : f x y ≠ 0 → f x' y ≠ 0 → x = x'
  cost (x y) : K.allows (f x y) (Y.score y - X.score x)
  state {I : Type} [Finite I] (l : I → X.space.abc) (r : I → Y.space.abc) :
    (∀ i, f (l i) (r i) ≠ 0) → X.state.pull l = Y.state.pull r

/-- Sum of `n` strands. -/
def Weave {K : Canvas C} (X Y : Panel K) (f : Mat X.space Y.space) (n : ℕ) : Prop :=
  ∃ g : Fin n → Mat X.space Y.space, (∀ i, Strand X Y (g i)) ∧ f = ∑ i, g i

/-- Raw connector (both ends). Scores in the upper panel will be negated in pricing. -/
structure Block (K : Canvas C) where
  lower : Panel K
  upper : Panel K
  matrix : Mat lower.space upper.space

namespace Block

variable {K : Canvas C}

structure Good (x : Block K) : Prop where
  lower : x.lower.Good
  upper : x.upper.Good

instance : Add (Block K) :=
  ⟨fun x y => ⟨x.lower.sum y.lower, x.upper.sum y.upper, x.matrix.pad y.matrix⟩⟩

variable [Tensor C]

instance : Mul (Block K) :=
  ⟨fun x y => ⟨x.lower * y.lower, x.upper * y.upper, x.matrix ⊗ₛ y.matrix⟩⟩

lemma Good.add {x y : Block K} (hx : x.Good) (hy : y.Good) (h : K.Valid) : (x+y).Good :=
  ⟨hx.lower.sum hy.lower h, hx.upper.sum hy.upper h⟩

lemma Good.mul {x y : Block K} (hx : x.Good) (hy : y.Good) (h : K.Valid) : (x*y).Good :=
  ⟨hx.lower.mul hy.lower h, hx.upper.mul hy.upper h⟩

end Block
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

/-!
## Paired chart presentations

A lower panel fans out to the space under measurement. An upper panel collects
values instead. We consider *pairs* because of the partner requirement for the
two sides of the seam, and to unify their algebraic moves.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Measurements

variable {C : Ac.{0}}

structure Patch (K : Canvas C) (A : Space C) where
  lower : Panel K
  upper : Panel K
  fan : Mat lower.space A
  collect : Mat A upper.space

namespace Patch

variable {K : Canvas C} {A B D : Space C}

structure Good (x : Patch K A) : Prop where
  lower : x.lower.Good
  upper : x.upper.Good

@[instance_reducible] def connect (x : Patch K A) (f : Mat A B) (y : Patch K B) : Block K :=
  ⟨x.lower, y.upper, x.fan ≫ₛ f ≫ₛ y.collect⟩

lemma Good.connect {x : Patch K A} {y : Patch K B} (hx : x.Good) (hy : y.Good) (f : Mat A B) :
    (x.connect f y).Good :=
  ⟨hx.lower, hy.upper⟩

/-- Lower-panel square lifts `f` to a weave, yielding a move for precomposition.
Upper-panel square similarly yields one for postcomposition. -/
structure Move (x : Patch K A) (f : Mat A B) (y : Patch K B) (n : ℕ) : Prop where
  lower : ∃ g, Weave x.lower y.lower g n ∧ x.fan ≫ₛ f = g ≫ₛ y.fan
  upper : ∃ h, Weave x.upper y.upper h n ∧ f ≫ₛ y.collect = x.collect ≫ₛ h

/-- A state used at both ends with the same price correction. -/
@[instance_reducible] def paired (K : Canvas C) (A : Space C)
    (s : State K.data A.abc) (c : A.abc → ℝ) : Patch K A :=
  ⟨.of K A c s, .of K A (-c) s, .id A, .id A⟩

lemma paired_good (h : K.ok A.port) {s : State K.data A.abc} (hs : Mosaic K.guard s)
    (c : A.abc → ℝ) :
    (paired K A s c).Good := by
  refine ⟨⟨h, ?_⟩, ⟨h, ?_⟩⟩ <;> simpa [paired]

@[instance_reducible] def origin (K : Canvas C) (A : Space C) : Patch K A :=
  ⟨.of K A 0 ⊥, .of K A 0 ⊥, .id A, .id A⟩

lemma origin_good (h : K.ok A.port) : (origin K A).Good := by
  refine ⟨⟨h, ?_⟩, ⟨h, ?_⟩⟩ <;> simp [origin, Mosaic.bot]

@[instance_reducible] def act (x : Patch K A) (f : Mat A B) (g : Mat B A) : Patch K B :=
  ⟨x.lower, x.upper, x.fan ≫ₛ f, g ≫ₛ x.collect⟩

@[instance_reducible] def shift (x : Patch K A) (s : ℝ) : Patch K A :=
  ⟨x.lower.shift s, x.upper.shift s, x.fan, x.collect⟩

/-- Sum with supplied space injections and projections. -/
@[instance_reducible] def sum (x : Patch K A) (y : Patch K B)
    (l : Mat A D) (r : Mat B D) (a : Mat D A) (b : Mat D B) : Patch K D :=
  ⟨x.lower.sum y.lower, x.upper.sum y.upper,
    Mat.fst ≫ₛ x.fan ≫ₛ l + Mat.snd ≫ₛ y.fan ≫ₛ r,
    a ≫ₛ x.collect ≫ₛ Mat.inl + b ≫ₛ y.collect ≫ₛ Mat.inr⟩

@[instance_reducible] def tensor [Tensor C] (x : Patch K A) (y : Patch K B) :
    Patch K (A * B) :=
  ⟨x.lower * y.lower, x.upper * y.upper, x.fan ⊗ₛ y.fan, x.collect ⊗ₛ y.collect⟩

variable {x : Patch K A} {y : Patch K B}

lemma Good.act (hx : x.Good) (f : Mat A B) (g) : (x.act f g).Good := ⟨hx.lower, hx.upper⟩

lemma Good.shift (hx : x.Good) (s) : (x.shift s).Good := ⟨hx.lower.shift s, hx.upper.shift s⟩

variable [Tensor C]

lemma Good.sum (hx : x.Good) (hy : y.Good) (h : K.Valid) (l : Mat A D) (r a b) :
    (x.sum y l r a b).Good :=
  ⟨hx.lower.sum hy.lower h, hx.upper.sum hy.upper h⟩

lemma Good.tensor (hx : x.Good) (hy : y.Good) (h : K.Valid) : (x.tensor y).Good :=
  ⟨hx.lower.mul hy.lower h, hx.upper.mul hy.upper h⟩

end Patch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
