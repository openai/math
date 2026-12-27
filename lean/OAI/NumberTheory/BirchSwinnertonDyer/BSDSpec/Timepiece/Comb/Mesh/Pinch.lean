module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Array
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Tools

/-!
# Finite pinch of triangular operators
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb.Mesh

section
variable {R : Type*} [Ring R] {p q x y : R}

@[expose] def Triangular (p x : R) : Prop := (1 - p) * (x * p) = 0

@[expose] def tap (p x : R) := x*p + (1-p)*x

lemma tap_fixed (h : Commute p x) : tap p x = x := by
  rw [tap, ← h.eq, ← add_mul, add_sub_cancel, one_mul]

lemma tap_comm (h : Commute p q) (x : R) :
    tap p (tap q x) = tap q (tap p x) := by
  simp only [tap, mul_add, add_mul, mul_assoc]
  rw [h.eq, ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)).left_comm]
  abel

lemma Triangular.hi (h : Triangular p x) : p * (x * p) = x * p := by
  rwa [Triangular, sub_mul, one_mul, sub_eq_zero, eq_comm] at h

lemma Triangular.lo (h : Triangular p x) : ((1-p) * x) * (1-p) = (1-p) * x := by
  rw [mul_sub, mul_one, mul_assoc, h, sub_zero]

lemma Triangular.tap_left (h : Triangular p x) (hp : p*p=p) : p * tap p x = x*p := by
  rw [tap, mul_add, h.hi, ← mul_assoc p, mul_sub, mul_one, hp, sub_self, zero_mul, add_zero]

lemma Triangular.tap_commute (h : Triangular p x) (hp : p*p=p) : Commute p (tap p x) := by
  rw [Commute, SemiconjBy, h.tap_left hp, tap, add_mul, mul_assoc, hp, mul_assoc, h, add_zero]

lemma Triangular.tap_low (h : Triangular p x) (hp : p*p=p) : (1-p) * tap p x = (1-p)*x := by
  rw [sub_mul, one_mul, h.tap_left hp, tap, add_sub_cancel_left]

lemma tap_mul (hp : p*p=p) (hx : Triangular p x) (hy : Triangular p y) :
    tap p (x*y) = tap p x * tap p y := by
  symm
  rw [tap, add_mul, mul_assoc, hy.tap_left hp, ← mul_assoc, ← hx.lo,
    mul_assoc _ (1-p), hy.tap_low hp, ← mul_assoc ((1-p)*x), hx.lo, mul_assoc (1-p)]
  rfl

lemma Triangular.tap_other (hx : Triangular q x) (h : Commute p q) : Triangular q (tap p x) := by
  have hc : Commute (1-q) (1-p) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h.symm)
  rw [Triangular, tap, add_mul, mul_add, h.right_comm, ← mul_assoc, hx, zero_mul, zero_add,
    mul_assoc (1-p), hc.left_comm, hx, mul_zero]

end

open scoped Classical

variable {A : Type*} [Ring A] {I : Type}

abbrev Key := Bool × ℝ

structure Keys (I : Type) (A : Type*) [Ring A] where
  cut : Key → LM I A
  diag a : (cut a).Diagonal
  idem a : cut a * cut a = cut a
  comm a b : Commute (cut a) (cut b)

namespace Keys

variable (k : Keys I A)

@[expose] def Up (x : LM I A) : Prop := ∀ a, Triangular (k.cut a) x

def pinch : List Key → LM I A → LM I A
  | [], x => x
  | a :: l, x => tap (k.cut a) (pinch l x)

lemma nil (x) : k.pinch [] x = x := by rfl

lemma cons (a l x) : k.pinch (a :: l) x = tap (k.cut a) (k.pinch l x) := by rfl

lemma tri {p x} (h : Triangular p x) (c : ∀ a, Commute (k.cut a) p) (l) :
    Triangular p (k.pinch l x) := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact ih.tap_other (c a)

lemma up {x} (h : k.Up x) (l) : k.Up (k.pinch l x) :=
  fun a => k.tri (h a) (fun b => k.comm b a) l

lemma pinch_mul {x y} (hx : k.Up x) (hy : k.Up y) (l) :
    k.pinch l (x*y) = k.pinch l x * k.pinch l y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cons, ih, tap_mul (k.idem _) (k.up hx l a) (k.up hy l a)]
    rfl

lemma commute_of_mem {x} (h : k.Up x) {a l} (ha : a ∈ l) :
    Commute (k.cut a) (k.pinch l x) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (k.up h l a).tap_commute (k.idem a)
    · rw [cons, tap]
      exact ((ih ha).mul_right (k.comm a b)).add_right
        (((Commute.one_right _).sub_right (k.comm a b)).mul_right (ih ha))

lemma pinch_tap {p} (h : ∀ a, Commute (k.cut a) p) (l x) :
    k.pinch l (tap p x) = tap p (k.pinch l x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons, ih, tap_comm (h a)]; rfl

lemma pinch_add (l x y) :
    k.pinch l (x+y) = k.pinch l x + k.pinch l y := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cons, ih, tap, mul_add, add_mul]; abel

lemma pinch_fixed {x} (h : ∀ a, Commute (k.cut a) x) (l) :
    k.pinch l x = x := by
  induction l with
  | nil => rfl
  | cons a _ ih => rw [cons, ih, tap_fixed (h a)]

end Keys

lemma tri_entry {p x : LM I A} (d : p.Diagonal) (h : Triangular p x) (i j) :
    (1 - p.entry i i) * (x.entry i j * p.entry j j) = 0 := by
  have e := congrArg (fun z : LM I A => z.entry i j) h.hi
  rw [sub_mul, one_mul, sub_eq_zero]
  simp only [d.mul_entry, d.entry_mul] at e
  exact e.symm

lemma tap_entry {p : LM I A} (d : p.Diagonal) (x : LM I A) (i j) :
    (tap p x).entry i j =
      x.entry i j * p.entry j j + (1 - p.entry i i) * x.entry i j := by
  simp [tap, sub_mul, d.mul_entry, d.entry_mul]

namespace Keys

variable (k : Keys I A)

lemma entry_zero {x i j} (h : x.entry i j = 0) (l) :
    (k.pinch l x).entry i j = 0 := by
  induction l with
  | nil => exact h
  | cons a l ih => simp [cons, tap_entry (k.diag a), ih]

abbrev Level := List Key

private lemma pack_proper (x : LM I A) : Proper
    (fun i j => (fun l : Level => (k.pinch l x).entry i j) ≠ 0) :=
  x.proper.mono fun _ _ ne hz => ne (funext (k.entry_zero hz))

def pack (x : LM I A) : LM I (Level → A) :=
  (k.pack_proper x).matrix

lemma pack_entry (x i j l) : (k.pack x).entry i j l = (k.pinch l x).entry i j := by rfl

private def atLevel (l : Level) : LM I (Level → A) →+* LM I A :=
  LM.mapRing (Pi.evalRingHom _ l)

private lemma entry_atLevel (l) (z : LM I (Level → A)) (i j) :
    (atLevel l z).entry i j = z.entry i j l := by rfl

private lemma atLevel_ext {x y : LM I (Level → A)}
    (h : ∀ l, atLevel l x = atLevel l y) : x = y := by
  ext i j l
  rw [← entry_atLevel, ← entry_atLevel, h]

private lemma atLevel_pack (l x) :
    atLevel l (k.pack x) = k.pinch l x := by ext; rfl

variable {B : Type*} [Ring B] (L : (Level → A) →+* B)

@[expose] def param : A →+* B := L.comp (Pi.constRingHom _ _)

def grade (x : LM I A) : LM I B := LM.mapRing L (k.pack x)

lemma entry_grade (x i j) :
    (k.grade L x).entry i j = L (fun l => (k.pinch l x).entry i j) := by rfl

lemma grade_fixed {x} (h : ∀ a, Commute (k.cut a) x) :
    k.grade L x = LM.mapRing (param L) x := by
  ext
  simp only [entry_grade, k.pinch_fixed h, LM.entry_mapRing]
  rfl

lemma grade_add (x y) :
    k.grade L (x+y) = k.grade L x + k.grade L y := by
  unfold grade
  rw [← map_add]
  congr 1
  apply atLevel_ext
  simp only [atLevel_pack, map_add, pinch_add, implies_true]

lemma grade_mul {x y} (hx : k.Up x) (hy : k.Up y) :
    k.grade L (x*y) = k.grade L x * k.grade L y := by
  unfold grade
  rw [← map_mul]
  congr 1
  apply atLevel_ext
  simp only [atLevel_pack, map_mul, k.pinch_mul hx hy, implies_true]

lemma grade_zero : k.grade L 0 = 0 := by
  rw [grade_fixed _ _ (fun _ => Commute.zero_right _), map_zero]

lemma grade_one : k.grade L 1 = 1 := by
  rw [grade_fixed _ _ (fun _ => Commute.one_right _), map_one]

lemma grade_neg (x) : k.grade L (-x) = -k.grade L x :=
  eq_neg_of_add_eq_zero_left (by rw [← grade_add, neg_add_cancel, grade_zero])

private lemma param_lm (p : LM I A) :
    LM.mapRing (param L) p = LM.mapRing L (LM.mapRing (Pi.constRingHom _ _) p) := by ext; rfl

private lemma atLevel_const (p : LM I A) (l) :
    atLevel l (LM.mapRing (Pi.constRingHom _ _) p) = p := by ext; rfl

lemma grade_tap {p} (c : ∀ a, Commute (k.cut a) p) (x) :
    k.grade L (tap p x) = tap (LM.mapRing (param L) p) (k.grade L x) := by
  rw [grade, grade, param_lm]
  conv_rhs => unfold tap
  rw [← map_one (LM.mapRing L (I := I)), ← map_sub, ← map_mul, ← map_mul, ← map_add]
  congr 1
  refine atLevel_ext fun l => ?_
  rw [map_add, map_mul, map_mul, map_sub, map_one, atLevel_pack, atLevel_pack,
    atLevel_const, pinch_tap _ c]; rfl

lemma grade_commute
    (sat : ∀ a (x y : Level → A), (∀ l, a ∈ l → x l = y l) → L x = L y)
    {x} (h : k.Up x) (a) :
    Commute (LM.mapRing (param L) (k.cut a)) (k.grade L x) := by
  rw [Commute, SemiconjBy, param_lm, grade, ← map_mul, ← map_mul]
  ext i j
  rw [LM.entry_mapRing, LM.entry_mapRing]
  refine sat a _ _ (fun l hl => ?_)
  rw [← entry_atLevel, ← entry_atLevel, map_mul, map_mul, atLevel_const, atLevel_pack,
    (k.commute_of_mem h hl).eq]

lemma grade_pinch (f : Keys I A)
    (c : ∀ a b, Commute (k.cut a) (f.cut b)) {x}
    (h : ∀ b, Commute (LM.mapRing (param L) (f.cut b)) (k.grade L x)) (l) :
    k.grade L (f.pinch l x) = k.grade L x := by
  induction l with
  | nil => rfl
  | cons a _ ih => rw [cons, grade_tap _ _ (fun b => c b a), ih, tap_fixed (h a)]

end Keys

end BSDSpec.Timepiece.Comb.Mesh

/-!
# Rectangular tests through grading
-/

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Filter Topology
open scoped Classical
variable {C D : Type*} [Category* C] [Abelian C] [Length C]
  [Category* D] [Abelian D] [Length D]
  {X : C} {Y : D} {I : Type}
open Keys

/-- Rank-continuous ultrapower of the cell object, indexed by finite meshes. -/
structure Loupe (X : C) (Y : D) where
  u : Ultrafilter Level
  lim : (Level → End X) →+* End Y
  len_eq : len Y = len X
  sat : ∀ a (x y : Level → End X), (∀ l, a ∈ l → x l = y l) → lim x = lim y
  rank (x : Level → End X) :
    Tendsto (fun l => rk (x l).asHom) u (𝓝 (rk (lim x).asHom))
  matrix {R S : Type} [Finite R] [Finite S]
    (x : Level → Matrix R S (End X)) (y : Matrix R S (End Y)) :
    (∀ r s, y r s = lim (fun l => x l r s)) →
    Tendsto (fun l => matrixRank len (x l)) u (𝓝 (matrixRank len y))

lemma Loupe.rank_param (g : Loupe X Y) (x : End X) :
    rk (param g.lim x).asHom = rk x.asHom :=
  tendsto_nhds_unique (g.rank (fun _ => x)) tendsto_const_nhds

/-- Any (heterogeneous) rectangular finite matrix of entries. -/
structure Stencil (I α R S : Type) where
  row : R → Cell I
  col : S → Cell I
  label : R → S → α

namespace Stencil

variable {α R S : Type} [Finite R] [Finite S] (s : Stencil I α R S)

@[expose] def test (x : α → LM I (End X)) : Matrix R S (End X) :=
  Matrix.of fun r t => (x (s.label r t)).entry (s.row r) (s.col t)

@[expose] def rank (x : α → LM I (End X)) := matrixRank len (s.test x)

variable (g : Loupe X Y) (k : Keys I (End X)) {x : α → LM I (End X)}

lemma pinch_le (h : ∀ i, k.Up (x i)) (l) :
    s.rank (k.pinch l ∘ x) ≤ s.rank x := by
  induction l with
  | nil =>
    simp [Function.comp_def, Keys.nil]
  | cons a l ih =>
    let p i := (k.cut a).entry i i
    refine le_trans (pinch_rank _ _ (p ∘ s.col) (p ∘ s.row) ?_ ?_) ih
    · intro r t; simp [test, p, Keys.cons, tap_entry (k.diag _)]
    · intro r t; exact tri_entry (k.diag _) (k.up (h _) _ a) _ _

lemma limit (x : α → LM I (End X)) :
    Tendsto (fun l => s.rank (k.pinch l ∘ x)) g.u (𝓝 (s.rank (k.grade g.lim ∘ x))) :=
  g.matrix _ _ (fun _ _ => k.entry_grade ..)

lemma grade_le (h : ∀ i, k.Up (x i)) :
    s.rank (k.grade g.lim ∘ x) ≤ s.rank x :=
  le_of_tendsto' (s.limit ..) (s.pinch_le k h)

end Stencil

namespace Keys

/-- Fixed by the other grading. -/
@[expose] def Fixed (k : Keys I (End X)) (g : Loupe X Y) (f : Keys I (End X))
    (x : LM I (End X)) : Prop :=
  k.Up x ∧ ∀ b, Commute (LM.mapRing (param g.lim) (f.cut b)) (k.grade g.lim x)

@[expose] def Match (k : Keys I (End X)) (g : Loupe X Y) (f : Keys I (End X))
    (x : LM I (End X)) : Prop :=
  k.Fixed g f x ∧ f.Fixed g k x

end Keys

namespace Stencil

variable {α R S : Type} [Finite R] [Finite S] (s : Stencil I α R S)
    {g : Loupe X Y} {k f : Keys I (End X)} {x : α → LM I (End X)}

/-- The comparison. Only the first family needs upper triangularity. -/
lemma compare (c : ∀ a b, Commute (k.cut a) (f.cut b))
    (h : ∀ i, k.Fixed g f (x i)) :
    s.rank (k.grade g.lim ∘ x) ≤ s.rank (f.grade g.lim ∘ x) := by
  apply ge_of_tendsto' (s.limit ..)
  intro l
  have e : k.grade g.lim ∘ (f.pinch l ∘ x) = k.grade g.lim ∘ x :=
    funext fun i => k.grade_pinch _ f c (h i).2 l
  rw [← e]
  refine s.grade_le _ _ (fun i a => ?_)
  exact f.tri ((h i).1 a) (fun b => (c a b).symm) l

lemma rank_eq (c : ∀ a b, Commute (k.cut a) (f.cut b))
    (h : ∀ i, k.Match g f (x i)) :
    s.rank (k.grade g.lim ∘ x) = s.rank (f.grade g.lim ∘ x) :=
  le_antisymm (s.compare c (fun i => (h i).1))
    (s.compare (fun b a => (c a b).symm) (fun i => (h i).2))

end Stencil

attribute [local instance] Abelian.hasFiniteBiproducts

lemma zero_rank {R S : Type} [Finite R] [Finite S] (x : Matrix R S (End X)) :
    matrixRank len x = 0 ↔ ∀ r s, x r s = 0 := by
  rw [← block_rank, rk_eq_zero]
  constructor
  · intro h r s
    have e : biproduct.ι _ s ≫ block x ≫ biproduct.π _ r = 0 := by simp [h]
    simp [block] at e
    exact e
  · intro h; ext; simp [block, h]

namespace Keys

lemma grade_zero_iff {g : Loupe X Y} {k f : Keys I (End X)} {x : LM I (End X)}
    (c : ∀ a b, Commute (k.cut a) (f.cut b)) (h : k.Match g f x) :
    k.grade g.lim x = 0 ↔ f.grade g.lim x = 0 := by
  have z (y : LM I (End Y)) : y = 0 ↔ ∀ i j, y.entry i j = 0 := by
    constructor
    · rintro rfl; simp
    · intro hz; ext; simp [hz]
  rw [z, z]
  refine forall₂_congr fun i j => ?_
  let s : Stencil I Unit Unit Unit := ⟨fun _ => i, fun _ => j, fun _ _ => ()⟩
  have h' := Iff.of_eq (congrArg (· = 0) (s.rank_eq c (x := fun _ => x) (fun _ => h)))
  simpa [Stencil.rank, zero_rank, Stencil.test, s] using h'

end Keys

end BSDSpec.Timepiece.Comb.Mesh

end OAI.NumberTheory.BirchSwinnertonDyer
