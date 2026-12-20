module

public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

abbrev M₂ (k : Type*) := Matrix Bool Bool k

section Block

variable {R : Type*}

/-- Two-by-two (`false` first). -/
def bmat (a b c d : R) : M₂ R :=
  Matrix.of fun s t => cond s (cond t d c) (cond t b a)

variable [Ring R]

theorem bmat_mul (a b c d e f g h : R) :
    bmat a b c d * bmat e f g h =
    bmat (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext (_|_) (_|_) <;> simp [Matrix.mul_apply, bmat, add_comm]

theorem bmat_add (a b c d e f g h : R) :
    bmat a b c d + bmat e f g h = bmat (a+e) (b+f) (c+g) (d+h) := by
  ext (_|_) (_|_) <;> rfl

theorem bmat_neg (a b c d : R) :
    -bmat a b c d = bmat (-a) (-b) (-c) (-d) := by
  ext (_|_) (_|_) <;> rfl

theorem zero_bmat : (0 : M₂ R) = bmat 0 0 0 0 := by
  ext (_|_) (_|_) <;> rfl

theorem one_bmat : (1 : M₂ R) = bmat 1 0 0 1 := by
  ext (_|_) (_|_) <;> simp [bmat]

theorem bmat_upper_unit (c : R) : IsUnit (bmat 1 c 0 1) := by
  refine isUnit_iff_exists.mpr ⟨bmat 1 (-c) 0 1, ?_, ?_⟩ <;> rw [bmat_mul, one_bmat] <;> simp

def inLeft (P : M₂ R) : M₂ (M₂ R) := bmat P 0 0 P

def inRight (P : M₂ R) : M₂ (M₂ R) := Matrix.of fun s t => bmat (P s t) 0 0 (P s t)

theorem inRight_bmat (a b c d : R) :
    inRight (bmat a b c d) =
    bmat (bmat a 0 0 a) (bmat b 0 0 b) (bmat c 0 0 c) (bmat d 0 0 d) := by
  apply Matrix.ext
  rintro (_|_) (_|_) <;> rfl

def parity : M₂ (M₂ R) := bmat 1 0 0 (bmat 1 0 0 (-1))

/-- Useful even when the involution property holds only on a good locus. -/
def switch (T : M₂ R) : M₂ (M₂ R) :=
  bmat 1 T 0 1 * bmat 1 0 (-T) 1 * bmat 1 T 0 1 * bmat 0 (-1) 1 0

theorem switch_of_involution (T : M₂ R) (h : T * T = 1) :
    switch T = inLeft T := by
  simp [switch, bmat_mul, h, inLeft]

end Block

variable {k L R : Type*} [Field k]

/-- Finite sums of functions separated in the variables. -/
inductive Separated : (L → R → k) → Prop where
  | prod (a : L → k) (b : R → k) : Separated fun l r => a l * b r
  | add {f g} : Separated f → Separated g → Separated fun l r => f l r + g l r

namespace Separated

theorem left (a : L → k) : Separated fun l (_ : R) => a l := by
  simpa using prod a (fun _ : R => 1)

theorem right (b : R → k) : Separated fun (_ : L) r => b r := by
  simpa using prod (fun _ : L => 1) b

variable {f g : L → R → k}

theorem mul (hf : Separated f) (hg : Separated g) :
    Separated fun l r => f l r * g l r := by
  induction hf with
  | prod a b =>
    induction hg with
    | prod c d =>
      convert prod (fun l => a l * c l) (fun r => b r * d r) using 2
      exact funext fun _ => mul_mul_mul_comm ..
    | add _ _ ha hb =>
      simpa only [mul_add] using ha.add hb
  | add _ _ ha hb =>
    simpa only [add_mul] using ha.add hb

theorem neg (hf : Separated f) : Separated fun l r => -f l r := by
  simpa using (left (fun _ => -1)).mul hf

theorem sub (hf : Separated f) (hg : Separated g) :
    Separated fun l r => f l r - g l r := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Separated

/-- Products from the three specified families. -/
inductive Generated : (L → R → M₂ (M₂ k)) → Prop where
  | left (a : L → M₂ k) (h : ∀ l, IsUnit (a l)) :
      Generated fun l (_ : R) => inLeft (a l)
  | right (b : R → M₂ k) (h : ∀ r, IsUnit (b r)) :
      Generated fun (_ : L) r => inRight (b r)
  | sign : Generated fun (_ : L) (_ : R) => parity
  | mul {f g} : Generated f → Generated g → Generated fun l r => f l r * g l r

namespace Generated

private theorem congr {f g : L → R → M₂ (M₂ k)} (h : Generated f)
    (e : ∀ l r, f l r = g l r) : Generated g := (funext fun l => funext (e l)) ▸ h

/-- Can act on upper-right block by `T`. -/
private abbrev Up (T : L → R → M₂ k) : Prop :=
  Generated (fun l r => bmat 1 (T l r) 0 1)

variable {T U : L → R → M₂ k}

private theorem Up.congr (h : Up T) (e : ∀ l r, T l r = U l r) : Up U :=
  (funext fun l => funext (e l)) ▸ h

private theorem Up.add (h : Up T) (g : Up U) : Up fun l r => T l r + U l r :=
  (h.mul g).congr fun l r => by simp [bmat_mul, add_comm]

private theorem upScalar (b : R → k) :
    Up fun (_ : L) r => bmat (b r) 0 0 (b r) :=
  (right (fun r => bmat 1 (b r) 0 1) fun _ => bmat_upper_unit _).congr fun _ r => by
    rw [inRight_bmat, one_bmat (R := k), zero_bmat (R := k)]

private theorem Up.swap (h : Up T) : Up fun l r =>
    bmat 0 1 1 0 * T l r * bmat 0 1 1 0 := by
  let X : M₂ k := bmat 0 1 1 0
  have hX : X * X = 1 := by simp [X, bmat_mul, one_bmat]
  have g : Generated fun (_ : L) (_ : R) => inLeft X :=
    left _ fun _ => isUnit_iff_exists.mpr ⟨_, hX, hX⟩
  exact ((g.mul h).mul g).congr fun l r => by simp [inLeft, bmat_mul, hX, X]

variable [CharZero k]

private theorem ctrl (a : L → k) :
    Generated fun l (_ : R) => bmat (bmat 1 (a l) 0 1) 0 0 1 := by
  have g := left (R := R) (fun l => bmat 1 (a l / 2) 0 1) fun _ => bmat_upper_unit _
  refine (((g.mul sign).mul g).mul sign).congr fun l r => ?_
  simp [inLeft, parity, bmat_mul, one_bmat]

private theorem Up.transvect (h : Up T) (a : L → k) :
    Up fun l r => bmat 1 (a l) 0 1 * T l r :=
  (((ctrl a).mul h).mul (ctrl fun l => -a l)).congr fun l r => by
    simp [bmat_mul, ← one_bmat]

variable {f : L → R → k}

private theorem up01 (h : Separated f) :
    Up fun l r => bmat 0 (f l r) 0 0 := by
  induction h with
  | prod a b =>
    exact (((upScalar b).transvect a).add (upScalar fun r => -b r)).congr fun l r => by
      simp [bmat_mul, bmat_add]
  | add _ _ hf hg =>
    exact (hf.add hg).congr fun l r => by simp [bmat_add]

private theorem up10 (h : Separated f) :
    Up fun l r => bmat 0 0 (f l r) 0 :=
  (up01 h).swap.congr fun l r => by simp [bmat_mul]

private theorem up00 (h : Separated f) :
    Up fun l r => bmat (f l r) 0 0 0 :=
  (((up10 h).transvect fun _ => 1).add (up10 h.neg)).congr fun l r => by
    simp [bmat_mul, bmat_add]

private theorem up (h : ∀ i j, Separated fun l r => T l r i j) : Up T :=
  ((((up00 (h false false)).add (up01 (h false true))).add (up10 (h true false))).add
    (up00 (h true true)).swap).congr fun l r => by
      simp [bmat_mul, bmat_add]
      ext (_|_) (_|_) <;> rfl

theorem switch_mem (h : ∀ i j, Separated fun l r => T l r i j) :
    Generated fun l r => switch (T l r) := by
  -- Signed swap and inverse.
  have e : bmat 0 (-1) 1 0 * bmat 0 1 (-1) 0 = (1 : M₂ k) := by simp [bmat_mul, one_bmat]
  have e' : bmat 0 1 (-1) 0 * bmat 0 (-1) 1 0 = (1 : M₂ k) := by simp [bmat_mul, one_bmat]
  have r : Generated fun (_ : L) (_ : R) => (bmat 0 (-1) 1 0 : M₂ (M₂ k)) :=
    (right (fun _ => bmat 0 (-1) 1 0) fun _ => isUnit_iff_exists.mpr ⟨_, e, e'⟩).congr fun _ _ => by
      rw [inRight_bmat, one_bmat (R := k), zero_bmat (R := k), bmat_neg, neg_zero]
  have s : Generated fun (_ : L) (_ : R) => (bmat 0 1 (-1) 0 : M₂ (M₂ k)) :=
    (right (fun _ => bmat 0 1 (-1) 0) fun _ => isUnit_iff_exists.mpr ⟨_, e', e⟩).congr fun _ _ => by
      rw [inRight_bmat, one_bmat (R := k), zero_bmat (R := k), bmat_neg, neg_zero]

  have d : Generated fun l r => bmat 1 0 (-T l r) 1 :=
    ((r.mul (up h)).mul s).congr fun l r => by simp [bmat_mul]
  exact (((up h).mul d).mul (up h)).mul r

end Generated

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
