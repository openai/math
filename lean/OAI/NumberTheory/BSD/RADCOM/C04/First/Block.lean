module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Small
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Pairs of internal matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Tape Filter

variable {M : WeightPlan}

namespace Tape.Dim

abbrev sum (d e : Dim M) : Dim M where
  idx i := d.idx i ⊕ e.idx i
  bd := by
    obtain ⟨a,ha⟩ := d.bd
    obtain ⟨b,hb⟩ := e.bd
    refine ⟨a+b, ?_⟩
    filter_upwards [ha,hb] with i ha' hb'
    rw [Fintype.card_sum, Nat.cast_add, add_div]
    exact add_le_add ha' hb'

lemma ratio_sum (d e : Dim M) : (d.sum e).ratio = d.ratio + e.ratio := by
  apply tendsto_nhds_unique (d.sum e).tendsto_ratio
  simpa [sum, add_div] using d.tendsto_ratio.add e.tendsto_ratio

end Tape.Dim

namespace First.IMat

variable {d e f g : Dim M}

def fromRows (A : IMat d f) (B : IMat e f) : IMat (d.sum e) f :=
  fun i => Matrix.fromRows (A i) (B i)

def fromCols (A : IMat f d) (B : IMat f e) : IMat f (d.sum e) :=
  fun i => Matrix.fromCols (A i) (B i)

lemma fromCols_mul_fromRows (A : IMat f d) (B : IMat f e) (C : IMat d g) (D : IMat e g) :
    (A.fromCols B).mul (C.fromRows D) = A.mul C + B.mul D :=
  funext fun _ => Matrix.fromCols_mul_fromRows ..

lemma fromRows_mul (A : IMat d f) (B : IMat e f) (C : IMat f g) :
    (A.fromRows B).mul C = (A.mul C).fromRows (B.mul C) :=
  funext fun _ => Matrix.fromRows_mul ..

lemma mul_fromCols (A : IMat g f) (B : IMat f d) (C : IMat f e) :
    A.mul (B.fromCols C) = (A.mul B).fromCols (A.mul C) :=
  funext fun _ => Matrix.mul_fromCols ..

variable {K : NF} {a : ℝ} {p : Nat.Primes}

lemma covers_fromRows (A : IMat d f) (B : IMat e f) :
    Covers A B (A.fromRows B) := by
  refine .of_forall ?_
  rintro i (j|j) k
  · exact .inl ⟨j,k,rfl⟩
  · exact .inr ⟨j,k,rfl⟩

lemma covers_fromCols (A : IMat f d) (B : IMat f e) :
    Covers A B (A.fromCols B) := by
  refine .of_forall ?_
  rintro i j (k|k)
  · exact .inl ⟨j,k,rfl⟩
  · exact .inr ⟨j,k,rfl⟩

lemma Over.fromRows {A : IMat d f} {B : IMat e f}
    (hA : A.Over K) (hB : B.Over K) : (A.fromRows B).Over K :=
  (covers_fromRows ..).over hA hB

lemma Integral.fromRows {A : IMat d f} {B : IMat e f}
    (hA : A.Integral K) (hB : B.Integral K) : (A.fromRows B).Integral K :=
  (covers_fromRows ..).integral hA hB

lemma ArchBound.fromRows {A : IMat d f} {B : IMat e f}
    (hA : A.ArchBound a) (hB : B.ArchBound a) : (A.fromRows B).ArchBound a :=
  (covers_fromRows ..).bound hA hB

lemma Small.fromRows {A : IMat d f} {B : IMat e f}
    (hA : A.Small K a) (hB : B.Small K a) : (A.fromRows B).Small K a :=
  (covers_fromRows ..).small hA hB

lemma IntegralAt.fromRows {A : IMat d f} {B : IMat e f}
    (hA : A.IntegralAt K p) (hB : B.IntegralAt K p) : (A.fromRows B).IntegralAt K p :=
  (covers_fromRows ..).integralAt hA hB

lemma Over.fromCols {A : IMat f d} {B : IMat f e}
    (hA : A.Over K) (hB : B.Over K) : (A.fromCols B).Over K :=
  (covers_fromCols ..).over hA hB

lemma Integral.fromCols {A : IMat f d} {B : IMat f e}
    (hA : A.Integral K) (hB : B.Integral K) : (A.fromCols B).Integral K :=
  (covers_fromCols ..).integral hA hB

lemma ArchBound.fromCols {A : IMat f d} {B : IMat f e}
    (hA : A.ArchBound a) (hB : B.ArchBound a) : (A.fromCols B).ArchBound a :=
  (covers_fromCols ..).bound hA hB

lemma Small.fromCols {A : IMat f d} {B : IMat f e}
    (hA : A.Small K a) (hB : B.Small K a) : (A.fromCols B).Small K a :=
  (covers_fromCols ..).small hA hB

lemma IntegralAt.fromCols {A : IMat f d} {B : IMat f e}
    (hA : A.IntegralAt K p) (hB : B.IntegralAt K p) : (A.fromCols B).IntegralAt K p :=
  (covers_fromCols ..).integralAt hA hB

def fst (d e : Dim M) : IMat (d.sum e) d := fromRows (one d) 0
def snd (d e : Dim M) : IMat (d.sum e) e := fromRows 0 (one e)
def inl (d e : Dim M) : IMat d (d.sum e) := fromCols (one d) 0
def inr (d e : Dim M) : IMat e (d.sum e) := fromCols 0 (one e)

lemma small_fst : (fst d e).Small K 0 := .fromRows small_one small_zero
lemma small_snd : (snd d e).Small K 0 := .fromRows small_zero small_one
lemma small_inl : (inl d e).Small K 0 := .fromCols small_one small_zero
lemma small_inr : (inr d e).Small K 0 := .fromCols small_zero small_one

lemma fromCols_mul_fst (A : IMat f d) (B : IMat f e) :
    (A.fromCols B).mul (fst d e) = A := by
  simp [fst, fromCols_mul_fromRows]

lemma fromCols_mul_snd (A : IMat f d) (B : IMat f e) :
    (A.fromCols B).mul (snd d e) = B := by
  simp [snd, fromCols_mul_fromRows]

lemma inl_mul_fromRows (A : IMat d f) (B : IMat e f) :
    (inl d e).mul (A.fromRows B) = A := by
  simp [inl, fromCols_mul_fromRows]

lemma inr_mul_fromRows (A : IMat d f) (B : IMat e f) :
    (inr d e).mul (A.fromRows B) = B := by
  simp [inr, fromCols_mul_fromRows]

lemma fromRows_split (A : IMat d f) (B : IMat e f) :
    A.fromRows B = (fst d e).mul A + (snd d e).mul B := by
  rw [fst, snd, fromRows_mul, fromRows_mul, one_mul, zero_mul, zero_mul, one_mul]
  funext i
  apply Matrix.ext
  rintro (j|j) k <;> simp [fromRows]

lemma fromCols_split (A : IMat f d) (B : IMat f e) :
    A.fromCols B = A.mul (inl d e) + B.mul (inr d e) := by
  rw [inl, inr, mul_fromCols, mul_fromCols, mul_one, mul_zero, mul_zero, mul_one]
  funext i
  apply Matrix.ext
  rintro j (k|k) <;> simp [fromCols]

lemma fromRows_inl_inr : (inl d e).fromRows (inr d e) = one (d.sum e) := by
  classical
  funext i
  apply Matrix.ext
  rintro (j|j) (k|k) <;>
    simp only [inl, inr, fromRows, fromCols, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr] <;>
    simp [one, Matrix.one_apply]

lemma fst_mul_inl_add_snd_mul_inr :
    (fst d e).mul (inl d e) + (snd d e).mul (inr d e) = one (d.sum e) := by
  rw [← fromRows_split, fromRows_inl_inr]

end First.IMat

namespace Tape.Dim

open scoped Classical in
abbrev sub (d : Dim M) (S : ∀ i, Set (d.idx i)) : Dim M where
  idx i := S i
  bd := by
    obtain ⟨a,ha⟩ := d.bd
    refine ⟨a, ?_⟩
    filter_upwards [ha] with i hi
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hi
    exact_mod_cast Fintype.card_subtype_le (· ∈ S i)

end Tape.Dim

namespace First.IMat

variable {d e f : Dim M} {K : NF}

open scoped Classical in
def select (s : ∀ i, d.idx i → e.idx i) : IMat d e :=
  fun i => (one e i).submatrix (s i) id

lemma small_select (s : ∀ i, d.idx i → e.idx i) : (select s).Small K 0 := by
  classical
  apply small_of_binary
  exact .of_forall fun i j k => by
    by_cases h : s i j = k <;> simp [select, one, Matrix.one_apply, h]

lemma select_mul (s : ∀ i, d.idx i → e.idx i) (A : IMat e f) (i j k) :
    (select s).mul A i j k = A i (s i j) k := by
  classical
  change (one e i * A i) (s i j) k = _
  rw [one, Matrix.one_mul]

def sub (d : Dim M) (S : ∀ i, Set (d.idx i)) : IMat (d.sub S) d :=
  select (fun _ => Subtype.val)

end First.IMat
end OAI.NumberTheory.BSD.RADCOM
