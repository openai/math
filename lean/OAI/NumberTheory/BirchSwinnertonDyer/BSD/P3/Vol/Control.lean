module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Soft-precision moment matrices

This is a variant of the archimedean matrix category of
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs`. Coefficients are series, and instead of weight
there is a polynomial moment weight test. There is no scale or
strict option; precision is soft (weight negative by some constant
times the specified precision). The base specifies support in
coefficient space (for disjoint-axis commutation) as well as the
allowed interval of times for polynomial moments (up to a
constant factor).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]

/-- Data for the soft-precision moment category `PMBase.Cat`. -/
structure PMBase (W : C) (I : Type*) where
  u : I → ℝ
  prec : I → ℝ
  S : I → Subalgebra ℝ (End W) := fun _ => ⊤
  neg : I → ℝ := fun _ => 0
  pos : I → ℝ := fun _ => 1
  prec_nonneg (i) : 0 ≤ prec i
  neg_nonneg (i) : 0 ≤ neg i := by simp
  pos_nonneg (i) : 0 ≤ pos i := by simp

variable {W : C} {I J : Type*}

abbrev PMBase.pull (A : PMBase W I) (r : J → I) : PMBase W J where
  u j := A.u (r j)
  prec j := A.prec (r j)
  S j := A.S (r j)
  neg j := A.neg (r j)
  pos j := A.pos (r j)
  prec_nonneg _ := A.prec_nonneg _
  neg_nonneg _ := A.neg_nonneg _
  pos_nonneg _ := A.pos_nonneg _

/-- Same base at hard precision for ordinary coefficients.
Use also `A.arch.exact`. -/
abbrev PMBase.arch (A : PMBase W I) : Arch W I where
  u := A.u
  S i := (A.S i).toSubring
  prec := A.prec
  strict := false

variable {m k n : I → Log.Shape}

/-- Matrix families with polynomial moment coefficients. -/
abbrev PMMF (W : C) (m n : I → Log.Shape) := MF (fun _ => End (Formal.of W)) m n

variable [CostCat C]

/-- Joint polynomial moment weight bound on matrix entries. -/
abbrev PMMWeight (u a b w : I → ℝ) (F : PMMF W m n) : Prop :=
  PMWeight (fun e : Σ i, m i × n i => u e.1) (fun e => a e.1) (fun e => b e.1)
    (fun e => w e.1) (fun e => F e.1 e.2.1 e.2.2)

namespace PMMWeight

variable {u a b w : I → ℝ} {F G : PMMF W m n}

lemma entryAt (h : PMMWeight u a b w F) (r : J → I)
    (x : ∀ j, m (r j)) (y : ∀ j, n (r j)) :
    PMWeight (fun j => u (r j)) (fun j => a (r j)) (fun j => b (r j))
      (fun j => w (r j)) (fun j => F (r j) (x j) (y j)) :=
  h.reindex (fun j : J => ⟨r j, x j, y j⟩)

lemma zero : PMMWeight u a b w (0 : PMMF W m n) := PMWeight.zero

lemma add (hf : PMMWeight u a b w F) (hg : PMMWeight u a b w G) :
    PMMWeight u a b w (F+G) :=
  PMWeight.add hf hg

lemma sub (hf : PMMWeight u a b w F) (hg : PMMWeight u a b w G) :
    PMMWeight u a b w (F-G) :=
  PMWeight.sub hf hg

lemma pull (h : PMMWeight u a b w F) (r : J → I) :
    PMMWeight (m := fun j => m (r j)) (n := fun j => n (r j))
      (fun j => u (r j)) (fun j => a (r j)) (fun j => b (r j))
      (fun j => w (r j)) (fun j => F (r j)) :=
  h.entryAt (fun e : Σ j, m (r j) × n (r j) => r e.1) (fun e => e.2.1) (fun e => e.2.2)

lemma mono (h : PMMWeight u a b w F) {v : I → ℝ} (hu : Poly v u) :
    PMMWeight v a b w F :=
  PMWeight.mono h (hu.comp _)

lemma relax (h : PMMWeight u a b w F) {a' b' : I → ℝ}
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i) :
    PMMWeight u a' b' w F :=
  PMWeight.relax h (fun _ => ha _) (fun _ => hb _)

lemma of_le (h : PMMWeight u a b w F) {w' : I → ℝ} (hw : ∀ i, w i ≤ w' i) :
    PMMWeight u a b w' F :=
  PMWeight.of_le h (fun _ => hw _)

lemma of_le_add (h : PMMWeight u a b w F) {w' p : I → ℝ} (hp : Poly u p)
    (hw : ∀ i, w i ≤ w' i + p i) :
    PMMWeight u a b w' F :=
  PMWeight.of_le_add h (hp.comp _) (fun _ => hw _)

variable [CostLinear ℝ C]

lemma bit (h : ∀ i x y, F i x y = 0 ∨ F i x y = 1) :
    PMMWeight u (fun _ => 0) (fun _ => 0) (fun _ => 0) F := by
  unfold PMMWeight
  apply PMWeight.cases (fun e => F e.1 e.2.1 e.2.2 = 0)
  · exact PMWeight.zero.congr (fun t => t.2.symm)
  · exact PMWeight.id.congr (fun t => ((h ..).resolve_left t.2).symm)

lemma mul {F : PMMF W m k} {G : PMMF W k n} {a' b' w' : I → ℝ}
    (hf : PMMWeight u a b w F) (hg : PMMWeight u a' b' w' G) (hk : MSize u k) :
    PMMWeight u (fun i => a i + a' i) (fun i => b i + b' i) (fun i => w i + w' i)
      (F * G) := by
  let E := Σ i, m i × n i
  let p (t : Σ e : E, k e.1) := t.1.1
  unfold PMMWeight
  simp only [MF.mul_apply, Matrix.mul_apply]
  refine PMWeight.sum (J := fun e : E => k e.1)
    (F := fun e z => F e.1 e.2.1 z * G e.1 z e.2.2)
    ((mSize_iff.mp hk).comp _) ?_
  exact PMWeight.mul (hf.entryAt p (fun t => t.1.2.1) (fun t => t.2))
    (hg.entryAt p (fun t => t.2) (fun t => t.1.2.2))

end PMMWeight

namespace PMBase

variable (A : PMBase W I)

abbrev Size (m : I → Log.Shape) : Prop := MSize A.u m

/-- Moment bounds for some time support
`[-B * neg, B * pos]` with a uniform `B`. -/
def Envelope (u neg pos w : I → ℝ) (F : PMMF W m n) : Prop :=
  ∃ B, 0 < B ∧ PMMWeight u (fun i => -B * neg i) (fun i => B * pos i) w F

structure GoodData (u neg pos : I → ℝ) (S : I → Subalgebra ℝ (End W))
    (F : PMMF W m n) : Prop where
  row : MSize u m
  col : MSize u n
  mem (i : I) (x : m i) (y : n i) : F i x y ∈ Formal.support (S i)
  wt : Envelope u neg pos (fun _ => 0) F

abbrev Good (F : PMMF W m n) : Prop := GoodData A.u A.neg A.pos A.S F

structure Small (F : PMMF W m n) : Prop where
  good : A.Good F
  wt : ∃ c, 0 < c ∧ Envelope A.u A.neg A.pos (fun i => -c * A.prec i) F

lemma mkSmall {F : PMMF W m n} (row : A.Size m) (col : A.Size n)
    (mem : ∀ i x y, F i x y ∈ Formal.support (A.S i))
    (wt : ∃ c, 0 < c ∧ Envelope A.u A.neg A.pos (fun i => -c * A.prec i) F) :
    A.Small F := by
  refine ⟨⟨row, col, mem, ?_⟩, wt⟩
  obtain ⟨c, hc, B, hB, h⟩ := wt
  exact ⟨B, hB, h.of_le (fun i =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (A.prec_nonneg i))⟩

lemma small_zero (hm : A.Size m) (hn : A.Size n) : A.Small (0 : PMMF W m n) :=
  A.mkSmall hm hn (fun i _ _ => (Formal.support (A.S i)).zero_mem)
    ⟨1, zero_lt_one, 1, zero_lt_one, .zero⟩

lemma widen {F : PMMF W m n} {B B' : ℝ} {w : I → ℝ} (hB : B ≤ B')
    (h : PMMWeight A.u (fun i => -B * A.neg i) (fun i => B * A.pos i) w F) :
    PMMWeight A.u (fun i => -B' * A.neg i) (fun i => B' * A.pos i) w F :=
  h.relax
    (fun i => mul_le_mul_of_nonneg_right (neg_le_neg hB) (A.neg_nonneg i))
    (fun i => mul_le_mul_of_nonneg_right hB (A.pos_nonneg i))

lemma good_sub {F G : PMMF W m n} (hf : A.Good F) (hg : A.Good G) : A.Good (F-G) := by
  refine ⟨hf.row, hf.col, fun i x y =>
    (Formal.support (A.S i)).sub_mem (hf.mem i x y) (hg.mem i x y), ?_⟩
  obtain ⟨B, hB, f⟩ := hf.wt
  obtain ⟨D, _, g⟩ := hg.wt
  exact ⟨max B D, hB.trans_le (le_max_left ..),
    (A.widen (le_max_left ..) f).sub (A.widen (le_max_right ..) g)⟩

lemma small_sub {F G : PMMF W m n} (hf : A.Small F) (hg : A.Small G) : A.Small (F-G) := by
  obtain ⟨c, hc, B, hB, f⟩ := hf.wt
  obtain ⟨d, hd, D, _, g⟩ := hg.wt
  refine ⟨A.good_sub hf.good hg.good, min c d, lt_min hc hd, max B D, hB.trans_le (le_max_left ..),
    ((A.widen (le_max_left ..) f).of_le ?_).sub ((A.widen (le_max_right ..) g).of_le ?_)⟩
  · exact fun i => mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (A.prec_nonneg i)
  · exact fun i => mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (A.prec_nonneg i)

variable [CostLinear ℝ C]

lemma good_bit {F : PMMF W m n} (hm : A.Size m) (hn : A.Size n)
    (h : ∀ i x y, F i x y = 0 ∨ F i x y = 1) :
    A.Good F := by
  refine ⟨hm, hn, fun i x y => ?_, 1, zero_lt_one, (PMMWeight.bit h).relax ?_ ?_⟩
  · rcases h i x y with h | h <;> rw [h]
    · exact (Formal.support (A.S i)).zero_mem
    · exact (Formal.support (A.S i)).one_mem
  · intro i; simpa using A.neg_nonneg i
  · intro i; simpa using A.pos_nonneg i

variable {F : PMMF W m k} {G : PMMF W k n}

lemma Envelope.mul {u neg pos w v : I → ℝ}
    (hf : Envelope u neg pos w F) (hg : Envelope u neg pos v G) (hk : MSize u k) :
    Envelope u neg pos (fun i => w i + v i) (F*G) := by
  obtain ⟨B, hB, f⟩ := hf
  obtain ⟨D, hD, g⟩ := hg
  refine ⟨B+D, add_pos hB hD, ?_⟩
  simp only [neg_add, add_mul]
  exact f.mul g hk

lemma good_mul (hf : A.Good F) (hg : A.Good G) : A.Good (F * G) := by
  refine ⟨hf.row, hg.col, fun i x y => ?_, ?_⟩
  · rw [MF.mul_apply, Matrix.mul_apply]
    exact (Formal.support (A.S i)).sum_mem fun z _ =>
      (Formal.support (A.S i)).mul_mem (hf.mem i x z) (hg.mem i z y)
  · simpa only [add_zero] using hf.wt.mul hg.wt hf.col

lemma small_mul (hf : A.Small F) (hg : A.Good G) : A.Small (F * G) := by
  obtain ⟨c, hc, f⟩ := hf.wt
  exact ⟨A.good_mul hf.good hg, c, hc, by simpa only [add_zero] using f.mul hg.wt hg.row⟩

lemma mul_small (hf : A.Good F) (hg : A.Small G) : A.Small (F * G) := by
  obtain ⟨c, hc, g⟩ := hg.wt
  exact ⟨A.good_mul hf hg.good, c, hc, by simpa only [zero_add] using hf.wt.mul g hf.col⟩

/-- Matrix bounds and soft precision ideal. -/
abbrev ctrl : Control (fun _ : I => End (Formal.of W)) where
  Size := A.Size
  size_zero := ScaledMSize.const 0
  size_one := ScaledMSize.const 1
  size_add := ScaledMSize.add
  Good := A.Good
  size_of_good h := ⟨h.row, h.col⟩
  good_bit := A.good_bit
  good_sub := A.good_sub
  good_mul := A.good_mul
  Small := A.Small
  good_of_small := Small.good
  small_zero := A.small_zero
  small_sub := A.small_sub
  small_mul := A.small_mul
  mul_small := A.mul_small

/-- Soft-precision moment category. For category structure and
morphism API import `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Category`. -/
abbrev Cat := Log.Proj A.ctrl

end PMBase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
