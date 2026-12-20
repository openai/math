module

public import OAI.NumberTheory.BSD.C05.Energy.Paint
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# Matrix degrees

A matrix degree is a supermodular degree with values in `Swatch` (one
symmetric matrix per block). This file sets up the basic operations
on cuts and on positive tests. Hypographs, spreads and energies
in subsequent files.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints

open HeckeWeil.AR

/-! ### Positive tests -/

namespace Paint

variable (P : Paint) {X Y m : P.Swatch}

/-- Every positive test is a finite sum of probes. -/
theorem exists_sum_probe (h : 0 ≤ X) :
    ∃ (ι : Type) (_ : Fintype ι) (i : ι → P.I) (x : ∀ a, P.axis (i a) → ℝ),
      X = ∑ a, P.probe (i a) (x a) := by
  choose n v hv using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (Herm.nonneg_iff.mp (h i))
  refine ⟨Σ i, Fin (n i), inferInstance, Sigma.fst, fun a => v a.1 a.2, ?_⟩
  rw [Fintype.sum_sigma]
  refine (P.sum_ink X).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  change _ = ∑ a, P.ink i (Herm.outer (v i a))
  rw [← map_sum]
  congr 1
  apply Herm.mat_injective
  rw [Herm.mat_sum]
  exact hv i

/-- To prove a claim for positive tests, prove it for probes and for sums. -/
@[elab_as_elim]
theorem test_induction {motive : ∀ X : P.Swatch, (0 ≤ X) → Prop} (h : 0 ≤ X)
    (probe : ∀ i x, motive (P.probe i x) (P.probe_nonneg i x))
    (add : ∀ X Y h k, motive X h → motive Y k → motive (X+Y) (add_nonneg h k)) :
    motive X h := by
  classical
  obtain ⟨ι, _, i, x, rfl⟩ := P.exists_sum_probe h
  change motive _ (Finset.sum_nonneg fun a _ => P.probe_nonneg (i a) (x a))
  clear h
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    have hs := probe (Classical.arbitrary P.I) 0
    simpa using hs
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add _ _ _ (Finset.sum_nonneg fun _ _ => P.probe_nonneg _ _) (probe ..) ih

/-- Nonnegativity of the test-form pairing for positive tests and forms. -/
theorem dot_nonneg (h : 0 ≤ X) (k : 0 ≤ m) : 0 ≤ X ⬝ₘ m := by
  induction X, h using P.test_induction with
  | probe i x => exact P.nonneg_iff_probe.mp k i x
  | add _ _ _ _ h k =>
    rw [dot_add_left]
    exact add_nonneg h k

theorem dot_mono_right (h : 0 ≤ m) (k : X ≤ Y) : m ⬝ₘ X ≤ m ⬝ₘ Y := by
  rw [← sub_nonneg, ← dot_sub_right]
  exact P.dot_nonneg h (sub_nonneg.mpr k)

theorem dot_mono_left (h : X ≤ Y) (k : 0 ≤ m) : X ⬝ₘ m ≤ Y ⬝ₘ m := by
  rw [← sub_nonneg, ← dot_sub_left]
  exact P.dot_nonneg (sub_nonneg.mpr h) k

/-- Cauchy–Schwarz for a positive form. -/
theorem mix_dot_sq_le (h : 0 ≤ m) (i : P.I) (x y : P.axis i → ℝ) :
    (P.mix i x y ⬝ₘ m)^2 ≤ (P.probe i x ⬝ₘ m) * (P.probe i y ⬝ₘ m) := by
  have hd : discrim (P.probe i x ⬝ₘ m) (2 * (P.mix i x y ⬝ₘ m)) (P.probe i y ⬝ₘ m) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have ht := P.nonneg_iff_probe.mp h i (t • x + y)
    simp only [probe_add, probe_smul, mix_smul_left, dot_add_left, dot_smul_left] at ht
    linarith only [ht]
  unfold discrim at hd
  linarith only [hd]

open Classical in
/-- Return a test unchanged, replace a non-test by zero. Used to give
total definitions of operations designed for tests. -/
def test (X : P.Swatch) : P.Swatch := if 0 ≤ X then X else 0

theorem test_eq (h : 0 ≤ X) : P.test X = X := ite_eq_left h

theorem test_nonneg (X : P.Swatch) : 0 ≤ P.test X := by
  unfold test
  split
  · assumption
  · exact le_rfl

end Paint

/-! ### Matrix degree on cuts -/

-- Basic API adapted from BSD.Prob.Degree.Basic, including mask convention.

/-- Matrix degree. Values meaningful at regular cuts; elsewhere zero.
Supermodular on regulars in PSD order. -/
structure MatrixDegree (P : Paint) (L : Type*) [RankLat L] where
  reg : L → Prop
  d : L → P.Swatch
  reg_bot : reg ⊥
  reg_top : reg ⊤
  reg_inf {x y} : reg x → reg y → reg (x ⊓ y)
  reg_sup {x y} : reg x → reg y → reg (x ⊔ y)
  d_bot : d ⊥ = 0
  supermod {x y} : reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)
  bdd : ∃ C, ∀ x, reg x → d x ≤ C
  d_eq_zero {x} : ¬reg x → d x = 0

namespace MatrixDegree

attribute [simp] reg_bot reg_top d_bot

variable {P Q : Paint} {L : Type*} [RankLat L]

open Classical in
/-- Constructor which takes care of the zero mask outside regularity.
Use `d_of` to see through the mask on regular cuts. -/
def of (reg : L → Prop) (d : L → P.Swatch)
    (rb : reg ⊥) (rt : reg ⊤)
    (ri : ∀ {x y}, reg x → reg y → reg (x ⊓ y))
    (rs : ∀ {x y}, reg x → reg y → reg (x ⊔ y))
    (db : d ⊥ = 0)
    (supm : ∀ {x y}, reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y))
    (bd : ∃ C : P.Swatch, ∀ x, reg x → d x ≤ C) :
    MatrixDegree P L where
  reg := reg
  d x := if reg x then d x else 0
  reg_bot := rb
  reg_top := rt
  reg_inf := ri
  reg_sup := rs
  d_bot := (ite_eq_left rb).trans db
  supermod hx hy := by
    rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (ri hx hy), ite_eq_left (rs hx hy)]
    exact supm hx hy
  bdd := by
    obtain ⟨C,hC⟩ := bd
    exact ⟨C, fun x hx => (ite_eq_left hx).trans_le (hC x hx)⟩
  d_eq_zero hx := ite_eq_right hx

lemma d_of {reg : L → Prop} {d : L → P.Swatch} {rb rt}
    {ri : ∀ {x y}, reg x → reg y → reg (x ⊓ y)}
    {rs : ∀ {x y}, reg x → reg y → reg (x ⊔ y)}
    {db} {supm : ∀ {x y}, reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)}
    {bd} {x} (hx : reg x) :
    (of reg d rb rt ri rs db supm bd).d x = d x :=
  ite_eq_left hx

variable (D : MatrixDegree P L) {x y : L}

@[ext] lemma ext (E : MatrixDegree P L) (reg : ∀ x, D.reg x ↔ E.reg x)
    (d : ∀ x, D.reg x → D.d x = E.d x) : D = E := by
  have hr : D.reg = E.reg := funext fun x => propext (reg x)
  have hd : D.d = E.d := by
    funext x
    by_cases hx : D.reg x
    · exact d x hx
    rw [D.d_eq_zero hx, E.d_eq_zero (hr ▸ hx)]
  cases D
  cases E
  congr

lemma bdd_all : ∃ C : P.Swatch, ∀ x, D.d x ≤ C := by
  obtain ⟨C,hC⟩ := D.bdd
  refine ⟨C, fun x => ?_⟩
  by_cases hx : D.reg x
  · exact hC _ hx
  rw [D.d_eq_zero hx, ← D.d_bot]
  exact hC _ D.reg_bot

instance : Zero (MatrixDegree P L) where
  zero := {
    reg := fun _ => True
    d := fun _ => 0
    reg_bot := trivial
    reg_top := trivial
    reg_inf := by simp
    reg_sup := by simp
    d_bot := rfl
    supermod := by simp
    bdd := ⟨0,by simp⟩
    d_eq_zero := by simp
  }

@[simp] lemma reg_zero (x : L) : (0 : MatrixDegree P L).reg x := trivial
@[simp] lemma d_zero (x : L) : (0 : MatrixDegree P L).d x = 0 := rfl

/-- Addition of a supermodular summand. Preserves regularity predicate. -/
def addRegular (f : L → P.Swatch) (hb : f ⊥ = 0)
    (hs : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (hc : ∃ C : P.Swatch, ∀ x, f x ≤ C) : MatrixDegree P L :=
  of D.reg (fun x => D.d x + f x) D.reg_bot D.reg_top D.reg_inf D.reg_sup
    (by simp [hb]) (fun hx hy => by
      rw [add_add_add_comm, add_add_add_comm (D.d (_ ⊓ _))]
      exact add_le_add (D.supermod hx hy) (hs _ _)) (by
      obtain ⟨C,hC⟩ := D.bdd
      obtain ⟨C',hC'⟩ := hc
      exact ⟨C+C', fun x hx => add_le_add (hC x hx) (hC' x)⟩)

@[simp] lemma reg_addRegular (f hb hs hc) :
    (D.addRegular f hb hs hc).reg = D.reg := rfl

lemma d_addRegular {f hb hs hc} (hx : D.reg x) :
    (D.addRegular f hb hs hc).d x = D.d x + f x :=
  d_of hx

/-- Positive linear operation on the values. -/
def map (f : P.Swatch →ₗ[ℝ] Q.Swatch) (h : Monotone f) : MatrixDegree Q L where
  reg := D.reg
  d x := f (D.d x)
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by simp
  supermod hx hy := by
    rw [← map_add, ← map_add]
    exact h (D.supermod hx hy)
  bdd := by
    obtain ⟨C, hC⟩ := D.bdd
    exact ⟨f C, fun x hx => h (hC x hx)⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, map_zero]

@[simp] lemma reg_map (f : P.Swatch →ₗ[ℝ] Q.Swatch) (h) :
    (D.map f h).reg = D.reg := rfl

@[simp] lemma d_map (f : P.Swatch →ₗ[ℝ] Q.Swatch) (h) (x) :
    (D.map f h).d x = f (D.d x) := rfl

/-- Scalar degree against one test. Use at positive semidefinite tests. -/
def view (X : P.Swatch) : Degree L where
  reg := D.reg
  d x := P.test X ⬝ₘ D.d x
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by simp
  supermod hx hy := by
    rw [← Paint.dot_add_right, ← Paint.dot_add_right]
    exact P.dot_mono_right (P.test_nonneg X) (D.supermod hx hy)
  bdd := by
    obtain ⟨C, hC⟩ := D.bdd
    exact ⟨_, fun x hx => P.dot_mono_right (P.test_nonneg X) (hC x hx)⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, Paint.dot_zero_right]

@[simp]
lemma reg_view (X : P.Swatch) : (D.view X).reg = D.reg := rfl

lemma d_view {X : P.Swatch} (h : 0 ≤ X) (x) :
    (D.view X).d x = X ⬝ₘ D.d x := by
  change P.test X ⬝ₘ _ = _
  rw [P.test_eq h]

end MatrixDegree

end OAI.NumberTheory.BSD.Paints
