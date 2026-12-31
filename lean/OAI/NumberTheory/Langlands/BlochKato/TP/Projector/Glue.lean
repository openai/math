module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Projector
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Gluing projectors by interpolation

Common core for the Y passive and triangle arguments. Given a projector
and several others coinciding through $\gamma$, find one with simultaneous
budget controls by merging allowed adjustments.

We work abstractly on a (possibly matrix) ring through frequency 1,
with subgroups specifying the permitted adjustment parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Projector

/-- Filtered ring through frequency 1. -/
structure Clock (R : Type) [Ring R] where
  cut : ℝ → R →+ R
  one (x : R) : cut 1 x = x
  twice {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : R) :
    cut a (cut b x) = cut (min a b) x
  delay {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : R} :
    cut a x = 0 → cut b y = 0 → cut (a + b) (x * y) = 0
  left {a : ℝ} (ha : 0 < a) {x : R} : cut a x = 0 → ∀ y, cut a (x * y) = 0
  right {a : ℝ} (ha : 0 < a) {y : R} : cut a y = 0 → ∀ x, cut a (x * y) = 0

namespace Clock

variable {R : Type} [Ring R] (C : Clock R)
variable {a b γ : ℝ} {p q : R}

theorem through {x : R} (ha : 0 < a) (hab : a ≤ b) (hx : C.cut b x = 0) :
    C.cut a x = 0 := by
  simpa only [min_eq_left hab] using
    (C.twice ha (ha.trans_le hab) x).symm.trans (by rw [hx, map_zero])

theorem rewind (hγ : 0 < γ) (hpq : Same p q) :
    C.cut γ (p - (q + adjust q (C.cut γ (p - q)))) = 0 := by
  have hz : C.cut γ ((p - q) - C.cut γ (p - q)) = 0 := by
    rw [map_sub, C.twice hγ hγ, min_self, sub_self]
  have ha : C.cut γ (adjust q ((p - q) - C.cut γ (p - q))) = 0 :=
    C.left hγ (C.right hγ hz q) _
  rw [adjust_sub, hpq.symm.adjust_fix] at ha
  rwa [← sub_sub]

end Clock

variable {R : Type} [Ring R]

/-- Interpoland for right projector `q`, evaluated at current correction `h`. -/
def interpoland (p q h : R) : R :=
  p - q + (adjust q h - adjust p h)

theorem Same.interpoland_eq {p q : R} (hpq : Same p q) (h : R) :
    p - adjust p h = q + adjust q (interpoland p q h - h) := by
  rw [adjust_sub, interpoland, adjust_add, hpq.symm.adjust_fix, adjust_sub,
    (hpq.symm.trans hpq).adjust_double, hpq.symm.adjust_double]
  abel

namespace Clock

variable (C : Clock R) {a b γ : ℝ} {p q : R}

theorem through_interpoland (hγ : 0 < γ)
    (hd : C.cut γ (p - q) = 0) {h : R} (hh : C.cut γ h = 0) :
    C.cut γ (interpoland p q h) = 0 := by
  have s (u : R) : C.cut γ (adjust u h) = 0 := C.left hγ (C.right hγ hh _) _
  rw [interpoland, map_add, hd, zero_add, map_sub, s, s, sub_zero]

theorem contract (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ a + γ)
    (hd : C.cut γ (p - q) = 0) {g : R} (hg : C.cut a g = 0) (h : R) :
    C.cut b (interpoland p q (h + g)) = C.cut b (interpoland p q h) := by
  have id :
      interpoland p q (h + g) - interpoland p q h =
        q * g * (p - q) - (p - q) * g * (1 - p) := by
    simp only [interpoland, adjust_add]
    simp only [adjust, mul_sub, sub_mul]
    abel
  have hdg : C.cut (a + γ) ((p - q) * g) = 0 := by
    rw [add_comm]; exact C.delay hγ ha hd hg
  rw [← sub_eq_zero, ← map_sub, id]
  apply C.through hb hb'
  rw [map_sub, C.delay ha hγ (C.right ha hg q) hd, C.left (add_pos ha hγ) hdg, sub_self]

variable {ι : Type}

private theorem march {P : ℝ → Prop} (pos : 0 < γ) (lt : γ ≤ 1) (init : P γ)
    (step : ∀ a b, γ ≤ a → a < b → b ≤ 1 → b ≤ a + γ → P a → P b) :
    P 1 := by
  have h (n : ℕ) : P (min ((n : ℝ) * γ + γ) 1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, zero_add, min_eq_left lt]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      by_cases hs : (n : ℝ) * γ + γ < 1
      · rw [min_eq_left hs.le] at ih
        have le : γ ≤ (n : ℝ) * γ + γ :=
          le_add_of_nonneg_left <| mul_nonneg (Nat.cast_nonneg _) pos.le
        exact step _ _ le (lt_min (lt_add_of_pos_right _ pos) hs)
          (min_le_right _ _) (min_le_left _ _) ih
      · rw [min_eq_right (not_lt.mp hs)] at ih
        rw [min_eq_right ((not_lt.mp hs).trans (le_add_of_nonneg_right pos.le))]
        exact ih
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / γ)
  simpa only [min_eq_right (((div_lt_iff₀ pos).mp hn).le.trans (le_add_of_nonneg_right pos.le))]
    using h n

variable {d : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem matrix_mul_eq_zero {x y : Matrix d d R}
    (h : ∀ i k j, C.cut a (x i k * y k j) = 0) :
    (C.cut a).mapMatrix (x * y) = 0 :=
  Matrix.ext fun i j => by
    change C.cut a ((x * y) i j) = 0
    rw [Matrix.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => h i k j

omit [Fintype d] [DecidableEq d] in
theorem matrix_entry_zero {x : Matrix d d R}
    (h : (C.cut a).mapMatrix x = 0) (i j) :
    C.cut a (x i j) = 0 :=
  congrArg (· i j) h

/-- Matrix clocks, by pointwise filtration. -/
def matrix : Clock (Matrix d d R) where
  cut a := (C.cut a).mapMatrix
  one x := Matrix.ext fun i j => C.one (x i j)
  twice ha hb x := Matrix.ext fun i j => C.twice ha hb (x i j)
  delay ha hb _ _ hx hy := C.matrix_mul_eq_zero fun _ _ _ =>
    C.delay ha hb (C.matrix_entry_zero hx ..) (C.matrix_entry_zero hy ..)
  left ha _ hx _ := C.matrix_mul_eq_zero fun _ _ _ => C.left ha (C.matrix_entry_zero hx ..) _
  right ha _ hy _ := C.matrix_mul_eq_zero fun _ _ _ => C.right ha (C.matrix_entry_zero hy ..) _

@[simp]
theorem matrix_cut_apply (x : Matrix d d R) (i j) :
    C.matrix.cut a x i j = C.cut a (x i j) := rfl

/-- Stable under taking initial parts. -/
def Closed (F : AddSubgroup R) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x ∈ F, C.cut a x ∈ F

theorem Closed.matrix {C : Clock R} {F : AddSubgroup R} (h : C.Closed F) :
    (C.matrix (d := d)).Closed F.matrix :=
  fun a ha ha' _ hx i j => h a ha ha' _ (hx i j)

/-- A family of data admits an interpolant in the left group, up to error
in the right groups. -/
def Interpolates (F : AddSubgroup R) (K : ι → AddSubgroup R)
    (v : ι → R) : Prop :=
  ∃ x ∈ F, ∀ i, v i - x ∈ K i

theorem Interpolates.matrix {F : AddSubgroup R} {K : ι → AddSubgroup R}
    {v : ι → Matrix d d R}
    (h : ∀ j k, Interpolates F K (fun i => v i j k)) :
    Interpolates F.matrix (fun i => (K i).matrix) v := by
  choose x hx hv using h
  exact ⟨Matrix.of x, hx, fun i j k => hv j k i⟩

/-- Simultaneous projectors from band interpolation. -/
theorem glue (F : AddSubgroup R) (K : ι → AddSubgroup R)
    (cf : C.Closed F) (ck : ∀ i, C.Closed (K i))
    (p : R) (q : ι → R) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hpq : ∀ i, Same p (q i)) (hd : ∀ i, C.cut γ (p - q i) = 0)
    (step : ∀ h ∈ F, C.cut γ h = 0 →
      Interpolates F K (fun i => interpoland p (q i) h)) :
    ∃ h ∈ F, C.cut γ h = 0 ∧ ∀ i, ∃ k ∈ K i, C.cut γ k = 0 ∧
      p - adjust p h = q i + adjust (q i) k := by
  let v (h : R) (i) := interpoland p (q i) h
  let P (a : ℝ) := ∃ h ∈ F, C.cut γ h = 0 ∧ ∀ i, C.cut a (v h i - h) ∈ K i
  suffices P 1 by
    obtain ⟨h, hF, hz, hk⟩ := this
    refine ⟨h, hF, hz, fun i => ⟨v h i - h, ?_, ?_, (hpq i).interpoland_eq h⟩⟩
    · simpa only [C.one] using hk i
    · rw [map_sub, C.through_interpoland hγ (hd i) hz, hz, sub_self]
  apply march hγ hγ'
  · refine ⟨0, F.zero_mem, map_zero _, fun i => ?_⟩
    rw [sub_zero, C.through_interpoland hγ (hd i) (map_zero _)]
    exact (K i).zero_mem
  rintro a b hγa hab hb1 hb ⟨h, hF, hz, hk⟩
  have pa := hγ.trans_le hγa
  have pb := pa.trans hab
  have a1 := hab.le.trans hb1
  obtain ⟨x, xf, xk⟩ := step h hF hz
  -- Update h by the tail of the proposed change.
  let g := (x - h) - C.cut a (x - h)
  have ga : C.cut a g = 0 := by
    rw [map_sub, C.twice pa pa, min_self, sub_self]
  have gf : g ∈ F := F.sub_mem (F.sub_mem xf hF) (cf a pa a1 _ (F.sub_mem xf hF))
  refine ⟨h + g, F.add_mem hF gf, ?_, fun i => ?_⟩
  · rw [map_add, C.through hγ hγa ga, hz, add_zero]
  rw [map_sub, C.contract hγ pa pb hb (hd i) ga, ← map_sub]
  apply ck i b pb hb1
  have eq : v h i - (h + g) =
      v h i - x + (C.cut a (v h i - h) - C.cut a (v h i - x)) := by
    simp only [g, map_sub]
    abel
  rw [eq]
  exact (K i).add_mem (xk i) ((K i).sub_mem (hk i) (ck i a pa a1 _ (xk i)))

end Clock

end OAI.NumberTheory.Langlands.BlochKato.TP.Projector
