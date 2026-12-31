module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstTape
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices between ordinary tapes

The primal sheet uses columns; the arrow direction is dual, so an
`m × l` matrix goes from `m` to `l` on tapes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame NumberField Filter
open scoped Ac

variable {o : OrdFrame}

abbrev Mat (K : Type) [Field K] (m l : o.Axes) :=
  ∀ n, Matrix (m.ι n) (l.ι n) (𝓞 K)

variable {K : Type} [Field K]
  {m l k : o.Axes} {U V W : o.Width}

def matrix : Mat K m l →+ Op K l K m where
  toFun A n :=
    AddMonoidHom.mk' (A n).mulVec (fun _ _ => Matrix.mulVec_add _ _ _)
  map_zero' := by
    funext n
    exact AddMonoidHom.ext fun _ => Matrix.zero_mulVec _
  map_add' A B := by
    funext n
    exact AddMonoidHom.ext fun _ => Matrix.add_mulVec _ _ _

lemma matrix_apply (A : Mat K m l) (n : ℕ) (x : sheet K l n) :
    matrix A n x = (A n).mulVec x := rfl

lemma matrix_mul (A : Mat K m l) (B : Mat K l k) :
    matrix (fun n => A n * B n) = fun n => (matrix A n).comp (matrix B n) :=
  funext fun _ => AddMonoidHom.ext fun _ => (Matrix.mulVec_mulVec _ _ _).symm

lemma matrix_one [∀ n, DecidableEq (m.ι n)] :
    matrix (1 : Mat K m m) = fun _ => .id _ :=
  funext fun _ => AddMonoidHom.ext fun _ => Matrix.one_mulVec _

variable [NumberField K]

/-- Entrywise growth bound. -/
def Bound (A : Mat K m l) (u : ℝ) : Prop :=
  ∃ g : Gauge o u, ∀ᶠ n in o.U.f, ∀ i j, house (A n i j : K) ≤ g n

namespace Bound

variable {A A' : Mat K m l} {B : Mat K l k} {u v w : ℝ}

lemma iff_column : Bound A u ↔
    Controlled u (fun n j => (fun i => A n i j : sheet K m n)) := by
  simp only [Bound, Controlled]
  simp_rw [show ∀ (n : ℕ) (a : ℝ),
    (∀ j i, house (A n i j : K) ≤ a) ↔ ∀ i j, house (A n i j : K) ≤ a from
    fun _ _ => forall_comm]

lemma add (ha : Bound A u) (hb : Bound A' u) : Bound (A+A') u :=
  iff_column.mpr ((iff_column.mp ha).add (iff_column.mp hb))

lemma sub (ha : Bound A u) (hb : Bound A' u) : Bound (A-A') u :=
  iff_column.mpr ((iff_column.mp ha).sub (iff_column.mp hb))

lemma mono (ha : Bound A u) (h : u ≤ v) : Bound A v :=
  iff_column.mpr ((iff_column.mp ha).mono h)

lemma fits (ha : Bound A u) (h : v + u ≤ w) :
    Fits (matrix A) v w := by
  rintro X x ⟨f, hf⟩
  obtain ⟨g, hg⟩ := ha
  obtain ⟨q, hq⟩ := Gauge.axes l
  refine Controlled.mono ⟨(q.mul (g.mul f)), ?_⟩ (by linarith)
  filter_upwards [hf,hg,hq] with n h1 h2 h3 t i
  change house (algebraMap (𝓞 K) K (∑ j, A n i j * x n t j)) ≤ q n * (g n * f n)
  rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc
    _ ≤ ∑ _j : l.ι n, g n * f n := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [map_mul]
      exact (house_mul_le _ _).trans
        (mul_le_mul (h2 i j) (h1 t j) (house_nonneg _) (g.pos n).le)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (g.pos n).le (f.pos n).le)

lemma mul (ha : Bound A u) (hb : Bound B v) :
    Bound (fun n => A n * B n) (u+v) :=
  iff_column.mpr ((ha.fits (add_comm v u).le) (iff_column.mp hb))

lemma of_uniform (c : ℝ)
    (h : ∀ᶠ n in o.U.f, ∀ i j, house (A n i j : K) ≤ c) : Bound A 0 :=
  ⟨Gauge.const (max c 1) (lt_max_of_lt_right zero_lt_one),
    h.mono fun _ hx i j => (hx i j).trans (le_max_left ..)⟩

end Bound

variable (U V W)

/-- Matrix arrow, source width `U`, target width `V` in dual orientation. -/
def row : Mat K m l →+ Mor (tape K m U) (tape K l V) :=
  (arrow V U).comp matrix

lemma row_one [∀ n, DecidableEq (m.ι n)] :
    row U U (1 : Mat K m m) = aid _ := by
  change arrow U U (matrix _) = _
  rw [matrix_one, arrow_id]

lemma row_mul (A : Mat K m l) (B : Mat K l k) {v : ℝ}
    (hb : Bound B v) (h : W.w + v ≤ V.w) :
    row U V A ≫ₐ row V W B = row U W (fun n => A n * B n) := by
  change arrow V U (matrix A) ≫ₐ arrow _ _ _ = arrow _ _ (matrix _)
  rw [arrow_comp _ _ _ _ _ (hb.fits h), matrix_mul]

lemma row_congr {A A' : Mat K m l} (h : ∀ᶠ n in o.U.f, A n = A' n) :
    row U V A = row U V A' := by
  change arrow V U _ = arrow V U _
  apply arrow_congr
  filter_upwards [h] with n hn
  exact AddMonoidHom.ext fun x => by rw [matrix_apply, matrix_apply, hn]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
