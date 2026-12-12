module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Tactic.Ring
import Mathlib.Data.Prod.Lex

/-!
# Euclidean column operations to get an adapted basis
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Matrix OAI.NumberTheory.Transcendence

variable {n R : Type*} [Fintype n] [DecidableEq n] [EuclideanDomain R]
open scoped EuclideanDomain

private theorem triangle (A : Matrix n n R) {α : Type*} [LinearOrder α]
    (w : n → α) (winj : Function.Injective w) :
    ∃ U : GL n R, ∀ i j, w i < w j → (A * U.val) i j = 0 := by
  let r (i j : n) := w i < w j
  let : IsStrictTotalOrder n r := by
    let := LinearOrder.lift' w winj
    exact inferInstanceAs (IsStrictTotalOrder n (· < ·))
  have wfr : WellFounded r := by
    let := LinearOrder.lift' w winj
    exact (wellFounded_lt : WellFounded (fun i j : n => i < j))

  -- Lexicographically minimize the entries to kill, in Euclidean order.
  let cost (C : Matrix n n R) (i j : n) := if w i < w j then C i j else 0
  have wf : WellFounded (Pi.Lex r (Pi.Lex r (EuclideanDomain.r (R := R)))) :=
    Pi.Lex.wellFounded r (hs := fun _ => Pi.Lex.wellFounded r (hs := fun _ => EuclideanDomain.r_wellFounded))
  obtain ⟨_, ⟨U,rfl⟩, mi⟩ := wf.has_min
    (Set.range (fun U : GL n R => cost (A * U.val))) (Set.range_nonempty _)
  let C := A * U.val
  refine ⟨U, fun i => wfr.induction (C := fun a => ∀ j, w a < w j → C a j = 0) i ?_⟩
  clear i
  intro i ih j hij
  have ne : i ≠ j := fun h => hij.ne (congrArg w h)
  by_contra nz

  -- Force a Euclidean remainder into this position using two operations.
  let c := -(C i i / C i j) - 1
  let D := C * transvection j i c * transvection i j 1
  have unit (a b : n) (h : a ≠ b) (s : R) : IsUnit (transvection a b s) :=
    (isUnit_iff_isUnit_det _).mpr (by simp [h])
  refine mi (cost D) ⟨U * (unit j i ne.symm c).unit * (unit i j ne 1).unit,
    by simp [D, C, Matrix.mul_assoc]⟩ ⟨i, ?_, j, ?_, ?_⟩
  · intro a hai
    funext b
    have xi := ih a hai i hai
    have xj := ih a hai j (lt_trans hai hij)
    suffices D a b = C a b by dsimp only [cost]; rw [this]
    by_cases hj : b = j
    · subst b
      simp [D, ne.symm, xi, xj]
    by_cases hi : b = i
    · subst b
      simp [D, ne, xi, xj]
    simp [D, hj, hi]
  · intro b hb
    have hbj : b ≠ j := fun h => (ne_of_lt hb) (congrArg w h)
    dsimp only [cost]
    by_cases h : b = i
    · subst b; simp
    simp [D, hbj, h, C]
  · dsimp only [cost]; rw [ite_eq_left hij, ite_eq_left hij]
    have e : D i j = C i i % C i j := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      simp [D, c, ne.symm]
      ring
    rw [e]
    exact EuclideanDomain.remainder_lt _ nz

/-- Triangularization by column operations. -/
theorem euclid (κ : n → ℤ) (A : Matrix n n R) :
    ∃ U : GL n R, ShiftGE κ κ 0 (A * U.val) := by
  let e := Fintype.equivFin n
  let w (i : n) : ℤ ×ₗ Fin (Fintype.card n) := toLex (κ i, e i)
  obtain ⟨U,h⟩ := triangle A w fun _ _ h => e.injective (congrArg (Prod.snd ∘ ofLex) h)
  exact ⟨U, fun i j hij => h i j (Prod.Lex.left _ _ (sub_neg.mp hij))⟩
