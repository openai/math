module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerology of the torus model and its β coding.

In coordinates upstairs the unstable direction expands by beta, a
quadratic unit, and the lattice contains (1,1); this allows recentering by a
digit each step, without needing a Markov partition. There's also a second
lattice shift near a half-integer for handling seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane

set_option autoImplicit false

noncomputable section
@[expose] public section

def beta : ℝ := 501 + Real.sqrt 251000

def r : ℝ := 1002 - beta

abbrev Pt := ℝ × ℝ

def A : Pt →L[ℝ] Pt :=
  (beta • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

def e : Pt := (1, 1)
def f : Pt := ((beta - 1) / 2, (r - 1) / 2)

def shift (m n : ℤ) : Pt := (m : ℝ) • e + (n : ℝ) • f
def Lattice (p : Pt) : Prop := ∃ m n : ℤ, shift m n = p

/-- Two separated marker places (horizontal rectangles). -/
def marker (digit : ℝ) : Set Pt :=
  Set.Icc (-2) 2 ×ˢ Set.Icc (-digit - 4) (-digit + 4)

theorem beta_add_r : beta + r = 1002 := by unfold r; ring

theorem beta_mul_r : beta * r = 1 := by
  unfold r beta
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 251000)]

theorem beta_bounds : (1002:ℝ) - 1/1000 < beta ∧ beta < 1002 := by
  have h₁ : 501 - 1/1000 < Real.sqrt 251000 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h₂ : Real.sqrt 251000 < 501 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold beta
  constructor <;> linarith

theorem r_pos : 0 < r := sub_pos.mpr beta_bounds.2

theorem r_lt : r < 1/1000 := sub_lt_comm.mp beta_bounds.1

theorem A_apply (p : Pt) : A p = (beta * p.1, r * p.2) := rfl

theorem shift_apply (m n : ℤ) :
    shift m n = ((m:ℝ) + n * ((beta - 1) / 2), (m:ℝ) + n * ((r - 1) / 2)) := by
  unfold shift e f
  simp

theorem shift_add (m₁ n₁ m₂ n₂ : ℤ) :
    shift (m₁ + m₂) (n₁ + n₂) = shift m₁ n₁ + shift m₂ n₂ := by
  unfold shift
  rw [Int.cast_add, Int.cast_add, add_smul, add_smul]
  exact add_add_add_comm _ _ _ _

theorem shift_neg (m n : ℤ) : shift (-m) (-n) = -shift m n := by
  simp [shift, add_comm]

theorem A_e : A e = e + (2 : ℝ) • f := by
  rw [A_apply]
  ext <;> simp [e,f] <;> ring

theorem A_f : A f = (500 : ℝ) • e + (1001 : ℝ) • f := by
  rw [A_apply]
  have h := beta_mul_r
  ext <;> simp [f,e] <;> unfold r at * <;> linarith only [h]

theorem A_shift (m n : ℤ) :
    A (shift m n) = shift (m + 500*n) (2*m + 1001*n) := by
  unfold shift
  rw [map_add, map_smul, map_smul, A_e, A_f]
  push_cast
  ext <;> simp <;> ring

theorem Lattice.add {p q : Pt} (hp : Lattice p) (hq : Lattice q) :
    Lattice (p + q) := by
  obtain ⟨m,n,rfl⟩ := hp
  obtain ⟨a,b,rfl⟩ := hq
  exact ⟨_, _, shift_add m n a b⟩

theorem Lattice.neg {p : Pt} (hp : Lattice p) : Lattice (-p) := by
  obtain ⟨m,n,rfl⟩ := hp
  exact ⟨_, _, shift_neg m n⟩

theorem Lattice.image {p : Pt} (hp : Lattice p) : Lattice (A p) := by
  obtain ⟨m,n,rfl⟩ := hp
  exact ⟨_, _, (A_shift m n).symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane
