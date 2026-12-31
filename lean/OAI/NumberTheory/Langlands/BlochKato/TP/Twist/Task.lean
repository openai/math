module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Witness

/-!
# Task list for dial induction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}

/-- A split to certify, using d+2 cells. -/
structure SplitSpec (μ : Type) where
  u : Poly μ
  v : Poly μ
  r : ℚ
  d : ℕ
  hu : Good u
  hv : Good v
  hn : u + v ≠ 0
  pos : 0 < r

namespace SplitSpec

variable (s : SplitSpec μ)

def x := s.u + s.v

lemma hx : Good s.x := ⟨s.hu.1.add s.hv.1, s.hn⟩

def step := s.r / (s.d + 2)

lemma step_pos : 0 < s.step := div_pos s.pos (by positivity)

def lo (i : ℕ) := i * s.step
def hi (i : ℕ) := (((s.d + 1 : ℕ) : ℚ) - i) * s.step

lemma lo_nonneg (i) : 0 ≤ s.lo i := mul_nonneg (Nat.cast_nonneg _) s.step_pos.le
lemma hi_nonneg {i} (h : i ≤ s.d + 1) : 0 ≤ s.hi i :=
  mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) s.step_pos.le

lemma lo_succ (i) : s.lo (i + 1) = s.lo i + s.step := by simp [lo, add_mul]
lemma hi_succ (i) : s.hi i = s.hi (i + 1) + s.step := by
  unfold hi; push_cast; ring

lemma last : s.lo (s.d + 2) = s.r := by
  unfold lo step
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

lemma hi_eq (i) : s.r - s.lo (i + 1) = s.hi i := by
  rw [← s.last]; unfold hi lo; push_cast; ring

def toll : Base μ :=
  fee (s.r + (s.step : ℝ) * max (h s.u) (h s.v))
    ((s.step : ℝ) • (width s.u ⊔ width s.v))

def cell (i : ℕ) : Stamp μ :=
  (s.toll, atom s.u (s.lo i) + atom s.v (s.hi i))

def aim (k : ℕ) : Aim μ :=
  ⟨press s.x s.r, s.cell, Finset.range (k + 1), Finset.Icc k (s.d + 1)⟩

def span (F : Frame g mass) (u : Mark μ) (J : Finset ℕ) :=
  J.sup (fun i => F.atMark (u + mark (s.cell i)))

end SplitSpec

inductive Task (μ : Type)
  | token (a : Factor μ)
  | translate (i : μ) (r : ℝ) (hr : 0 ≤ r)
  | dial (s : SplitSpec μ) (k : Fin (s.d + 2))

namespace Task

def aim : Task μ → Aim μ
  | .token a => .single (press a.f a.r)
  | .translate i r _ => .single (post (point i r))
  | .dial s k => s.aim k

def weight : Task μ → ℕ
  | .token _ => 1
  | _ => 2

lemma vol_target [Finite μ] (d : Task μ) (c : Context A μ) :
    vol (c.move d.aim.target.1) = vol c := by
  cases d with
  | token | dial => exact congrArg vol (Context.move_zero c)
  | translate => exact vol_point c _ _

end Task
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
