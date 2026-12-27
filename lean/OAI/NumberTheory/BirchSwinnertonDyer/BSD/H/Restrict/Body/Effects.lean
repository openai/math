module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Repr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show

/-! # Effects for showcases -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

/-- Unit cost bound (for nonnegative scores). -/
def Cheap (f : Score X) (M : ℝ) : Prop :=
  A.h (A.point f) ≤ ↑(f.trace * M)

/-- Local similarity after running at duration α. -/
def Similar (f g : Score X) (v : V) (α err : ℝ) : Prop :=
  dist (A.R v (scale α (A.point f))) (A.R v (scale α (A.point g))) ≤
    α * err * Real.sqrt (size (⊤ : X))


variable {f : Score X}
theorem cheap_mono (hf : 0 ≤ f) : Monotone (A.Cheap f) := by
  let := A.cut_complete
  have hn : 0 ≤ f.trace := by
    by_cases h : f.L1
    · simpa using Score.trace_mono (by simp) h hf
    · exact (MeasureTheory.integral_undef h).ge
  intro x y hxy hx
  unfold Cheap at *
  exact hx.trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hxy hn))

def effects (jump : V → ℝ) : Primary.Effects X V where
  weight := wt
  weight_nonneg v := (A.ar.wt_pos v).le
  jump := jump
  cheap := A.Cheap
  cheap_mono := A.cheap_mono
  similar := A.Similar

variable (jump : V → ℝ)

@[simp] theorem effects_jump : (A.effects jump).jump = jump := rfl
@[simp] theorem effects_weight : (A.effects jump).weight = wt := rfl
@[simp] theorem effects_cheap : (A.effects jump).cheap = A.Cheap := rfl
@[simp] theorem effects_similar : (A.effects jump).similar = A.Similar := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
