module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Matinee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Niche

/-!
# A single drawer-family's line and flags
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Arith Selection

variable {K : LabelKit} {σ : Script K} {B : Base} [HaveSun] [Full B.R]
variable {F : Regs K.groupoid B.R}

/-- Generic flags and node energy on registers in a strong extension, including evaluation
samples, at a positive squared multiplier `k`.
No raw hypotheses here; consumed with both Gala measurements at every time. -/
structure Spectacle (P : Run B σ F) (E : Set Nat.Primes)
    (r : Lab K → ℝ) (k : PosReal) : Prop extends P.Fired E r k where
  mass (i) : dist (P.shot i) 0 ^ 2 = k.val * σ.shots.mass i
  stage {p} (hp : p ∈ E) : Daylight (P.casting p) r k
  seat {p} (hp : p ∈ E) (e : (B.prime p).Eval) :
    Daylight (P.castEval e) r k

variable {E : Set Nat.Primes} {o : Loom K}

theorem Matinee.spectacle {P : Swatch B o σ} (h : Matinee P E) (t) :
    Spectacle (P.tape.run t) E o.rate t :=
  ⟨h.table.tape.toFired.run h.table.stage t, h.strike t, h.stage t, h.seat t⟩

variable {S : Script finiteKit} {R : RateAtlas K}

/-- Restrict a physical run to one rate slot. -/
def shellRun (P : Run B (S.multi R) F) (w : PosReal) :
    Run B S (F.pull (R w).sg) where
  line A := P.line (R w A)
  sample i := P.sample (w, i)
  shot i := P.shot (w, i)

variable {r : Lab finiteKit → ℝ} {rK : Lab K → ℝ} {k w : PosReal}


theorem Spectacle.shell {P : Run B (S.multi R) F}
    (h : Spectacle P E rK k) (hr : ∀ A, rK (R w A) = w * r A) :
    Spectacle (shellRun P w) E r (k*w) where
  lines := {
    rail := h.lines.rail.pull _
    speed A := by
      change _ = k.val * w.val * _
      rw [mul_assoc, ← hr]
      exact h.lines.speed _
    gaussian A := h.lines.gaussian _
    clear A := h.lines.clear _
  }
  smooth hp i := h.smooth hp (w,i)
  sampleGaussian hp e i := h.sampleGaussian hp e (w,i)
  shotGaussian i := h.shotGaussian (w,i)
  height i b hb := by
    change (_ : EReal) ≤ (k.val * w.val * b : ℝ)
    rw [mul_assoc]
    exact h.height (w,i) _ ⟨b,hb,rfl⟩
  mass i := by
    change _ = k.val * w.val * _
    rw [mul_assoc]
    exact h.mass (w,i)
  stage hp := (h.stage hp).niche hr
  seat hp e := (h.seat hp e).niche hr



theorem Spectacle.dilate_line {P : Run B σ F} (h : Spectacle P E rK k)
    (A : Lab K) (t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    P.line A (z*t) = dilate z (P.line A t) := by
  have s := h.lines.rail.line A
  refine IsRadialPoint.eq ⟨?_,?_⟩ hz
  · rw [← h.lines.rail.zero A,s (z*t) 0,s t 0]
    simp [abs_mul,abs_of_nonneg hz,mul_assoc]
  · rw [← h.lines.rail.zero A,s (z*t) t,s t 0, ← sub_one_mul, abs_mul, sub_zero,mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

