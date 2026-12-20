module
public import OAI.NumberTheory.EllipticRank.Low.Tune

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale}
namespace Tune

variable {t : Tune G L} {A B : G.R} {x y : L.R}

theorem Fix.eq (h : t.Fix A x) (k : t.Fix B y) (e : A = B) : x = y := by
  subst B; unfold Fix at *; rtrop
theorem Span.eq (h : t.Span A x) (k : t.Span B y) (e : A = B) : x = y := by
  subst B; unfold Span at *; rtrop

theorem Fix.le (h : t.Fix A x) (k : t.Fix B y) (e : A ≤ B) : x ≤ y := by
  unfold Fix at *
  rtrop [t.le]
theorem Span.le (h : t.Span A x) (k : t.Span B y) (e : A ≤ B) : x ≤ y :=
  Fix.le (t := t) h k (by gcongr; exact t.pos.le)

theorem fix0 (t : Tune G L) : t.Fix 0 0 := by unfold Fix; rtrop [t.le]
theorem fix1 (t : Tune G L) : t.Fix 1 1 := by unfold Fix; rtrop [t.le]
theorem fix2 (t : Tune G L) : t.Fix 2 2 := by unfold Fix; rtrop [t.le]
theorem fix3 (t : Tune G L) : t.Fix 3 3 := by unfold Fix; rtrop [t.le]

theorem Fix.add (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A+B) (x+y) := by
  unfold Fix at *
  rtrop [t.le]

theorem Fix.sub (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A-B) (x-y) := by
  unfold Fix at *
  rtrop [t.le]

theorem Fix.mul (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A*B) (x*y) := by
  unfold Fix at *
  have m : L.Mod A.val := by rtrop
  have n : L.Mod B.val := by rtrop
  rw [Scale.R.val_mul]
  rw [← Scale.res_eq h, ← Scale.res_eq k, ← Scale.res_mul m n]
  rtrop

theorem Fix.max (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (max A B) (max x y) := by
  unfold Fix at *
  rtrop [t.le]

theorem Fix.min (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (min A B) (min x y) := by
  unfold Fix at *
  rtrop [t.le]

theorem Fix.half (h : t.Fix A x) : t.Fix (A/2) (x/2) := by
  unfold Fix at *
  rtrop [t.le]

theorem Fix.times (h : t.Fix A x) (k : t.Span B y) : t.Span (A*B) (x*y) := by
  rw [Span,mul_div_assoc]
  exact h.mul k

theorem fix_res (t : Tune G L) {a : ℝˢ} (m : L.Mod a) : t.Fix (G.res a) (L.res a) := by
  unfold Fix; rtrop [t.le]

theorem lift_fix (t : Tune G L) (x : L.R) : ∃ A, t.Fix A x :=
  ⟨_, by simpa using t.fix_res (a := x.val) (by rtrop)⟩

end Tune
