module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Regular

/-! Test flag tensor. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestF
open Sheet NFlag

variable {W : Coh} [W.Metric] [W.TensorCompat] [BackAPI] [W.Strict]
variable {A B : W.C.Ob} {x y : W.G.Back.NFlag}

@[wt] theorem rr (hx : W.TestF A x) (b : W.Neutral B) :
    W.TestF (A * B) (x.rr (W.H B)) := by
  refine ⟨⟨?_, fun t => ?_⟩, (push_rr ..).simple hx.host hx.simple⟩
  · rw [host_rr, hx.host, H_mul]
  · rw [cut_rr]
    exact (hx.free t).mul b.free_full

@[wt] theorem ll (hy : W.TestF B y) (a : W.Neutral A) :
    W.TestF (A * B) (y.ll (W.H A)) := by
  refine ⟨⟨?_, fun t => ?_⟩, (push_ll ..).simple hy.host hy.simple⟩
  · rw [host_ll, hy.host, H_mul]
  · rw [cut_ll]
    exact a.free_full.mul (hy.free t)

@[wt] theorem mul (hx : W.TestF A x) (hy : W.TestF B y) : W.TestF (A * B) (x * y) := by
  rw [mul_def, hx.host, hy.host]
  exact (hx.rr hy.neutral).add (hy.ll hx.neutral)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestF
