module

public import OAI.NumberTheory.ABC.Rational.Base
public import OAI.NumberTheory.ABC.Effective.Params
import OAI.NumberTheory.ABC.Effective.Bounds

/-!
# Target case

Package a hypothetical violation of the strong inequality at large height,
together with parameters for the rational digit forms (`Param`) and the
one-target criterion (`Params`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational

/-- One target, scales chosen. -/
structure Case extends Params where
  ε : ℝ
  t : Triple
  εpos : 0 < ε
  εle : ε ≤ 1 / 100
  init : 40 ≤ ε * Real.log s
  H_target : H = t.H
  deficit : t.R ≤ (1 - 100 * ε) * t.H

namespace Case
variable (C : Case)

def param : Param where
  eps := C.ε
  s := C.s
  k := C.k
  epos := C.εpos
  ele := C.εle
  sbig := C.init
  klim := by exact (pow_le_pow_right₀ C.one_le_s (by decide : 10 ≤ 300)).trans C.s_pow

lemma bad : C.param.Bad C.t := by
  refine ⟨?_, C.deficit⟩
  rw [← C.H_target]
  refine le_trans ?_ (C.k_pow_le.trans C.X_le_H)
  exact pow_le_pow_right₀ C.one_le_k (by decide)

end Case
end OAI.NumberTheory.ABC.Effective.Rational
