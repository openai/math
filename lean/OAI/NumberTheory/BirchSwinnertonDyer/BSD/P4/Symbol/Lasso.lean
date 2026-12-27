module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol

/-!
# Linearity of loops
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
open scoped _root_.Matrix

variable {V : Coeff}

lemma loop_smul (v : V.ι → ℚ) (r : ℚ) :
    Symbol.loop V (r • v) = r • Symbol.loop V v := by
  apply Symbol.ext
  · funext i
    simp [Symbol.arch_loop, Rat.smul_def]
  · funext p g
    have h : (fun i => ((r • v) i : ℚ_[p])) = (r : ℚ_[p]) • fun i => (v i : ℚ_[p]) := by
      funext i; simp
    rw [Symbol.z_smul, Pi.smul_apply, Pi.smul_apply, Symbol.z_loop, Symbol.z_loop,
      h, Matrix.mulVec_smul, ← smul_sub, Rat.cast_smul_eq_qsmul]

lemma loop_sub (v w : V.ι → ℚ) : loop V (v - w) = loop V v - loop V w := by
  apply Symbol.ext
  · funext i; simp [arch_loop]
  · funext p g
    have h : (fun i => ((v - w) i : ℚ_[p])) =
        (fun i => (v i : ℚ_[p])) - (fun i => (w i : ℚ_[p])) := by
      funext i; simp
    rw [z_sub, Pi.sub_apply, Pi.sub_apply, z_loop, z_loop, z_loop, h, Matrix.mulVec_sub]
    abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
