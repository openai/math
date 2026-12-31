module

public import OAI.ArithmeticGeometry.Langlands.FF.ThetaLog
public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import OAI.NumberTheory.Langlands.Tilt.Kummer

/-!
# Galois action on t
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {I : Region}

lemma smul_logTeich (g : Gp p) {x : Tilt p (Cp p)} (hx : ‖x - 1‖ < 1) :
    g • logTeich p I x = logTeich p I (g • x) :=
  map_logTeich hx

lemma logTeich_epsPow (u : ℤ_[p]) :
    logTeich p I (Tilt.epsPow p u) = (u : ℚ_[p]) • t p (Cp p) I := by
  refine PadicInt.denseRange_natCast.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact continuous_iff_continuousAt.mpr fun a =>
      (continuousAt_logTeich (near_one_of_sharp (x := Tilt.epsPow p a) (by simp))).comp
        (Tilt.continuous_epsPow _).continuousAt
  · fun_prop
  · intro n
    rw [Tilt.epsPow_natCast, ← eps_cp, logTeich_pow eps_near, logTeich_eps, PadicInt.coe_natCast,
      Algebra.smul_def, map_natCast]

lemma smul_t (g : Gp p) :
    g • t p (Cp p) I = cycloQ ℚ_[p] p g • t p (Cp p) I := by
  rw [← logTeich_eps, smul_logTeich g eps_near, eps_cp, Tilt.smul_eps, logTeich_epsPow]
  rw [← eps_cp, logTeich_eps]
  rfl

end OAI.ArithmeticGeometry.Langlands.FF
