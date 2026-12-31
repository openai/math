module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTriDiag
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic

/-!
# Principal symbols in AP

Depth coefficient has a fixed projector part plus depth times a regular
matrix. At a depth graph the full speed criterion appears.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

public section

namespace State
variable (s : State) (w l : ℝ)

lemma symbol_add (ξ η : Row) :
    s.symbol w l (ξ + η) = s.symbol w l ξ + s.symbol w l η := by
  simp only [symbol, pair_add_left, Pi.add_apply, Complex.add_re, symBlock_add]

lemma symbol_smul (r : ℝ) (ξ : Row) :
    s.symbol w l (r • ξ) = r • s.symbol w l ξ := by
  simp only [symbol, pair_real_smul_left, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Complex.real_smul, symBlock_smul]

lemma Z_depth : s.Z w 3 = w * s.Zw w := by
  rw [Zw, mul_neg, ← neg_mul]; rfl

lemma Y_depth : s.Y w l 3 = w * s.Yw w l := by
  simp only [Y, rc, flip, quad_3, Z_depth, map_mul, Complex.conj_ofReal, Yw, X]
  rw [show basis 0 3 = 0 from rfl]; ring

lemma speed_zero : s.speed 0 l = 0 := by
  simp [speed, Y_depth, Z_depth]

lemma pair_Y_v (d t : ℝ) :
    (pair (quad d 0 0 t) (s.Y w l)).re = d * l⁻¹ + t * (s.Y w l 3).re := by
  simp only [pair, quad_0, quad_1, quad_2, quad_3, Y_0,
    zero_mul, add_zero, ← Complex.ofReal_inv, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma pair_Z_v (d t : ℝ) :
    pair (quad d 0 0 t) (s.Z w) = t * s.Z w 3 := by
  simp [pair]

lemma symbol_vw (d t : ℝ) :
    s.symbol w l (quad d 0 0 t) =
      symBlock t (d * l⁻¹ + t * (s.Y w l 3).re) (t * s.Z w 3) := by
  rw [symbol, quad_3, Complex.ofReal_re, pair_Y_v, pair_Z_v]

end State

variable (e w l : ℝ) (s : State)

lemma coLeg_v : coLeg e 0 = quad 1 0 0 0 := by simp [coLeg, covector]
lemma coLeg_w : coLeg e 3 = quad 0 0 0 1 := by simp [coLeg, covector]

lemma apLaw_dom : ((e, w, l), s) ∈ apLaw.dom ↔ s.Good w l := Iff.rfl

lemma apLaw_A (i : Fin 4) :
    apLaw.A i ((e, w, l), s) = s.symbol w l (coLeg e i) := rfl

lemma apLaw_A0 :
    apLaw.A 0 ((e, w, l), s) = State.symBlock 0 l⁻¹ 0 := by
  rw [apLaw_A, coLeg_v]
  simpa using s.symbol_vw w l 1 0

private lemma A3 :
    apLaw.A 3 ((e, w, l), s) =
      State.symBlock 1 (s.Y w l 3).re (s.Z w 3) := by
  rw [apLaw_A, coLeg_w]
  simpa using s.symbol_vw w l 0 1

lemma apLaw_A3 :
    apLaw.A 3 ((e, w, l), s) =
      State.symBlock 1 0 0 + w • s.conRad w l := by
  rw [A3, State.Y_depth, State.Z_depth, State.conRad, ← State.symBlock_smul,
    ← State.symBlock_add]
  simp [Complex.real_smul]

lemma apLaw_graph (d : ℝ) :
    apLaw.graph d ((e, w, l), s) =
      State.symBlock 1 ((s.Y w l 3).re - d / l) (s.Z w 3) := by
  rw [Law.graph, A3, apLaw_A0, sub_eq_add_neg, ← neg_smul, ← State.symBlock_smul,
    ← State.symBlock_add]
  simp [sub_eq_add_neg, div_eq_mul_inv]

variable {s w l} {d : ℝ}

lemma State.lt_speed (hl : 0 < l) :
    d < s.speed w l ↔ Complex.normSq (s.Z w 3) < (s.Y w l 3).re - d / l := by
  rw [State.speed, mul_comm, ← div_lt_iff₀ hl, lt_sub_comm]

lemma State.le_speed (hl : 0 < l) :
    d ≤ s.speed w l ↔ Complex.normSq (s.Z w 3) ≤ (s.Y w l 3).re - d / l := by
  rw [State.speed, mul_comm, ← div_le_iff₀ hl, le_sub_comm]

lemma apLaw_timely (h : s.Good w l) (hs : d < s.speed w l) :
    apLaw.Timely d ((e, w, l), s) := by
  refine ⟨h, ?_⟩
  rw [apLaw_graph]
  intro v
  exact State.symBlock_pos v zero_lt_one (by simpa using (State.lt_speed h.1).mp hs)

lemma apLaw_graph_nonneg (hl : 0 < l) (hs : d ≤ s.speed w l) (v) :
    0 ≤ apLaw.H (apLaw.graph d ((e, w, l), s) v) v := by
  rw [apLaw_graph]
  have hy := (State.le_speed hl).mp hs
  exact State.symBlock_nonneg v zero_le_one ((Complex.normSq_nonneg _).trans hy)
    (by simpa using hy)

lemma apLaw_A0_nonneg (w : ℝ) (s : State) (hl : 0 < l) (v) :
    0 ≤ apLaw.H (apLaw.A 0 ((e, w, l), s) v) v := by
  rw [apLaw_A0]
  exact State.symBlock_nonneg v le_rfl (inv_nonneg.mpr hl.le) (by simp)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
