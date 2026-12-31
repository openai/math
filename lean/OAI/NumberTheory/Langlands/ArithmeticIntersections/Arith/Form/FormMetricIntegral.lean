module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormComponentTopology

/-! Closedness of integrality and continuity of poles. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q : R.G}

theorem continuous_pole (f : Mor P Q) :
    Continuous (fun t : Form P × Form Q => t.1.pole t.2 f) := by
  let a (t : Form P × Form Q) : EReal := t.1.deg
  let b (t : Form P × Form Q) := -(t.1.bip t.2).d f.graph
  have ha : Continuous a := continuous_coe_real_ereal.comp (continuous_deg.comp continuous_fst)
  have hb : Continuous b := ((continuous_d _).comp uniformContinuous_bip.continuous).neg
  change Continuous (fun t => (a t + b t).toENNReal)
  apply Continuous.ereal_toENNReal
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (EReal.continuousAt_add (p := (a t, b t)) (.inl (EReal.coe_ne_top _))
    (.inl (EReal.coe_ne_bot _))).comp (f := fun x => (a x, b x)) (x := t)
      (ha.prodMk hb).continuousAt

theorem isClosed_integral (f : Mor P Q) :
    IsClosed {t : Form P × Form Q | t.1.Integral t.2 f} := by
  simp only [← pole_eq_zero]
  exact isClosed_eq (continuous_pole _) continuous_const

instance : OrderClosedTopology (Form P) where
  isClosed_le' := by simpa only [← le_iff] using isClosed_integral (aid P)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
