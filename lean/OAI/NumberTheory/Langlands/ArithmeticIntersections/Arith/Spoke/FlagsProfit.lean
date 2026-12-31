module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flags
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Profit convergence for scored tilts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


open Step

namespace Spoke

open scoped NNReal

variable [∀ i, Coherent (R i)] [Coherent S] (a : Spoke p)

def tilt (fs : a.Flags) (k) := (a.side k).tilt (a.flags fs k)

theorem pay (fs : a.Flags) :
    ∃ (J : List a.stage.Test) (c : ℝ), ∀ k y,
      a.tilt fs k y = (a.side k).d y + ↑(Stage.bonus J (a.pin k) y - c * rk y) := by
  obtain ⟨J,c,h⟩ := Stage.pay fs
  refine ⟨J,c,?_⟩
  intro k y
  rw [tilt, flags, Bundle.tilt, Degree.add_apply, h, Bundle.degree_apply]

theorem tendsto_profit (fs : a.Flags) (t : ℝ) :
    Tendsto (fun i => (a.tilt fs (some i)).profit t) U.f (𝓝 ((a.tilt fs none).profit t)) := by
  obtain ⟨J,c,h⟩ := a.pay fs
  have e k : ((a.tilt fs k).profit t : EReal) =
      (a.side k).tiltSup (J.map fun q => (q.1, q.2.val k)) (t+c) := by
    rw [Degree.coe_profit, Bundle.tiltSup_eq_bonus]
    refine iSup_congr fun y => ?_
    rw [Degree.net, h, add_sub_assoc, ← EReal.coe_sub]
    have g : Stage.bonus J (a.pin k) y - (t+c) * rk y =
         (a.side k).bonus (J.map fun q => (q.1, q.2.val k)) (t+c) y := by
      rw [Bundle.bonus, List.map_map]; rfl
    rw [← g, add_comm t c, add_mul, ← sub_sub]
  rw [← EReal.tendsto_coe]
  simp_rw [e]
  exact a.bridge.tendsto_tiltSup J
    (X := fun q i => q.2.val (some i)) (Y := fun q => q.2.val none)
    (c := fun q _ => q.1) (d := fun q => q.1) (fun q => q.2.property)
    (fun _ => tendsto_const_nhds) tendsto_const_nhds

theorem tendsto_bonus (J : List a.stage.Test) :
    Tendsto (fun i => Stage.bonus J (a.pin (some i)) ⊤) U.f
      (𝓝 (Stage.bonus J (a.pin none) ⊤)) := by
  induction J with
  | nil => exact tendsto_const_nhds
  | cons q J ih =>
    have h := Bridge.Cut.tendsto_rk q.2.property
    simp only [Stage.bonus, List.map_cons, List.sum_cons, inf_top_eq] at ih ⊢
    exact (tendsto_const_nhds.mul h).add ih

theorem tendsto_total (fs : a.Flags) :
    Tendsto (fun i => (a.tilt fs (some i)).total) U.f (𝓝 (a.tilt fs none).total) := by
  obtain ⟨J,c,h⟩ := a.pay fs
  have e k : (a.tilt fs k).total = (a.side k).deg +
      (Stage.bonus J (a.pin k) ⊤ - c * rk (⊤ : (a.side k).Cut)) := by
    rw [← EReal.coe_eq_coe_iff, Degree.coe_total, h, Bundle.d_top, EReal.coe_add]
  simp_rw [e]
  exact a.bridge.tendsto_deg.add
    ((a.tendsto_bonus J).sub (tendsto_const_nhds.mul a.bridge.Cut_top.tendsto_rk))

end Spoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
