module

public import Mathlib
public import OAI.MathematicalPhysics.NewtonianGravity.One
public import OAI.MathematicalPhysics.NewtonianGravity.One.Units

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

open OAI.MathematicalPhysics.NewtonianGravity (V Config Phase Mass)
open OAI.MathematicalPhysics.NewtonianGravity (VF endFilter_of_ne_top)

namespace OAI.MathematicalPhysics.NewtonianMotion

/-- Collision-free Newtonian motion in units with G = 1. The state consists
of positions and velocities. The diagonal summand vanishes. -/
def IsNewtonianMotion {n d : ℕ} (m : Mass (Fin n)) (z : Phase (Fin n) d)
    (I : Set ℝ) (f : ℝ → Phase (Fin n) d) : Prop :=
  f 0 = z ∧ ∀ t ∈ I, Function.Injective (f t).1 ∧
    HasDerivAt f ((f t).2, fun i =>
      ∑ j, m j • ((‖(f t).1 j - (f t).1 i‖ ^ 3)⁻¹ • ((f t).1 j - (f t).1 i))) t

theorem motion_of_times {n d : ℕ} (m : Mass (Fin n)) {z : Phase (Fin n) d}
    {I : Set ℝ} (h : I ⊆ (m.vf d).times z) :
    IsNewtonianMotion m z I (fun t => (m.vf d).flow t z) :=
  ⟨(m.vf d).flow_zero z, fun _ ht =>
    ⟨(m.vf d).flow_mem (h ht), (m.vf d).hasDerivAt_flow (h ht)⟩⟩

theorem all_times_of_complete {n d : ℕ} (m : Mass (Fin n)) {z : Phase (Fin n) d}
    (h : ∀ s, (m.vf d).life s z = ⊤) : univ ⊆ (m.vf d).times z := by
  intro t _
  rw [(m.vf d).mem_times_iff]
  exact ⟨by rw [VF.Tplus, h]; exact ENNReal.ofReal_lt_top,
    by rw [VF.Tminus, h]; exact ENNReal.ofReal_lt_top⟩

/-- Up to five bodies, almost every initial state admits a global solution. -/
theorem almostEverywhereComplete {n d : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 5)
    (hd : d = 2 ∨ d = 3) (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f := by
  have h := (NewtonianGravity.One.thresholds.anyMass (m := m) (l := .lab) hn hd hm trivial).ae_complete hn'
  rw [m.vol_lab (by omega), Measure.ae_ennreal_smul_measure_eq (NewtonianGravity.Mass.Pos.scaling_pos hm d).ne'] at h
  exact h.mono fun _ hz => ⟨_, motion_of_times m (all_times_of_complete m hz)⟩

/-- From six bodies on, escape to infinity at a finite time T occurs
on a set of positive Lebesgue measure, with T in any prescribed interval. -/
theorem positiveVolumeEscape {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    0 < volume {z : Phase (Fin n) d | ∃ T ∈ Ioo a b, ∃ f,
      IsNewtonianMotion m z (Ico 0 T) f ∧
      Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop} := by
  have h := (NewtonianGravity.One.thresholds.anyMass (m := m) (l := .lab) (by omega) hd hm trivial).pos_explosive
    hn .future a b ha hab
  rw [m.vol_lab (by omega), Measure.smul_apply, smul_eq_mul] at h
  refine lt_of_lt_of_le (pos_of_mul_pos_right h zero_le) (measure_mono ?_)
  rintro z ⟨⟨_, hfin, hlim⟩, hT⟩
  refine ⟨_, hT, _, motion_of_times m ?_, ?_⟩
  · intro t ht
    exact ((m.vf d).time_mem_times_of_finite hfin ht.1).mpr ht.2
  · rw [VF.endFilter, endFilter_of_ne_top hfin] at hlim
    exact hlim

end OAI.MathematicalPhysics.NewtonianMotion
