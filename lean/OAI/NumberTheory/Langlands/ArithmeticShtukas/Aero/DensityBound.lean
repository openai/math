module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Density
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Uniform density bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable (b : Spark g) (r s : g.d.Leg → ℝ)

lemma light_atTurn (j) :
    light (b.atTurn s) j = light b j * Real.exp (g.clock.extend s j.1) := by
  unfold light
  simp only [Spark.atTurn_face, Spark.atTurn_colors]
  exact g.clock.polar_shift ..

lemma continuous_light : Continuous (fun s => light (b.atTurn s)) := by
  unfold light
  simp only [Spark.atTurn_face, Spark.atTurn_colors]
  change Continuous (fun s => g.clock.polar (fun a : b.face => g.clock.shift s (b.colors a)) 1)
  exact g.clock.continuous_polar
    (continuous_pi (fun _ => g.clock.continuous_shift.comp (continuous_id.prodMk continuous_const)))
    continuous_const

namespace Meter

variable (m : Meter) (y x : Spark g)

lemma shift : m.rho (r + s) (y.atTurn s) (x.atTurn s) = m.rho r y x := by
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    g.clock.lenRR_add_shift _ _ ?_
  intro j
  simp [light_atTurn, add_mul, mul_assoc]

lemma mul_amp : m.rho r y x = g.amp r * g.amp r * m.rho 0 y x := by
  rw [Config.amp, ← mul_inv, Real.mul_self_sqrt (g.clock.vol_pos _).le]
  simp only [rho, Finset.mul_sum, ClockData.lenRR_real, ClockData.vol_zero,
    inv_one, one_mul, div_eq_inv_mul]

lemma continuous_shift : Continuous (fun s => m.rho r y (x.atTurn s)) := by
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    g.clock.continuous_lenRR continuous_const ?_
  refine Continuous.add ?_ continuous_const
  exact (continuous_light x).const_smul (_ : ℝ)

lemma bound (q p : Pole g K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t) (_ : Legal q p t) (v : Vista g K),
      m.rho v.r (q.atLag t.l y) (p.atLag t.k x) / (q.amp t.l v * p.amp t.k v) ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -1) (b := 1)).bddAbove_image
    (g.continuous_amp.mul (m.continuous_shift 0 y x)).continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right ..), fun t ht v => le_trans ?_ (le_max_left ..)⟩
  let δ := p.lag t.k - q.lag t.l
  have hδ : δ ∈ Set.Icc (-1) 1 := by
    have hh : ∀ i, |δ i| ≤ 1 := by
      rintro (i | i)
      · simp [δ, Pole.lag]
      · simpa [δ, Pole.lag, Extreme.Station.δ, Extreme.Station.time] using (ht.gap i).le
    exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩
  have hr := m.shift (v.r - q.lag t.l) (q.lag t.l) y (x.atTurn δ)
  rw [sub_add_cancel, Spark.atTurn_atTurn, show δ + q.lag t.l = _ from sub_add_cancel ..] at hr
  unfold Pole.atLag Pole.amp
  rw [hr, m.mul_amp]
  have : g.amp δ * m.rho 0 y (x.atTurn δ) ≤ C := hC ⟨δ,hδ,rfl⟩
  refine le_trans (le_of_eq ((div_eq_iff (mul_ne_zero
    (g.amp_pos _).ne' (g.amp_pos _).ne')).mpr ?_)) this
  rw [show v.r - q.lag t.l = v.r - p.lag t.k + δ from (sub_add_sub_cancel ..).symm, g.amp_add]
  ring

end Meter
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
