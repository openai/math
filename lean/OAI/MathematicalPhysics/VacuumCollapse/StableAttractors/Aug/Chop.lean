module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds -- internal
import Mathlib.Topology.MetricSpace.UniformConvergence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState

-- internal

/-!
# Spatial cutoffs and translations of augmented states

For localization arguments, e.g. in [V] M.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

public section
noncomputable section

open Torus

variable {c : Source.Config} (keep : Bool) {k : ℕ}

-- begin internal

private theorem op_map {A : D 3 → D 3} {C s t : ℝ}
    (h : (tor 3).Op s (tor 3) t A C) (h' : (tor 3).Op (s-1) (tor 3) (t-1) A C) (le : t ≤ s) :
    (level c).Op s (level c) t
      (fun x => (if keep then x.slots else 0, x.wave.map A)) ((if keep then 1 else 0) + C) := by
  have hw := Wave.Y.op_map (ι := ER.IdS) h h'
  constructor
  · intro x y hx hy
    refine Prod.ext ?_ (hw.add hx.snd hy.snd)
    cases keep <;> simp [State.slots]
  · intro z x hx
    refine Prod.ext ?_ (hw.smul z hx.snd)
    cases keep <;> simp [State.slots]
  · intro x r hx
    rw [add_mul]
    refine HScale.Bd.prod ?_ (hw.bd hx.snd)
    split
    · rw [one_mul]; exact hx.fst.lower le
    · rw [zero_mul]; exact HScale.bd_zero ..

-- end internal

/-! ## Multiplicative cutoffs -/

/-- Chop down the wave part by multiplication; retain slots or discard them. -/
@[expose] def chop (keep : Bool) (χ : X 3 → ℂ) (x : State c) : State c :=
  (if keep then x.slots else 0, x.wave.map (mulD (fc χ)))

/-- Level operator bound in terms of multiplier cost for `χ`. -/
theorem chop_op (c : Source.Config) (b : ℝ) (hl : |b| ≤ k) (hl' : |b - 1| ≤ k) :
    ∃ C : ℝ, ∀ {χ : X 3 → ℂ} {r}, CBdD k (fc χ) r →
      (level c).Op b (level c) b (chop keep χ) ((if keep then 1 else 0) + C * r) := /-impl-/ by
  obtain ⟨C, _, hC⟩ := op_mulD_cBd 3 k
  exact ⟨C, fun h => op_map keep (hC h hl) (hC h hl') le_rfl⟩

variable {χ : X 3 → ℂ}

theorem chop_op_test (c : Source.Config) (b : ℝ) (h : Test χ) :
    ∃ C, (level c).Op b (level c) b (chop keep χ) C := /-impl-/ by
  obtain ⟨k, hk⟩ := exists_nat_ge (max |b| |b - 1|)
  obtain ⟨_, hr⟩ := h.fast.cBdD k
  obtain ⟨_, ho⟩ := chop_op keep c b (le_of_max_le_left hk) (le_of_max_le_right hk)
  exact ⟨_, ho hr⟩

/-- Read off chopped data physically. -/
theorem chop_pair (hp : Per χ) (hc : Continuous χ) (hs : Summable (fc χ))
    (hk : 5 ≤ k) {x : State c} (hx : (level c).Has k x) (z : X 3) :
    (chop keep χ x).decode.pair z = χ z • x.decode.pair z := /-impl-/ by
  have key {v : D 3} (hv : Summable v) : syn (mulD (fc χ) v) z = χ z * syn v z := by
    rw [syn_mulD hs hv, syn_fc hp hc hs]; rfl
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : (Wave.Y ER.IdS).Has k x.wave := HScale.Has.snd hx
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact key ((hw.y1 i).tor_summable (by push_cast; linarith only [hk']))
  · exact key ((hw.y2 i).tor_summable (by push_cast; linarith only [hk']))

theorem chop_pair_test (h : Test χ) (hk : 5 ≤ k) {x : State c} (hx : (level c).Has k x) (z : X 3) :
    (chop keep χ x).decode.pair z = χ z • x.decode.pair z := /-impl-/
  chop_pair keep h.1 h.2.continuous ((h.has 5).tor_summable (by norm_num)) hk hx z

/-! ## Translations -/

/-- Shift wave data; leave slots alone. -/
@[expose] def shiftData (a : X 3) (x : State c) : State c :=
  (x.slots, x.wave.map (transD a))

theorem shiftData_pair (a z : X 3) (x : State c) :
    (shiftData a x).decode.pair z = x.decode.pair (z+a) := /-impl-/ by
  apply Prod.ext <;> funext i <;> exact congrFun (syn_transD a _) z

/-- Uniform boundedness (we only need a crude bound). -/
theorem shiftData_op (c : Source.Config) (s : ℝ) (a : X 3) :
    (level c).Op s (level c) s (shiftData a) 2 := /-impl-/ by
  rw [← one_add_one_eq_two]
  exact op_map true (op_transD _ a) (op_transD _ a) le_rfl

/-- Losing one order, a shift is close to the identity at a linear rate. -/
theorem shiftData_rate (c : Source.Config) (s : ℝ) (a : X 3) :
    (level c).Op (s+1) (level c) s (fun x => shiftData a x - x) (len a) := /-impl-/ by
  let u : D 3 := fun k => wave (lat k) a - 1
  have hm {r t : ℝ} (hrt : r - t = 1) : (tor 3).Op r (tor 3) t (u * ·) (len a) := by
    apply op_multiplier
    intro k
    rw [hrt, Real.rpow_one, mul_comm]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((abs_dot_le ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (len_le_br _) (len_nonneg _)
  have e : (fun x : State c => shiftData a x - x) = fun x => (0, x.wave.map (u * ·)) := by
    funext x
    refine Prod.ext (sub_self _) (Prod.ext ?_ ?_) <;>
      funext i k <;> exact (sub_one_mul ..).symm
  rw [e, ← zero_add (len a)]
  exact op_map false (hm (by ring)) (hm (by ring)) (le_add_of_nonneg_right zero_le_one)

variable {s : ℝ}

/-- Shift on bundled data. -/
@[expose] def shiftSpace (a : X 3) (x : (level c).Space s) : (level c).Space s :=
  ⟨shiftData a x.val, (shiftData_op c s a).has x.property⟩

open Filter Topology in
/-- Strong convergence to identity by density. -/
theorem shiftSpace_lim (x : (level c).Space s) :
    Tendsto (shiftSpace · x) (𝓝 0) (𝓝 x) := /-impl-/ by
  have uni : UniformEquicontinuous (shiftSpace (c := c) (s := s)) := by
    refine LipschitzWith.uniformEquicontinuous _ 2 fun a => LipschitzWith.of_dist_le_mul ?_
    intro y z
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    change (level c).norm s (shiftData a y.val - shiftData a z.val) ≤ _
    rw [← (shiftData_op ..).sub y.property z.property]
    exact (shiftData_op ..).norm_le (y.property.sub z.property)
  refine (uni.equicontinuous x).tendsto_of_mem_closure continuousWithinAt_id ?_
    ((level c).dense_fast s x)
  intro y hy
  change (level c).Fast y.val at hy
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => (shiftData_rate c s a).norm_le (hy _)) ?_
  simpa using (continuous_len.tendsto (0 : X 3)).mul_const ((level c).norm (s+1) y.val)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
