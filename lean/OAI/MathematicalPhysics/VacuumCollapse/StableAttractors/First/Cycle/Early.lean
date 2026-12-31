module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.CycleSphere
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Before the cap

At a spherical solution we work up to (and on) the future horizon,
the boundary of the cone for the cap command (see `lip`). Here
`Early` means strictly before this boundary.
-/

@[expose] public section

open Cyl Drive Red Filter Topology

variable {x : X 4}

def Early (x : X 4) := x 0 < lip * len x

theorem Early.ev (hx : Early x) : ∀ᶠ y in 𝓝 x, Early y :=
  (isOpen_lt (by fun_prop : Continuous (fun y : X 4 => y 0)) (by fun_prop)).eventually_mem hx

theorem Early.ne (hx : Early x) : x ≠ 0 := by
  rintro rfl
  simp [Early] at hx

theorem Early.rotate (hx : Early x) {A} (ha : Similarity 1 A) :
    Early ((Similarity.P A).mv x) := by
  rw [Early, ha.len_P, Similarity.P_mv, X.cons_zero]
  exact hx

theorem Early.belt (hx : Early x) : x 0 < 5 * len x.tail := by
  rw [Early, lip, lt_inv_mul_iff₀ (by positivity)] at hx
  by_contra! he
  have t := len_nonneg x.tail
  have hx0 : 0 ≤ x 0 := by linarith
  have j := pow_lt_pow_left₀ hx (by positivity) (show 2 ≠ 0 by decide)
  rw [mul_pow, Real.sq_sqrt (by norm_num), X.len_sq_tail] at j
  nlinarith

lemma event_tail (s : Side) {n} (hn : n ≠ 0) :
    len (event s round n).tail = 0.25 * |event s round n 0| := by
  cases s <;> norm_num [event, Drive.round, Side.sign, len_smul, len_ang hn]

theorem early_closure (h : x 0 ≤ lip * len x) :
    x ∈ closure {x : X 4 | x 0 < lip * len x} := by
  have ht : Tendsto (fun t : ℝ => x - t • (Pi.single 0 1)) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [ContinuousAt] using
      (by fun_prop : ContinuousAt (fun t : ℝ => x - t • Pi.single 0 1) 0)
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have := len_add_le (x - t • Pi.single 0 1) (t • Pi.single 0 1)
  rw [sub_add_cancel, len_smul, abs_of_pos ht, len_single, abs_one, mul_one] at this
  have hpos : 0 < lip := by unfold lip; positivity
  have hlo : lip < 1 := by
    unfold lip; apply inv_lt_one_of_one_lt₀
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  nlinarith

private theorem lip_horizon (ry : len x.tail = 0.25 * |x 0|) : x 0 ≤ lip * len x := by
  rw [lip, le_inv_mul_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by norm_num), X.len_sq_tail, ry, mul_pow, sq_abs]
  linarith

theorem event_le (s : Side) {n} (hn : n ≠ 0) :
    event s round n 0 ≤ lip * len (event s round n) :=
  lip_horizon (event_tail s hn)

/-- Both horizons lit, in the global solution. -/
theorem seed_bright {k : ℕ} {x : Radial.Seed} (h : Radial.Global k x)
    (y : X 4) (ny : y ≠ 0) (ry : len y.tail = 0.25 * |y 0|) :
    ∃ p ∈ shell 3, 0 < x.frame.b y p := by
  rw [h.match_bright y (lip_horizon ry)]
  obtain ⟨p, np, pos⟩ := x.horizon_pos y ny ry
  have hp := inv_pos.mpr (len_pos.mpr np)
  refine ⟨ang p, len_ang np, ?_⟩
  rw [ang, x.bright_gas.hom _ _ _ hp]
  positivity

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
