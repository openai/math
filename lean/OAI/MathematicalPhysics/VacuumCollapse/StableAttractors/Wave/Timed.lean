module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Commutator with a time multiplier

Local algebra at C² regularity. The commutator uses only the first jet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → ℝ} {x : X 4} {u : X 4 → ι → E}

-- begin internal

open Filter Topology

private noncomputable def mulT (g : ℝ → ℝ) (u : X 4 → ι → E) : X 4 → ι → E :=
  fun x => g (x 0) • u x

private theorem lift_g (hg : CAt 1 g (x 0)) :
    CAt 1 (fun y : X 4 => g (y 0)) x :=
  CAt.chain (f := fun y : X 4 => y 0) hg (contDiff_apply ℝ ℝ _).contDiffAt

private theorem first (hg : CAt 1 g (x 0)) (hu : CAt 1 u x) (j : Fin 4) :
    pd j (mulT g u) x =
      g (x 0) • pd j u x + if j = 0 then deriv g (x 0) • u x else 0 := by
  unfold mulT
  rw [pd_smul _ (lift_g hg).diff1 hu.diff1, add_comm,
    pd_scalar (a := fun y : X 4 => y 0) j hg.diff1.hasDerivAt (differentiableAt_apply _ _),
    pd_apply j (f := fun y => y) differentiableAt_id, pd_id]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, Ne.symm hj]

private theorem lower_single (a : Coeff ι) (v : ι → E) :
    a.lower (Pi.single (some 0) v) = fun i => ∑ j, a.low (some 0) i j • v j := by
  funext i
  unfold Coeff.lower
  rw [Finset.sum_eq_single_of_mem (some 0) (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    simp [hk]

private theorem lower_smul (a : Coeff ι) (r : ℝ) (Y : Option (Fin 4) → ι → E) :
    a.lower (r • Y) = r • a.lower Y :=
  a.lower_clm (.lsmul ℝ ℝ r) Y

-- end internal

/-- Wave operator on a product with a function of time. -/
public theorem Coeff.timed (a : Coeff ι) (hg : CAt 2 g (x 0)) (hu : CAt 2 u x) :
    pd 0 (pd 0 (fun y => g (y 0) • u y)) x - a.acc (fun y => g (y 0) • u y) x =
      g (x 0) • (pd 0 (pd 0 u) x - a.acc u x) +
        (deriv (deriv g) (x 0) • u x +
          deriv g (x 0) • ((2 : ℝ) • pd 0 u x -
            ((∑ j, (2 * a.p.d j) • pd j.succ u x) +
              fun i => ∑ j, a.low (some 0) i j • u x j))) := /-impl-/ by
  change pd 0 (pd 0 (mulT g u)) x - a.acc (mulT g u) x = _
  have g₁ := hg.lower (by decide : (1 : ℕ∞) ≤ 2)
  have u₁ := hu.lower (by decide : (1 : ℕ∞) ≤ 2)
  have dg : CAt 1 (deriv g) (x 0) := hg.pd () le_rfl
  have du j : CAt 1 (pd j u) x := hu.pd j le_rfl
  have near := ((continuous_apply 0).continuousAt (x := x)).eventually (g₁.ev (by decide))
  have et : pd 0 (mulT g u) =ᶠ[𝓝 x] fun y => mulT g (pd 0 u) y + mulT (deriv g) u y := by
    filter_upwards [near, u₁.ev (by decide)] with y hy hy'
    rw [first hy hy', ite_eq_left rfl]
    rfl
  have es (j : Fin 3) : pd j.succ (mulT g u) =ᶠ[𝓝 x] mulT g (pd j.succ u) := by
    filter_upwards [near, u₁.ev (by decide)] with y hy hy'
    rw [first hy hy', ite_eq_right j.succ_ne_zero, add_zero]
    rfl
  have ej : jet (mulT g u) (pd 0 (mulT g u)) x =
      g (x 0) • jet u (pd 0 u) x +
        deriv g (x 0) • (Pi.single (some 0) (u x) : Option (Fin 4) → ι → E) := by
    funext k
    cases k with
    | none => simp [mulT]
    | some j =>
      simp only [jet_pd, Pi.add_apply, Pi.smul_apply, first g₁ u₁]
      by_cases hj : j = 0 <;> simp [hj]
  have add := fun i => pd_add i (f := mulT g (pd 0 u)) (g := mulT (deriv g) u)
    ((lift_g g₁).diff1.fun_smul (du _).diff1) ((lift_g dg).diff1.fun_smul u₁.diff1)
  simp only [Coeff.acc, Coeff.vel, WP.vel, ej, a.lower_add, lower_smul, lower_single,
    pds_cons, pds_nil, pd_congr _ et, add, pd_congr _ (es _), first g₁ (du _),
    first dg u₁, Fin.succ_ne_zero, ↓reduceIte, add_zero, two_smul]
  simp only [smul_add, smul_sub, smul_comm _ (g (x 0)), smul_comm _ (deriv g (x 0)),
    Finset.sum_add_distrib, Finset.smul_sum]
  abel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
