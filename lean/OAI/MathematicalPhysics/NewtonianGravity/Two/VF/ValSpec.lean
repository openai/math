module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.System
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Set Filter
open scoped Topology

/-- Sweep variables: two controls and a mismatch (jump at the seam). -/
abbrev Sweep (a : Type*) := (a × a) × State a

/-- Outgoing orbit conditions. -/
def Outgoing (q : Model ℝ) (start : State ℝ) (y : ℝ → State ℝ) : Prop :=
  y 0 = start ∧
  (∀ t ∈ Ici (0 : ℝ), 0 < y t 0 ∧ HasDerivWithinAt y (rhs q (y t)) (Ici 0) t)

/-- A local family of outgoing orbits tending to the equilibrium.
We ask for joint convergence at each parameter near the reference point. -/
def OutgoingAt (q : Model ℝ) (x : Sweep ℝ → State ℝ) (a : Sweep ℝ) : Prop :=
  ∃ y : Sweep ℝ → ℝ → State ℝ,
    (∀ᶠ z in 𝓝 a, Outgoing q (x z) (y z)) ∧
    (∀ᶠ z in 𝓝 a, Tendsto (Function.uncurry y) (𝓝 z ×ˢ atTop) (𝓝 (equilibrium q)))

/-- The density test function, on the centered arc of the sweep. -/
def density (q : Model ℝ) (du dH : ℝ) (x : Sweep ℝ → State ℝ) (s : ℝ) : ℝ :=
  let data := fun s h => seamData q (x ((s, h), 0))
  let ds := deriv (fun t => data t 0) s
  let dh := deriv (data s) 0
  ds 2 * dh 0 - ds 0 * dh 2 + du * dH * (data s 0 1) ^ 3

def arcDomain : Set ℝ := Icc (-1 / 2) (1 / 2)

/-- Sign and slope tests on the arc. -/
structure ArcSigns (f : ℝ → ℝ) : Prop where
  left : 0 < f (-1 / 2)
  right : f (1 / 2) < 0
  slope : ∀ s ∈ arcDomain, deriv f s < 0

/-- Data describing a seam solution on an open parameter set near the arc. -/
structure SweepSolution (q : Model ℝ) where
  u : ℝ
  H : ℝ
  du : ℝ
  dH : ℝ
  du_pos : 0 < du
  dH_pos : 0 < dH
  x : Sweep ℝ → State ℝ
  analytic : ∀ s ∈ arcDomain, AnalyticAt ℝ x ((s, 0), 0)
  seam_ok : ∀ s ∈ arcDomain, ∀ᶠ z in 𝓝 (((s, 0), 0) : Sweep ℝ),
    seam q (u + du * z.1.1) (H + dH * z.1.2) (x z) = 0 ∧
      0 < seamData q (x z) 1 ∧ 0 < rhs q (x z) 1
  incoming : ∀ s ∈ arcDomain, OutgoingAt q (fun z => reflect (x z)) ((s, 0), 0)
  outgoing : ∀ s ∈ arcDomain, OutgoingAt q (fun z => x z + z.2) ((s, 0), 0)
  analytic_data : ∀ s ∈ arcDomain, AnalyticAt ℝ (fun z => seamData q (x z)) ((s, 0), 0)
  signs : ArcSigns (density q du dH x)

/-- Conclusion of the finite-check portion of the proof, including the analysis that takes
the finite inequalities as input. -/
def ValSpec : Prop :=
  ∀ m ∈ Icc 0 (1 / 2), ∀ y ∈ Icc 0 1, Nonempty (SweepSolution (model m y))

theorem arc_left : -1 / 2 ∈ arcDomain := left_mem_Icc.mpr (by norm_num)

theorem arc_right : 1 / 2 ∈ arcDomain := right_mem_Icc.mpr (by norm_num)

theorem ArcSigns.congr {f g : ℝ → ℝ} (hf : ArcSigns f)
    (he : ∀ s ∈ arcDomain, g =ᶠ[𝓝 s] f) : ArcSigns g where
  left := (he _ arc_left).self_of_nhds.symm ▸ hf.left
  right := (he _ arc_right).self_of_nhds.symm ▸ hf.right
  slope s hs := (he s hs).deriv_eq.trans_lt (hf.slope s hs)

/-! ## Stationarity over the rectangle

We include the edges m = 0 or y = 0 in the sweep certification, without needing a physical
interpretation there. For the estimate at infinity it is useful that the target equilibrium
is exact at every point of the rectangle.
-/

private def g (r : ℝ) := (2 + r) / (1 + r) ^ 2

private theorem eqTide (q : Model ℝ) (h : 0 < 1 + q.r) :
    shapeTide q (equilibrium q) = ![(1 + q.r)⁻¹, g q.r, 0] := by
  change tide q.r 1 0 = _
  simp only [tide, sqr, dbl, Ops.sqrt_real, Ops.inv_real, mul_one, mul_zero, add_zero, sub_zero]
  rw [show 1 + q.r * (1 + q.r + 1) = (1 + q.r) ^ 2 by vector, Real.sqrt_sq h.le]
  congr 2
  unfold g
  vector [h, add_pos zero_lt_one h]

private theorem eqSat (q : Model ℝ) (h : 0 < 1 + q.r)
    (T : q.cμ * g q.r = q.d - 1 / 2)
    (F : q.cs * g q.r - q.c = -(1 + q.s) / 2)
    (E : q.k * (1 - 2 * q.d) + (1 + q.s) ^ 2 =
      2 * q.c * (1 - q.m + q.m * (1 + q.r)⁻¹)) :
    rhs q (equilibrium q) = 0 := by
  dsimp only [rhs]
  simp only [constraints, eqTide q h]
  simp only [equilibrium, dbl, Fin.isValue, Matrix.cons_val, sqr, Matrix.cons_val_zero, mul_one,
    Matrix.cons_val_one, mul_zero, add_zero, one_mul, sub_zero, add_sub_cancel_right, sub_self,
    Ops.half_real, zero_div, Nat.succ_eq_add_one, Nat.reduceAdd, T, zero_mul, F,
    Matrix.cons_val_fin_one, zero_add, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true,
    true_and]
  exact ⟨by vector, by vector [E], by vector⟩

/-- Algebraic stationarity on the closed rectangle. -/
theorem model_stationary {m y : ℝ} (hm : m ∈ Set.Icc 0 (1 / 2)) (hy : y ∈ Set.Icc 0 1) :
    rhs (model m y) (equilibrium (model m y)) = 0 := by
  unfold model
  extract_lets n r s t r3 z c i d μ k
  let f := n + m * t
  -- Bounds justifying divisions in the formulas used.
  have nm : n = 1 - m := rfl
  have hn : n ∈ Set.Icc (1 / 2) 1 := ⟨by est [nm, hm.2], by est [nm, hm.1]⟩
  have hd : 0 < 4 + 6 * n := by est [hn.1]
  have rr : r = 7 * y / (4 + 6 * n) := by dsimp only [r, dbl, Ops.inv_real]; vector
  have hr : 0 ≤ r := by rw [rr]; est [hy.1, hd]
  have hr1 : r ≤ 1 := by rw [rr, div_le_one hd]; est [hy.2, hn.1]
  have hnr : n * r < 1 := by rw [rr, ← mul_div_assoc, div_lt_one hd]; est [hn.1, hn.2, hy.2]
  have h : 0 < 1 + r := add_pos_of_pos_of_nonneg zero_lt_one hr
  have ts : t = (1 + r)⁻¹ ^ 2 := (sq _).symm
  have r3s : r3 = r ^ 3 := by unfold r3 sqr; vector
  have ht : 0 < t := ts.symm ▸ pow_pos (inv_pos.mpr h) _
  have hf : 0 < f := by dsimp only [f]; est [hn.1, hm.1, ht]
  have nd : 0 < 1 + (dbl 1 + r) * t := by dsimp only [dbl]; est [hr, ht]
  have hz : 0 < z := by
    have : n * r3 < 1 := by rw [r3s]; est [hnr, hr, hr1]
    refine mul_pos ?_ (inv_pos.mpr nd)
    have hs : 0 ≤ s := mul_nonneg hm.1 hr
    dsimp only [dbl]
    est [this, hs, hr, ht]
  have hz' : 0 < z + r3 := by rw [r3s]; est [hz, hr]
  have hu : 0 < μ := mul_pos hz (inv_pos.mpr hz')
  -- Model relations.
  have ss : s = m * r := rfl
  have fs : f = 1 - s * g r := by dsimp only [f, g]; vector [ss, nm, ts, h]
  have cs : 2 * c * f = 1 + s := by
    change 2 * ((1 + s) * f⁻¹ / 2) * f = _
    vector [hf]
  have zs : z * (1 + g r) = 1 + s - r3 * f := by
    rw [show g r = (dbl 1 + r) * t by dsimp only [g, dbl]; vector [ts]]
    rw [show z * _ = _ from mul_assoc _ _ _]
    dsimp only [Ops.inv_real, f]
    rw [inv_mul_cancel₀ nd.ne', mul_one]
    dsimp only [dbl]
    vector [ss, ts, r3s, h]
  have balance : z + r3 = 2 * c * (1 - z * g r) := by vector [zs, fs, cs, hf]
  have tide : c * μ * g r = d - 1 / 2 := by
    dsimp only [d, μ, i, Ops.inv_real]
    vector [balance, hz']
  have ks : k * μ = n * s * r := by dsimp only [k, Ops.inv_real]; vector [hu]
  -- Apply to the two gap equations and energy.
  refine eqSat _ h tide ?_ ?_
  · change c * s * g r - c = -(1 + s) / 2
    vector [fs, cs]
  · change k * (1 - 2 * d) + (1 + s) ^ 2 = 2 * c * (n + m * (1 + r)⁻¹)
    dsimp only [g] at tide fs
    vector [ks, tide, fs, cs, ss, nm, h]

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
