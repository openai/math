module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A reciprocal end chart, and its Schwarzschild model

For comparisons with the stationary end (especially SB ADc2, ADS cap and exit).

In core units we use Cartesian coordinates `p = (t,rω)`. Near the outgoing
cone these are EF-type: `u = t-r` is the model retarded time; Schwarzschild
of mass 1 is `η + (2/r) du²`. Time increases in the direction under study
(the physical past, for the reference experiment). The reciprocal chart is
`z = (u,(1+v)ω)`, with defining function `v` (`= 1/r`). `ef` sends `z` to `p`.

We want regularity **through** infinity, i.e. in a neighborhood of `v=0`.
`EndValid` records the metric conditions (`g` compact, `W` rescaled Weyl).
These conditions are for asymptotically flat vacuum *comparisons*, not imposed
on the actual exterior metric whose cosmological constant is nonzero.

`EndAPI` (contract) includes Jacobians and model calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

def v (z : V 4) : ℝ := rad (sp z) - 1

/-- From end chart to Cartesian core coordinates (for `v > 0`). -/
def ef (z : V 4) : V 4 := tx (z 0 + (v z)⁻¹) ((v z)⁻¹ • dir (sp z))

def efInv (p : V 4) : V 4 :=
  tx (p 0 - rad (sp p)) ((1 + (rad (sp p))⁻¹) • dir (sp p))

/-- Physical metric in core coordinates to compact metric in end coordinates
(used where `v > 0`). -/
def scriPull (g : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  v z ^ 2 • Coord.pullback ef g z

/-- Physical representative, still in end coordinates. -/
def endPhys (g : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  (v z ^ 2)⁻¹ • g z

/-- Metric has the normalized value and angular jet at a point of scri.
In the jet, `-2` compensates for differentiating on fixed Cartesian vectors. -/
structure EndNormalized (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  value (a b : V 4) :
    bil (g z) a b =
    a 0 * (sp z ⬝ᵥ sp b) + b 0 * (sp z ⬝ᵥ sp a) +
    ((sp a ⬝ᵥ sp b) - (sp z ⬝ᵥ sp a) * (sp z ⬝ᵥ sp b))
  radial (x y : V 3) (hx : sp z ⬝ᵥ x = 0) (hy : sp z ⬝ᵥ y = 0) :
    bil (fderiv ℝ g z (tx 0 (sp z))) (tx 0 x) (tx 0 y) = -2 * (x ⬝ᵥ y)

/-- End conditions. Use pointwise throughout an open set. -/
structure EndValid (g : V 4 → Mat 4 4) (W : V 4 → T4 4) (z : V 4) : Prop where
  radius : 0 < rad (sp z)
  cd : ContDiffAt ℝ ∞ g z
  cd_W : ContDiffAt ℝ ∞ W z
  lorentz : Lorentz (g z)
  weyl : Coord.weyl g z = v z • W z
  ricci : v z ≠ 0 → Coord.ricci (endPhys g) z = 0
  normalized : v z = 0 → EndNormalized g z

/-! ## Model -/

/-- Extra time in the static convention over EF (i.e. over `u+r`), for
mass `μ`. We use this choice of additive constant. -/
def massDelay (μ r : ℝ) : ℝ := 2 * μ * Real.log (r / 2 - μ)

/-- Unit mass Schwarzschild. -/
def schw (p : V 4) : Mat 4 4 :=
  let du := tx 1 (-dir (sp p))
  eta 4 + (2 / rad (sp p)) • Matrix.vecMulVec du du

/-- Its compact representative (see `EndAPI`). -/
def schwEnd (z : V 4) : Mat 4 4 :=
  let U : V 4 := tx 1 0
  let D := tx 0 (dir (sp z))
  let ang := 1 - Matrix.vecMulVec U U - Matrix.vecMulVec D D
  (v z ^ 2 * (2 * v z - 1)) • Matrix.vecMulVec U U +
    Matrix.vecMulVec U D + Matrix.vecMulVec D U +
    ((rad (sp z)) ^ 2)⁻¹ • ang

/-! ## Elementary identities -/

section
variable {z p : V 4}

lemma one_add_v (z : V 4) : 1 + v z = rad (sp z) := by
  rw [v, add_comm, sub_add_cancel]

lemma radius_of_v (hz : 0 ≤ v z) : 0 < rad (sp z) := by
  rw [← one_add_v]
  exact add_pos_of_pos_of_nonneg one_pos hz

lemma ef_time (z : V 4) : ef z 0 = z 0 + (v z)⁻¹ := rfl

lemma ef_radius (hz : 0 < v z) : rad (sp (ef z)) = (v z)⁻¹ := by
  rw [ef, sp_tx, rad_smul, rad_dir (rad_pos_iff.mp (radius_of_v hz.le)),
    abs_of_pos (inv_pos.mpr hz), mul_one]

lemma ef_radius_pos (hz : 0 < v z) : 0 < rad (sp (ef z)) := by
  rw [ef_radius hz]
  exact inv_pos.mpr hz

lemma ef_retarded (hz : 0 < v z) : ef z 0 - rad (sp (ef z)) = z 0 := by
  rw [ef_time, ef_radius hz, add_sub_cancel_right]

lemma ef_dir (hz : 0 < v z) : dir (sp (ef z)) = dir (sp z) := by
  rw [ef, sp_tx, dir_smul (inv_pos.mpr hz), dir_dir]

lemma efInv_time (p : V 4) : efInv p 0 = p 0 - rad (sp p) := rfl

lemma v_efInv (hp : 0 < rad (sp p)) : v (efInv p) = (rad (sp p))⁻¹ := by
  rw [v, efInv, sp_tx, rad_smul, abs_of_pos (add_pos one_pos (inv_pos.mpr hp)),
    rad_dir (rad_pos_iff.mp hp), mul_one, add_sub_cancel_left]

lemma v_efInv_pos (hp : 0 < rad (sp p)) : 0 < v (efInv p) := by
  rw [v_efInv hp]
  exact inv_pos.mpr hp

lemma efInv_dir (p : V 4) : dir (sp (efInv p)) = dir (sp p) := by
  rw [efInv, sp_tx, dir_smul, dir_dir]
  exact add_pos_of_pos_of_nonneg one_pos (inv_nonneg_of_nonneg (rad_nonneg _))

lemma ef_efInv (hp : 0 < rad (sp p)) : ef (efInv p) = p := by
  rw [ef, efInv_time, v_efInv hp, inv_inv, sub_add_cancel, efInv_dir, rad_smul_dir, tx_sp]

lemma efInv_ef (hz : 0 < v z) : efInv (ef z) = z := by
  rw [efInv, ef_retarded hz, ef_radius hz, inv_inv, one_add_v, ef_dir hz, rad_smul_dir, tx_sp]

lemma endPhys_scriPull (g : V 4 → Mat 4 4) (hz : v z ≠ 0) :
    endPhys (scriPull g) z = Coord.pullback ef g z :=
  inv_smul_smul₀ (pow_ne_zero 2 hz) _

lemma continuous_v : Continuous v :=
  (continuous_rad.comp (show Continuous (sp : V 4 → V 3) from
    (txCLE 3).symm.continuous.snd)).sub continuous_const

end

/-! ## Contract -/

class EndAPI : Prop where
  smooth_v {z : V 4} (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ v z
  fderiv_v {z : V 4} (hz : 0 < rad (sp z)) (a : V 4) :
    fderiv ℝ v z a = dir (sp z) ⬝ᵥ sp a
  smooth_ef {z : V 4} (hz : 0 < v z) : ContDiffAt ℝ ∞ ef z
  smooth_efInv {p : V 4} (hp : 0 < rad (sp p)) : ContDiffAt ℝ ∞ efInv p
  jacmat_ef {z : V 4} (hz : 0 < v z) (a : V 4) :
    jacmat ef z *ᵥ a =
      let θ := dir (sp z)
      let dv := θ ⬝ᵥ sp a
      let dr := -dv / v z ^ 2
      tx (a 0 + dr) (dr • θ + (v z * rad (sp z))⁻¹ • (sp a - dv • θ))
  det_ef_ne_zero {z : V 4} (hz : 0 < v z) : (jacmat ef z).det ≠ 0
  det_efInv_ne_zero {p : V 4} (hp : 0 < rad (sp p)) : (jacmat efInv p).det ≠ 0

  smooth_massDelay {x : ℝ × ℝ} (hx : 2 * x.1 < x.2) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => massDelay y.1 y.2) x
  hasDerivAt_massDelay {μ r : ℝ} (hr : 2 * μ < r) :
    HasDerivAt (massDelay μ) (2 * μ / (r - 2 * μ)) r

  smooth_schw {p : V 4} (hp : 0 < rad (sp p)) : ContDiffAt ℝ ∞ schw p
  bil_schw (p a b : V 4) :
    bil (schw p) a b =
      -(a 0 * b 0) + (sp a ⬝ᵥ sp b) +
      (2 / rad (sp p)) *
        (a 0 - (dir (sp p) ⬝ᵥ sp a)) * (b 0 - (dir (sp p) ⬝ᵥ sp b))
  inv_schw {p : V 4} (hp : 0 < rad (sp p)) :
    (schw p)⁻¹ =
      let l := tx 1 (dir (sp p))
      eta 4 - (2 / rad (sp p)) • Matrix.vecMulVec l l
  sliced_schw {p : V 4} (hp : 0 < rad (sp p)) : Sliced (schw p)

  smooth_schwEnd {z : V 4} (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ schwEnd z
  bil_schwEnd (z a b : V 4) :
    bil (schwEnd z) a b =
      let d := fun c : V 4 => dir (sp z) ⬝ᵥ sp c
      (v z ^ 2 * (2 * v z - 1)) * (a 0 * b 0) +
        a 0 * d b + b 0 * d a + ((sp a ⬝ᵥ sp b) - d a * d b) / rad (sp z) ^ 2
  lorentz_schwEnd {z : V 4} (hz : 0 < rad (sp z)) : Lorentz (schwEnd z)
  normalized_schwEnd {z : V 4} (hz : v z = 0) : EndNormalized schwEnd z
  scriPull_schw {z : V 4} (hz : 0 < v z) : scriPull schw z = schwEnd z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
