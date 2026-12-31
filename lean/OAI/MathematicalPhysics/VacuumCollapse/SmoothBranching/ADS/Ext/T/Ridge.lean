module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equilibrium data

The real-standard limiting forces on the four balanced tori,
as in ADS. We vary two parameters to tune the glider
acceleration. Throughout this tuning (and, later, a small readjustment
of the balance) all center positions stay **fixed**.

`Ridge` contains no scale choices or power budgets.
We also provide common scale vocabulary for calculation at the block scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter

/-- Center labels 0 = large, 1 = main, 2 and 3 = right and left satellites. -/
abbrev Center := Fin 4

/-- Wave labels A and B, respectively. Use `i.rev` for the other one. -/
abbrev Hand := Fin 2

/-- Limiting linear Kerr force Cᵢ (A prograde). -/
def tilt (i : Hand) : ℝ := (ridgeR + if i = 0 then 1 else -1) / (6 * √3)

theorem tilt_prograde : 0 < tilt 0 :=
  div_pos (by norm_num [ridgeR])
    (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (by norm_num)))

theorem tilt_retrograde : tilt 1 < 0 :=
  div_neg_of_neg_of_pos (by norm_num [ridgeR])
    (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (by norm_num)))

section Forces

variable {R : Type} [Field R] [Algebra ℝ R]
variable (x : Center → R) (P : Center → Hand → R)

/-- Limiting external force scalar, at center j on wave i.
`P j i` is the strength Sᵢ seen by that wave from its partner. -/
def incident (j : Center) (i : Hand) : R :=
  algebraMap ℝ R (tilt i) - ∑ k, P k i / (x j - x k)

/-- Balance equations. -/
def balance (j : Center) : R :=
  P j 1 * incident x P j 0 + P j 0 * incident x P j 1

/-- Matrix for changing the strengths Sᵦ. -/
def balanceMat : Matrix Center Center R :=
  Matrix.of fun j k =>
    (if j = k then incident x P j 0 else 0) - P j 0 / (x j - x k)

end Forces

set_option genSizeOf false
set_option genInjectivity false

/-- Equilibrium and its two-parameter tuning. -/
class Ridge where
  /-- X-coordinate in orthonormal glide units D, the origin at `ridgeRad`. -/
  offset : Center → ℝ
  /-- Strength, labeled as seen by the indicated wave. -/
  power : (Fin 2 → ℝ) → Center → Hand → ℝ

class Ridge.Valid [Ridge] : Prop where
  separated : Function.Injective Ridge.offset
  power_pos (j : Center) (i : Hand) : 0 < Ridge.power 0 j i
  regular : AnalyticAt ℝ Ridge.power 0
  balanced : ∀ᶠ a in nhds 0, balance Ridge.offset (Ridge.power a) = 0
  transverse : (balanceMat Ridge.offset (Ridge.power 0)).det ≠ 0

/-! ## Scale vocabulary for the block

Prefix: ADS letter, suffix: `Val` exponent, `Z` monomial. -/

open ZoomCalc

variable [Request] [Design] [Block]

abbrev hVal : ℝ := s 400
abbrev εVal : ℝ := (s 300 : ℝ) / 2
abbrev τVal : ℝ := (s 250 : ℝ) / 3

abbrev sVal : ℝ := hVal - εVal
abbrev DVal : ℝ := hVal + εVal
abbrev rVal : ℝ := DVal + εVal
abbrev ℓVal : ℝ := -(s 250 : ℝ)

abbrev hZ : K := mon hVal
abbrev εZ : K := mon εVal
abbrev τZ : K := mon τVal
abbrev sZ : K := mon sVal
abbrev DZ : K := mon DVal
abbrev rZ : K := mon rVal
abbrev ℓZ : K := mon ℓVal

theorem sZ_eq : sZ = hZ / εZ := mon_sub ..
theorem DZ_eq : DZ = hZ * εZ := mon_add ..
theorem rZ_eq : rZ = DZ * εZ := mon_add ..

theorem ℓZ_eq : ℓZ = (τZ ^ 3)⁻¹ := by
  have he : (s 250 : ℝ) = τVal + τVal + τVal := by
    unfold τVal
    ring
  unfold ℓZ ℓVal
  rw [he, mon_neg, mon_add, mon_add]
  exact congrArg Inv.inv ((pow_succ ..).trans
    (congrArg (· * τZ) (sq τZ))).symm

theorem mon_reads (p : ℝ) : Reads (mon p) (d ^ p) :=
  (Reads.mon p).congr (.of_forall (by intro; rw [stepR_eq, Block.zoom_eps]))

theorem hZ_reads : Reads hZ h := mon_reads _
theorem εZ_reads : Reads εZ ridgeRatio := mon_reads _
theorem τZ_reads : Reads τZ ringTau := mon_reads _

theorem sZ_reads : Reads sZ photonWidth :=
  sZ_eq.symm ▸ hZ_reads.div εZ_reads (mon_pos _).ne'

theorem DZ_reads : Reads DZ glideWidth :=
  DZ_eq.symm ▸ hZ_reads.mul εZ_reads

theorem rZ_reads : Reads rZ ringWidth :=
  rZ_eq.symm ▸ DZ_reads.mul εZ_reads

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
