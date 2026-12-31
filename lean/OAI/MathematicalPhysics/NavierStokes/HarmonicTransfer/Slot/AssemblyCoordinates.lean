module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.Magnitude

/-!
# Slot assembly coordinates

Frame and packing clock for describing flows in a slot (Paper II).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField
open scoped FastNormed FastCol

namespace Slot

variable [Scale] [p : Params]

/-! ## Seam times and collar

Timing the packing seam in Paper II A5 (`flip`): end of Tip phases,
start of Fold phases. `ChargingGeometry.entry` is end of Fold phases.
Also useful for cutting the outer feedback loop here (see Join).
-/

abbrev foldDuration := cpowN (-p.S 190)

def flip : 𝓡 := ChargingGeometry.entry - foldDuration

/-- Gap between end of winding and cut, in slot units. -/
theorem flip_gap : (0.37 : 𝓡) < flip ∧ ‖flip - 0.37‖ = 1 := by
  have h : ‖foldDuration‖ < 1 := by
    rw [norm_cpowN, Real.exp_lt_one_iff, neg_neg_iff_pos]
    exact p.S_pos _
  have e : ‖ChargingGeometry.entry - 0.37‖ = 1 := by
    rw [show ChargingGeometry.entry - 0.37 = (3 : 𝓡) / 100 by norm_num [ChargingGeometry.entry],
      norm_div, norm_ofNat_col, norm_ofNat_col, div_one]
  have g := h.trans_eq e.symm
  rw [flip, lt_sub_comm, sub_right_comm]
  exact ⟨col_lt (by norm_num [ChargingGeometry.entry]) g, (um_sub_eq_left g).trans e⟩

/-- A tiny radius guaranteed available on both sides of assembly seams.
Smaller e.g. than inverse rates in time through the final warp and widths
needed for stress analytic dependence through the deepest winding. -/
abbrev tiny : ℝ := Real.exp (-p.B 4000)

/-! ## Moving frame and port fields

Origin at the neck center, slot's own spatial coordinates are lab coordinates
in slot units. As in A14.1 the frame moves with terminal velocity `-U` axially,
so velocity observed in it gets a positive boost.
-/

abbrev axial := vStar * U

/-- Boost in velocity, slot units. -/
def boost : AsymptoticVector3 := axial • asymptoticUnitVec 2

/-- Moving frame center as function of slot time. -/
def center (s : 𝓡) := (1 - s) • boost

/-- Point in slot coordinates from moving-frame point at terminal time `t`. -/
def lab (t : 𝓡) (X : AsymptoticVector3) := center (slot t) + rStar • X

/-- Slot background support region: bounded; after slot time one,
separated from the moving-frame center. -/
abbrev clearance (s : 𝓡) (x : AsymptoticVector3) :=
  ‖x‖ ≤ 1 ∧ (1 ≤ s → rStar / 4 ≤ cmag (x - center s))

variable {d : ℕ}

/-- Field of regular port in slot coordinates, normalized at radius `Rc`. -/
def regField (j : Col (VJet d)) (x : AsymptoticVector3) := VJet.ceval j (Rc⁻¹ • x)

/-- Field of child's singular port, in parent slot coordinates.
At slot time `s`, use `j` from child time `psi s`. The field is used
away from the center. -/
def singField (s : 𝓡) (j : Col (VJet d)) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Nscl • VJet.couter j (Nscl • (x - center s))

theorem norm_boost : ‖boost‖ = ‖axial‖ := by
  rw [boost, norm_smul, norm_asymptoticUnitVec, mul_one]

theorem vStar_eq : vStar = Nscl * (Rc * emissionTimescale) := by
  rw [vStar, hStar, rStar, div_inv_eq_mul, sq, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ Nscl_pos.ne', mul_comm Rc Nscl, mul_assoc]

theorem boost_eq : boost = vStar • U • (asymptoticUnitVec 2 : AsymptoticVector3) := by
  rw [boost, axial, mul_smul]

theorem center_one : center 1 = 0 := by rw [center, sub_self, zero_smul]

theorem norm_center (s) : ‖center s‖ = ‖s - 1‖ * ‖axial‖ := by
  rw [center, norm_smul, norm_sub_rev, norm_boost]

theorem center_sub_center (s t) : center s - center t = (t - s) • boost := by
  rw [center, center, ← sub_smul, sub_sub_sub_cancel_left]

theorem center_slot (t) : center (slot t) = rStar •
    ((-(t * U)) • (asymptoticUnitVec 2 : AsymptoticVector3)) := by
  rw [center, boost_eq, ← mul_smul, ← mul_smul, ← mul_smul]
  congr 1
  rw [slot, sub_add_eq_sub_sub, sub_self, zero_sub, vStar,
    neg_mul, mul_assoc t, mul_div_cancel₀ _ hStar_pos.ne', neg_mul, mul_neg,
    mul_comm t rStar, mul_assoc]

theorem lab_eq (t X) : lab t X = rStar • (X - (t * U) • asymptoticUnitVec 2) := by
  rw [lab, center_slot, ← smul_add, neg_smul, neg_add_eq_sub]

theorem lab_term (s X) : lab (term s) X = center s + rStar • X := by
  rw [lab, slot_term]

theorem lab_child (t X) : Nscl • (lab t X - center (slot t)) = Rc • X := by
  rw [lab, add_sub_cancel_left, ← mul_smul, rStar, mul_div_cancel₀ _ Nscl_pos.ne']

theorem singField_lab (t) (j : Col (VJet d)) (X) :
    singField (slot t) j (lab t X) = Nscl • VJet.couter j (Rc • X) := by
  rw [singField, lab_child]

end Slot
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
