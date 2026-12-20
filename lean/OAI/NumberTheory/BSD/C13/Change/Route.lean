module

public import OAI.NumberTheory.BSD.C13.Layout.Paste
public import OAI.NumberTheory.BSD.C13.Change.Voyage
public import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# A route for vertical placement

Choose parameters for one voyage on vertical joint modules of a given
layout dimension. The route and budget do not depend on the box or the
choice of scalar width. One voyage suffices for **all** slots
simultaneously. We also set up a wider lane to estimate fees.
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C13

structure Route (_X : Case) (d : ℕ) where
  a : ℚ
  pos : 0 < a
  t : Fin d → ℚ
  ε : ℝ
  ε_pos : 0 < ε

namespace Route
variable {X : Case} {d : ℕ} (r : Route X d)

def U : Width := vWidth X (fun _ : Fin d => r.a) 0
def V : Width := vWidth X (fun _ => r.a) r.t
def L : Width := Track.budget (vSplit X d) (fun _ => r.a) (vShift X r.t)
def k : ℚ := ∑ i, r.a * (r.t i)^2

theorem U_eq : r.U = (vSplit X d).diag (fun _ => r.a) :=
  (v_diag X (d := d) (fun _ => r.a)).symm

theorem V_eq : r.V = (vSplit X d).center (fun _ => r.a) (vShift X r.t) := by
  simp only [V, vWidth, Split.center, vSplit_m, sum_yScope, vShift_y]

theorem L_eq : r.L = r.k • (FMat.outer (lam X).row) := by
  simp only [L, Track.budget, vSplit_m, sum_yScope, vShift_y, FMat.outer_smul_of_trivial,
    smul_smul, k, Finset.sum_smul]

theorem k_nonneg : 0 ≤ r.k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg r.pos.le (sq_nonneg _)

theorem positive : (vSplit X d).Positive (fun _ => r.a) := fun _ _ => r.pos

theorem lam_good : GoodRowIn (vSplit X d).u .E (lam X).row :=
  (vSplit X d).good_axis_u (by simp [vSplit_u])

theorem centers : (vSplit X d).Centers (vShift X r.t) := by
  intro j hj
  obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
  rw [vShift_y]
  exact lam_good.qsmul _

theorem U_pos : (vSplit X d).pos r.U := by
  rw [U_eq]
  exact r.positive.pos_diag

theorem V_pos : (vSplit X d).pos r.V := by
  rw [V_eq]
  exact r.positive.pos_center r.centers

theorem charge {ℓ : Width →ₗ[ℝ] ℝ} {ν : ℝ} (h : ℓ (FMat.outer (lam X).row) ≤ ν) :
    ℓ r.L ≤ r.k * ν := by
  rw [L_eq, map_rat_smul, Rat.smul_def]
  exact mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr r.k_nonneg)

/-- One voyage for all slots. -/
abbrev Trip {A : AC} [A.Tensor] (D : Dance (vSplit X d) A) :=
  D.Voyage r.U r.V r.L (r.k : ℝ) r.ε

theorem trip {A : AC} [A.Tensor] {D : Dance (vSplit X d) A} (h : D.Ready) :
    Nonempty (r.Trip D) := by
  rw [Trip, U_eq, V_eq]
  exact h.voyage r.positive r.centers _ r.ε_pos

def wide : Route X d := { r with a := 2 * r.a, pos := mul_pos (by decide) r.pos }

def Δ : Width := (2:ℚ) • r.L

theorem Δ_step : EStep (vSplit X d).u r.Δ := by
  rw [Δ, L_eq, smul_smul]
  exact EStep.smul_outer lam_good (mul_nonneg (by decide) r.k_nonneg)

theorem Δ_good : GoodWidthIn (vSplit X d).u r.Δ := r.Δ_step.good

theorem Δ_charge {ℓ : Width →ₗ[ℝ] ℝ} {ν : ℝ} (h : ℓ (FMat.outer (lam X).row) ≤ ν) :
    ℓ r.Δ ≤ 2 * r.k * ν := by
  rw [Δ, map_rat_smul, Rat.smul_def, Rat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.charge h) (by norm_num)

theorem widen : r.V ≤ r.wide.U + r.Δ := by
  have neg : (vSplit X d).Centers (-(vShift X r.t)) :=
    fun _ hj => (r.centers _ hj).neg
  rw [U_eq, V_eq]
  exact (le_add_of_nonneg_right (r.positive.center_nonneg neg)).trans_eq
    (Track.enlarge _ _)

end Route
end OAI.NumberTheory.BSD.C13
