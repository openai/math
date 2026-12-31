module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-!
# Computational rules for grid addresses and knob scales

`nc` rules for `Runs` and `IsPoly`, including the encounter grid
`k.board`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

variable {α : Type*} {C : Ctx α} {m : Mode}
variable {l : Filter α} {n : α → ℕ}
variable {d : ℕ} {a : α → Axis d}

namespace Grid
variable {g : α → Grid d}

@[nc] theorem runs_before (hw : ∀ i, Runs m C (fun x => (g x).width i)) (j : ℕ) :
    Runs m C (fun x => (g x).before j) := by
  induction j with
  | zero => exact Runs.const 0
  | succ j ih =>
    by_cases h : j < d + d
    · simp only [before, dite_eq_left h]
      nc
    · simpa only [before, dite_eq_right h, Nat.add_zero]

@[nc] theorem runs_bits (hw : ∀ i, Runs m C (fun x => (g x).width i)) :
    Runs m C (fun x => (g x).bits) :=
  runs_before hw _

@[nc] theorem runs_start (hw : ∀ i, Runs m C (fun x => (g x).width i)) (ha : Runs m C a) :
    Runs m C (fun x => (g x).start (a x)) :=
  ha.finite_bind (g := fun x => (g x).start) fun _ => runs_before hw _

@[nc] theorem poly_before (hw : ∀ i, NC.IsPoly l n (fun x => (g x).width i)) (j : ℕ) :
    NC.IsPoly l n (fun x => (g x).before j) := by
  induction j with
  | zero => exact IsPoly.const 0
  | succ j ih =>
    by_cases h : j < d + d
    · simp only [before, dite_eq_left h]
      exact ih.add (hw _)
    · simpa only [before, dite_eq_right h, Nat.add_zero]

@[nc] theorem poly_bits (hw : ∀ i, NC.IsPoly l n (fun x => (g x).width i)) :
    NC.IsPoly l n (fun x => (g x).bits) :=
  poly_before hw _

@[nc] theorem poly_start (hw : ∀ i, NC.IsPoly l n (fun x => (g x).width i)) :
    NC.IsPoly l n (fun x => (g x).start (a x)) :=
  (poly_bits hw).mono (Eventually.of_forall fun x =>
    (g x).before_mono (finSumFinEquiv (a x)).isLt.le)

end Grid

namespace Knobs

variable (k : Knobs) {N : α → ℕ}

@[nc] theorem runs_gridDepth (h : Runs m C N) :
    Runs m C (fun x => k.gridDepth (N x)) := by
  unfold gridDepth
  nc

@[nc] theorem runs_binDepth (h : Runs m C N) :
    Runs m C (fun x => k.binDepth (N x)) := by
  unfold binDepth
  nc

@[nc] theorem poly_gridDepth (h : NC.IsPoly l n N) :
    NC.IsPoly l n (fun x => k.gridDepth (N x)) := by
  unfold gridDepth
  exact poly_ceil _ h

@[nc] theorem poly_binDepth (h : NC.IsPoly l n N) :
    NC.IsPoly l n (fun x => k.binDepth (N x)) := by
  unfold binDepth
  exact poly_ceil _ h

variable (s : Axis d → ℤ)

@[nc] theorem runs_board_depth (h : Runs m C N) :
    Runs m C (fun x => (k.board s (N x)).depth) :=
  k.runs_gridDepth h

@[nc] theorem poly_board_depth (h : NC.IsPoly l n N) :
    NC.IsPoly l n (fun x => (k.board s (N x)).depth) :=
  k.poly_gridDepth h

@[nc] theorem runs_board_width (h : Runs m C N) (ha : Runs m C a) :
    Runs m C (fun x => (k.board s (N x)).width (a x)) := by
  change Runs m C (fun x => ((k.gridDepth (N x) : ℤ) + s (a x)).toNat)
  nc [ha.finite s]

theorem board_width_le (n a) :
    (k.board s n).width a ≤ k.gridDepth n + Finset.univ.sup (fun i => (s i).toNat) := by
  change ((k.gridDepth n : ℤ) + s a).toNat ≤ _
  exact le_trans (show _ ≤ k.gridDepth n + (s a).toNat by omega)
    (Nat.add_le_add_left (Finset.le_sup (f := fun i => (s i).toNat) (Finset.mem_univ a)) _)

@[nc] theorem poly_board_width (h : NC.IsPoly l n N) :
    NC.IsPoly l n (fun x => (k.board s (N x)).width (a x)) :=
  ((k.poly_gridDepth h).add (.const _)).mono (Eventually.of_forall fun _ =>
    k.board_width_le s _ _)

end Knobs
end OAI.MathematicalPhysics.NewtonianGravity.Three
