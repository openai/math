module

public import OAI.NumberTheory.HeckeWeil.AR.EGap
public import OAI.NumberTheory.HeckeWeil.AR.SortMetric
public import Mathlib.Analysis.Real.Sqrt

/-!
# Extended-distance lattices: interfaces

Assuming `ExtendedAPI`, in particular we have:

* extended metric theory (`ELat.Theory`);
* finite-distance components `Part o` as BT spaces under `Full X`, including
  compatibility lemmas in `Part` (`PartSpec`).

Proof in `ExtendedProof`, using the area metric construction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u
open Filter Set
open scoped Topology ENNReal

namespace ELat

/-- Metric theory. -/
class Theory (X : Type*) [ELat X] : Prop where
  eD_triangle (x y z : X) : eD x z ≤ eD x y + eD y z
  eD_zero {x y : X} : eD x y = 0 ↔ x = y
  eD1_le {x y : X} (h : eD x y < ⊤) :
    eD1 x y ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD x y
  eD_inf_right_le (x y z : X) : eD (x ⊓ z) (y ⊓ z) ≤ eD x y
  eD_sup_right_le (x y z : X) : eD (x ⊔ z) (y ⊔ z) ≤ eD x y
  eD_move (x y : X) (s : ℝ) : eD (move x s) (move y s) = eD x y
  eD_move_self (x : X) (s : ℝ) :
    eD (move x s) x = ENNReal.ofReal (Real.sqrt (mass X) * |s|)
  continuous_eCall (x y : X) : Continuous (eCall x y)
  /-- A comparison via both oriented calls (rescaling allowed). -/
  eD_le_of_calls {x y z w : X} {c : ℝ} (hc : 0 < c)
      (h₁ : ∀ s : ℝ, 0 < s → eCall x y (c * s) ≤ ENNReal.ofReal c * eCall z w s)
      (h₂ : ∀ s : ℝ, 0 < s → eCall y x (c * s) ≤ ENNReal.ofReal c * eCall w z s) :
    eD x y ≤ ENNReal.ofReal c * eD z w
  eD_le_liminf {u v : ℕ → X} {x y : X}
      (hu : Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0))
      (hv : Tendsto (fun n => eD1 (v n) y) atTop (𝓝 0)) :
    eD x y ≤ liminf (fun n => eD (u n) (v n)) atTop
  full_of_full1 : Full1 X → Full X

export Theory (eD_triangle eD_zero eD1_le eD_inf_right_le eD_sup_right_le
  eD_move eD_move_self continuous_eCall eD_le_of_calls eD_le_liminf full_of_full1)
attribute [simp] Theory.eD_zero Theory.eD_move
attribute [fun_prop] Theory.continuous_eCall

variable {X : Type*} [ELat X]

structure PartSpec (o : X) [BT (Part o)] : Prop where
  le_iff_val {x y : Part o} : x ≤ y ↔ x.val ≤ y.val
  val_inf (x y : Part o) : (x ⊓ y).val = x.val ⊓ y.val
  val_sup (x y : Part o) : (x ⊔ y).val = x.val ⊔ y.val
  val_zero : (0 : Part o).val = o
  val_shift (x : Part o) (s : ℝ) : (shift x s).val = move x.val s
  rate : AR.rate (Part o) = mass X
  eGap_val (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y)
  eD_val (x y : Part o) : eD x.val y.val = edist x y

end ELat

open ELat in
/-- Extended distances and geometry on components. -/
class ExtendedAPI : Prop where
  theory (X : Type u) [ELat X] : Theory X
  geometry {X : Type u} [ELat X] [Full X] (o : X) : ∃ _ : BT (Part o), PartSpec o

attribute [instance] ExtendedAPI.theory

namespace ELat.Part

variable [ExtendedAPI.{u}] {X : Type u} [ELat X] [Full X] {o : X}

instance : BT (Part o) := (ExtendedAPI.geometry o).choose

lemma spec (o : X) : PartSpec o := (ExtendedAPI.geometry o).choose_spec

lemma le_iff_val {x y : Part o} : x ≤ y ↔ x.val ≤ y.val := (spec o).le_iff_val

@[simp] lemma val_inf (x y : Part o) : (x ⊓ y).val = x.val ⊓ y.val := (spec o).val_inf ..

@[simp] lemma val_sup (x y : Part o) : (x ⊔ y).val = x.val ⊔ y.val := (spec o).val_sup ..

@[simp] lemma val_zero : (0 : Part o).val = o := (spec o).val_zero

@[simp] lemma val_shift (x : Part o) (s : ℝ) : (shift x s).val = move x.val s :=
  (spec o).val_shift ..

@[simp] lemma val_anchor (o : X) (s : ℝ) : (anchor s : Part o).val = move o s := by
  simp [anchor]

@[simp] lemma rate_part (o : X) : rate (Part o) = mass X := (spec o).rate

lemma eGap_val (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y) :=
  (spec o).eGap_val ..

lemma eD_val (x y : Part o) : eD x.val y.val = edist x y := (spec o).eD_val ..

end ELat.Part

namespace ELat

variable (X : Type*) [ELat X] [Theory X]

/-- To make an instance if desired on a concrete type. -/
abbrev emetric : EMetricSpace X where
  edist := eD
  edist_self := eD_self
  edist_comm := eD_comm
  edist_triangle := eD_triangle
  eq_of_edist_eq_zero := eD_zero.mp

end OAI.NumberTheory.HeckeWeil.AR.ELat
