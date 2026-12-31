module

public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Lamp (indicator) lattice

In a BT lattice with origin, lamps are elements in the unit slab with
relative law on {0,1}. We use the algebraic test that the half-strike
call is as large as possible.

For cone-like BT lattices these elements themselves form a ranked
lattice; `LampOK` captures just what is needed for this.

Refs: P7 wave-transverse F1 `Recognition by dilation`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X]

/-- Lamp (indicator): the call convexity inequality at half the width
of the slab is sharp. -/
structure IsLamp (x : X) : Prop where
  nonneg : 0 ≤ x
  le_one : x ≤ shift 0 1
  tight : gap x (shift 0 (1/2)) = (rk x - rk (0 : X)) / 2

variable (X) in
/-- A lamp (indicator) in `X`. -/
@[ext]
structure Lamp where
  val : X
  isLamp : IsLamp val

variable (X) in
/-- Marker: the lamps form a complete ranked sublattice. -/
class LampOK : Prop where
  sup_lamp {x y : X} : IsLamp x → IsLamp y → IsLamp (x ⊔ y)
  inf_lamp {x y : X} : IsLamp x → IsLamp y → IsLamp (x ⊓ y)
  complete_lamp : letI := Ranked.metricSpace X; IsComplete {x : X | IsLamp x}

private theorem scalar_mono : Monotone (shift (0 : X)) :=
  fun _ _ => shift_mono le_rfl

private theorem scalar_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ shift (0 : X) t :=
  (shift_zero _).symm.trans_le (scalar_mono h)

theorem isLamp_zero : IsLamp (0 : X) where
  nonneg := le_rfl
  le_one := scalar_nonneg zero_le_one
  tight := by rw [sub_self, zero_div, gap_eq_zero]; exact scalar_nonneg (by norm_num)

theorem isLamp_one : IsLamp (shift (0 : X) 1) where
  nonneg := scalar_nonneg zero_le_one
  le_one := le_rfl
  tight := by
    have h : shift (0 : X) (1/2) ≤ shift 0 1 := scalar_mono (by norm_num)
    rw [gap, inf_of_le_right h, rk_shift, rk_shift]
    ring

theorem IsLamp.sup [LampOK X] {x y : X} : IsLamp x → IsLamp y → IsLamp (x ⊔ y) :=
  LampOK.sup_lamp

theorem IsLamp.inf [LampOK X] {x y : X} : IsLamp x → IsLamp y → IsLamp (x ⊓ y) :=
  LampOK.inf_lamp

namespace Lamp

variable (u v : Lamp X)

theorem nonneg : 0 ≤ u.val := u.isLamp.nonneg
theorem le_one : u.val ≤ shift 0 1 := u.isLamp.le_one

theorem val_injective : Function.Injective (val (X := X)) :=
  fun _ _ => Lamp.ext

instance : PartialOrder (Lamp X) := .lift val val_injective

instance : BoundedOrder (Lamp X) where
  bot := ⟨0, isLamp_zero⟩
  bot_le := nonneg
  top := ⟨_, isLamp_one⟩
  le_top := le_one

theorem val_le_val : u.val ≤ v.val ↔ u ≤ v := .rfl

@[simp] theorem val_bot : (⊥ : Lamp X).val = 0 := rfl
@[simp] theorem val_top : (⊤ : Lamp X).val = shift 0 1 := rfl

variable [LampOK X]

instance : Lattice (Lamp X) where
  sup u v := ⟨_, u.isLamp.sup v.isLamp⟩
  inf u v := ⟨_, u.isLamp.inf v.isLamp⟩
  le_sup_left _ _ := le_sup_left (α := X)
  le_sup_right _ _ := le_sup_right (α := X)
  sup_le _ _ _ := sup_le (α := X)
  inf_le_left _ _ := inf_le_left (α := X)
  inf_le_right _ _ := inf_le_right (α := X)
  le_inf _ _ _ := le_inf (α := X)

@[simp] theorem val_sup : (u ⊔ v).val = u.val ⊔ v.val := rfl
@[simp] theorem val_inf : (u ⊓ v).val = u.val ⊓ v.val := rfl

instance : Ranked (Lamp X) where
  rk u := rk u.val - rk (0 : X)
  rk_strictMono := fun _ _ h => sub_lt_sub_right (rk_strictMono (α := X) h) _
  rk_sup_add_rk_inf u v := by
    rw [val_sup, val_inf]
    linarith [rk_sup_add_rk_inf u.val v.val]

theorem rk_eq : rk u = rk u.val - rk (0 : X) := rfl

theorem rk_val : rk u.val = rk u + rk (0 : X) :=
  (sub_add_cancel _ _).symm

theorem rk_top : rk (⊤ : Lamp X) = BT.mass X := by
  rw [rk_eq, val_top, rk_shift]
  ring

theorem gap_val : gap u.val v.val = gap u v := by
  rw [gap, ← val_inf, rk_val, rk_val, gap, add_sub_add_right_eq_sub]

theorem rdist_val : rdist u.val v.val = rdist u v := by
  rw [rdist, gap_val, gap_val, rdist]

instance : RankCC (Lamp X) := by
  let := Ranked.metricSpace X
  let := Ranked.metricSpace (Lamp X)
  have h : Isometry (val (X := X)) := isometry_iff_dist_eq.mpr fun u v => rdist_val u v
  have hr : Set.range (val (X := X)) = {x | IsLamp x} := by
    ext x
    exact ⟨by rintro ⟨u,rfl⟩; exact u.isLamp, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have : CompleteSpace (Lamp X) := by
    rw [completeSpace_iff_isComplete_univ, ← isComplete_image_iff h.isUniformInducing,
      Set.image_univ, hr]
    exact LampOK.complete_lamp (X := X)
  exact RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice (Lamp X) := Ranked.completeLattice _

instance : CutOK (Lamp X) where
  rk_bot := by rw [rk_eq, val_bot, sub_self]

end Lamp


universe u

/-- Closure theorem interface: in a BT cone complete on intervals, the lamps form a complete lattice.
Closure proof: `lampAPI` in `OAI.Geometry.Langlands.RecognitionClosure` (or projection from
`recognitionAPI`). -/
class LampAPI : Prop where
  lampOK_rankCC (X : Type u) [Lattice X] [Ranked X] [BT X] [Zero X] [MetricSpace X]
    [BTMetric X] [RankCC X] [BTCone X] : LampOK X
  lampOK_btic (X : Type u) [Lattice X] [Ranked X] [BT X] [Zero X] [MetricSpace X]
    [BTMetric X] [CompleteSpace X] [BTCone X] : LampOK X

attribute [instance low] LampAPI.lampOK_rankCC
attribute [instance] LampAPI.lampOK_btic

end OAI.NumberTheory.Langlands
