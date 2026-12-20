module
public import OAI.NumberTheory.EllipticRank.Gate.Stage
public import OAI.NumberTheory.EllipticRank.Gate.Bound
public import OAI.NumberTheory.EllipticRank.Housing.Mass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing
open scoped Classical

/-!
Each row receives translation from the preceding row. The `fuelSite`
sector belongs to the output row. We also consider the wrap-around hop,
although that output is dropped.
-/

namespace Stage
variable (t : Stage)

abbrev Haxis : Axis t.d := .inr 0

def prev : t.Row ≃ t.Row := Equiv.subRight 1

theorem offset_prev (i) : t.offset (t.prev i) = -t.offset i := by
  change t.offset (i-1) = _
  have odd : i.val % 2 ≠ (i-1).val % 2 := by
    have hn := NeZero.ne t.N
    by_cases h : i = 0
    · have ho : (1 : t.Row).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
      rw [h,Fin.val_sub,ho,Fin.val_zero,Nat.mod_eq_of_lt (show 2*t.N-1+0 < _ by omega)]; omega
    rw [Fin.val_sub_one_of_ne_zero h]; have := Fin.val_ne_zero_iff.mpr h; omega
  unfold offset
  split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem val_prev (i : t.Row) (h : i ≠ 0) : (t.prev i).val + 1 = i.val := by
  change (i-1).val + 1 = _
  rw [Fin.val_sub_one_of_ne_zero h]; have := Fin.val_ne_zero_iff.mpr h; omega

theorem offset_abs (i) : |t.offset i| = t.half := by
  unfold offset; split <;> simp [abs_of_pos t.half_range.1]

theorem offset_le (i) : |t.offset i| ≤ 1 := (t.offset_abs i).trans_le t.half_range.2

abbrev node (i : t.Row) (c : t.stock.C) := (t.stock.cell c).withH (t.offset i)

theorem goodNode (i c) : GoodCell t.toEnv (t.node i c) :=
  (t.fits.cells c).withH t.valid (t.offset_le i)

/-- Target momentum shift (horizontal component; vertical target v). -/
def hop (i : t.Row) (k : Axis t.d) := if k = t.Haxis then 2*t.offset i else 0

def cen (i : t.Row) (c : t.stock.C) := (t.node i c).center

def span (c : t.stock.C) := (t.stock.cell c).width t.toEnv 0

@[simp] theorem cen_H (i c) : t.cen i c t.Haxis = t.offset i := by
  simp [cen, node, Cell.center, Haxis]

@[simp] theorem span_tag (c k) : t.span c (.inr k) = t.eps := by simp [span,Cell.width]

@[simp] theorem span_H (c) : t.span c t.Haxis = t.eps := t.span_tag ..

theorem cen_off (i j c) {k} (h : k ≠ t.Haxis) : t.cen i c k = t.cen j c k := by
  cases k with
  | inl => rfl
  | inr a =>
    have : a ≠ 0 := fun e => h (by rw [e])
    simp [cen,node,Cell.center,this]

theorem cen_tag (i c a) : |t.cen i c (.inr a)| ≤ t.d :=
  (t.goodNode i c).tag_bdd _

theorem cen_prev (i c k) : t.cen i c k = t.cen (t.prev i) c k + t.hop i k := by
  unfold hop; split
  · subst k; rw [cen_H,cen_H,t.offset_prev]; ring
  · rw [add_zero]; exact t.cen_off _ _ _ (by assumption)

theorem cen_bdd (i c k) : |t.cen i c k| ≤ 2*t.M :=
  (t.goodNode i c).slope_all t.valid ((t.goodNode i c).center_mem t.valid) k

theorem span_bdd (c k) : t.eps ≤ t.span c k ∧ t.span c k ≤ 1 :=
  (t.fits.cells c).width_range t.valid k

theorem site_rect (i c) :
    (t.site i c : Set _) = rect (t.cen i c) (t.span c) :=
  (t.goodNode i c).sector t.valid

/-- Smaller cores, for crossing and activation geometry. -/
def trimSite (i : t.Row) (c : t.stock.C) :=
  cellSector t.toEnv ((t.node i c).core t.guard) t.guard

theorem trim_le (i c) : t.trimSite i c ≤ t.site i c :=
  ((t.goodNode i c).solid t.valid).core_le t.valid ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩
    ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩

theorem trim_tag (i c p) (h : p ∈ (t.trimSite i c).cone) :
    CellCone t.toEnv (t.node i c) p t.guard := by
  have S := (t.goodNode i c).solid t.valid
  have hp := ((S.core t.valid.guard_lt).cone t.valid t.valid.guard_lt).mp h
  exact hp.of_core S t.valid t.valid.guard_pos.le le_rfl

theorem trim_rect (i c) :
    (t.trimSite i c : Set _) =
    rect (t.cen i c) (fun k => (1-t.guard)*t.span c k) := by
  unfold trimSite
  have s := ((t.goodNode i c).solid t.valid).core t.valid.guard_lt
  rw [s.sector t.valid t.valid.guard_lt]
  congr 1
  ext (_|a)
  · rfl
  · rw [span_tag]; rfl

theorem trim_mass (i c) :
    (1 - t.s^3) * (t.site i c).mass ≤ (t.trimSite i c).mass :=
  (t.goodNode i c).core_mass t.valid ⟨t.valid.guard_pos.le,le_rfl⟩ ⟨t.valid.guard_pos.le,le_rfl⟩

theorem v_pos : 0 < t.v := by gpay geometry t

/-- Around the target shift. -/
def fuelSite (i : t.Row) : Sector (Axis t.d) :=
  .ofRect (fun k => t.hop i k / t.v)
    (fun _ => t.eps*t.margin / t.v)
    (fun _ => by gpay geometry t)

theorem fuel_cone {q} {i} (h : q ∈ (t.fuelSite i).cone) :
    0 ≤ q none / t.v ∧
    ∀ k, |q (some k) - q none / t.v * t.hop i k| ≤ q none / t.v * t.eps * t.margin / 2 := by
  obtain ⟨h,g⟩ := (Sector.cone_rect (Sector.coe_ofRect ..)).mp h
  refine ⟨div_nonneg h t.v_pos.le, fun k => ?_⟩
  convert g k using 1
  · congr 2; ring
  · ring
