module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Arithmetic of chord bands

See `Band`. Mesh, sums of gaps, and spacing of the mask exponents.
All bands have a minimum scale and minimum gap set explicitly in terms of
menu slots. The sum of gaps controls total entropy.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

variable [Request] [Design] [Forecast] {m : Menu}

namespace Spice
variable (m)

theorem slack_pos : 0 < slack m := by eprice []
theorem mesh_pos : 0 < mesh m := by eprice []

theorem start_pos : 0 < start m := by eprice []
theorem start_lt_long : start m < long m := by eprice []
theorem long_pos : 0 < long m := (start_pos m).trans (start_lt_long m)

theorem mesh_lt_long : mesh m < long m := by eprice []

theorem long_lt_first : long m < first m := lt_add_of_pos_left _ (start_pos m)
theorem first_pos : 0 < first m := (long_pos m).trans (long_lt_first m)

theorem mesh_lt_room : mesh m < db m - first m := by eprice []
theorem first_lt_db : first m < db m :=
  sub_pos.mp ((mesh_pos m).trans (mesh_lt_room m))

private theorem room : 0 < db m - first m := sub_pos.mpr (first_lt_db m)
private theorem many : 1 < (db m - first m) / mesh m :=
  (one_lt_div (mesh_pos m)).mpr (mesh_lt_room m)

theorem auxCount_pos : 0 < auxCount m := Nat.ceil_pos.mpr (zero_lt_one.trans (many m))
private theorem count : (0 : ℝ) < auxCount m := Nat.cast_pos.mpr (auxCount_pos m)

theorem auxCount_short : (auxCount m : ℝ) * short m = db m - first m :=
  mul_div_cancel₀ _ (count m).ne'

theorem short_pos : 0 < short m := div_pos (room m) (count m)

theorem short_le : short m ≤ mesh m := by
  apply (div_le_iff₀ (count m)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ (mesh_pos m)).mp (Nat.le_ceil _)

theorem short_lt_long : short m < long m := (short_le m).trans_lt (mesh_lt_long m)

theorem half_lt_short : mesh m / 2 < short m := by
  have low := many m
  have top : (auxCount m : ℝ) < 2 * ((db m - first m) / mesh m) := by
    rw [two_mul]
    exact (Nat.ceil_lt_add_one (zero_lt_one.trans low).le).trans
      (add_lt_add_right low _)
  rw [← mul_div_assoc, lt_div_iff₀ (mesh_pos m)] at top
  apply (lt_div_iff₀ (count m)).mpr
  rwa [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num), mul_comm (mesh m), mul_comm _ 2]

theorem tail_gap : mesh m < start m := by eprice []

end Spice

namespace Band
variable (a : Band m)

theorem gap_short {a : Band m} (ha : a ≠ 0) : a.gap = Spice.short m := ite_eq_right ha

theorem gap_antitone : Antitone (gap (m := m)) := by
  intro a b h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  rw [gap_short ((Fin.zero_le a).trans_lt h).ne']
  unfold gap; split
  · exact (Spice.short_lt_long m).le
  · exact le_rfl

theorem short_le_gap : Spice.short m ≤ a.gap := by
  unfold gap; split
  · exact (Spice.short_lt_long m).le
  · exact le_rfl

theorem gap_le_long : a.gap ≤ Spice.long m :=
  (gap_antitone (Fin.zero_le a)).trans_eq gap_zero

theorem gap_pos : 0 < a.gap := (Spice.short_pos m).trans_le a.short_le_gap

/-- Uniform slot bounds (also convenient to feed price tactics). -/
theorem gap_bounds : Spice.mesh m / 2 < a.gap ∧ a.gap ≤ Spice.long m :=
  ⟨(Spice.half_lt_short m).trans_le a.short_le_gap, a.gap_le_long⟩

theorem scale_lt_scope : a.scale < a.scope := sub_lt_self _ a.gap_pos

theorem scope_le {a b : Band m} (h : a < b) : a.scope ≤ b.scale := by
  have next : (a.val : ℝ) + 1 ≤ b.val := by
    exact_mod_cast Nat.succ_le_of_lt h
  rw [scale, le_sub_iff_add_le, gap_short ((Fin.zero_le a).trans_lt h).ne',
    scope, scope, add_assoc, ← add_one_mul]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right next (Spice.short_pos m).le)

theorem scale_strict : StrictMono (scale (m := m)) :=
  fun a _ h => a.scale_lt_scope.trans_le (scope_le h)

theorem scope_strict : StrictMono (scope (m := m)) :=
  fun _ b h => (scope_le h).trans_lt b.scale_lt_scope

theorem scope_last : (last m).scope = db m := by
  rw [scope, last, Fin.val_last, Spice.auxCount_short, add_sub_cancel]

theorem scope_le_db : a.scope ≤ db m :=
  (scope_strict.monotone (Fin.le_last _)).trans_eq scope_last

theorem start_le_scale : Spice.start m ≤ a.scale :=
  scale_zero.symm.trans_le (scale_strict.monotone (Fin.zero_le _))

theorem scale_bounds : Spice.start m ≤ a.scale ∧ a.scale < db m :=
  ⟨a.start_le_scale, a.scale_lt_scope.trans_le a.scope_le_db⟩

theorem scale_pos : 0 < a.scale := (Spice.start_pos m).trans_le a.start_le_scale

theorem scope_eq : a.scale + a.gap = a.scope := sub_add_cancel ..

theorem scope_bounds : Spice.first m ≤ a.scope ∧ a.scope ≤ db m :=
  ⟨scope_zero.symm.trans_le (scope_strict.monotone (Fin.zero_le _)), a.scope_le_db⟩

theorem scale_succ (i : Fin (Spice.auxCount m)) :
    scale (m := m) i.succ = scope i.castSucc := by
  rw [scale, gap_short (Fin.succ_ne_zero _), scope, scope, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_one_mul,
    ← add_assoc, add_sub_cancel_right]

theorem next_band :
    (∃ b > a, b.scale = a.scope) ∨ (a = last m ∧ a.scope = db m) := by
  cases a using Fin.lastCases with
  | last => exact .inr ⟨rfl, scope_last⟩
  | cast i => exact .inl ⟨i.succ, Fin.castSucc_lt_succ, scale_succ i⟩

theorem prev (ha : a ≠ 0) : ∃ b < a, b.scope = a.scale := by
  cases a using Fin.cases with
  | zero => exact (ha rfl).elim
  | succ i => exact ⟨i.castSucc, Fin.castSucc_lt_succ, (scale_succ i).symm⟩

theorem sum_gap : ∑ a : Band m, a.gap = db m - Spice.start m := by
  rw [Fin.sum_univ_succ, gap_zero]
  simp only [gap_short (Fin.succ_ne_zero _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Spice.auxCount_short, Spice.first]
  abel

theorem first_le_scale (ha : a ≠ 0) : Spice.first m ≤ a.scale :=
  scope_zero.symm.trans_le (scope_le ((Fin.zero_le a).lt_of_ne ha.symm))

theorem aux_bounds (ha : a ≠ 0) : a.gap ≤ Spice.mesh m ∧ Spice.first m ≤ a.scale :=
  ⟨(gap_short ha).trans_le (Spice.short_le m), a.first_le_scale ha⟩

end Band

namespace Hue

theorem band_mono : Monotone (band (m := m)) := by
  intro h k hl
  rcases hl.eq_or_lt with rfl | hl
  · exact le_rfl
  exact (Prod.Lex.lt_iff.mp hl).elim le_of_lt (fun h => h.1.le)

theorem gap_antitone {h k : Hue m} (hl : h ≤ k) : k.band.gap ≤ h.band.gap :=
  Band.gap_antitone (band_mono hl)

theorem sum_band (f : Band m → ℝ) :
    ∑ h : Hue m, f h.band = seats * ∑ a : Band m, f a := by
  rw [Fintype.sum_equiv ofLex (fun h : Hue m => f h.band) (fun p => f p.1) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

theorem sum_gap :
    ∑ h : Hue m, h.band.gap = seats * (db m - Spice.start m) := by
  rw [sum_band Band.gap, Band.sum_gap]

variable (h : Hue m)

/-- Top of a run. -/
private def head (m : Menu) (x : ℝ) : ℝ :=
  db m * c 8 + 1000000 * (seats * (db m - x))

private theorem slower : Antitone (head m) := by
  intro x y le
  unfold head
  gcongr

private theorem top : h.mask ≤ head m h.band.scale :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.band.gap_pos.le)) (by norm_num))

private theorem bottom :
    head m h.band.scope + 1000000 * h.band.gap ≤ h.mask := by
  have a : (h.seat.val : ℝ) + 1 ≤ seats := by exact_mod_cast h.seat.isLt
  rw [head, mask, ← Band.scope_eq]
  linarith only [mul_le_mul_of_nonneg_right a h.band.gap_pos.le]

theorem mask_low : db m * c 8 + 1000000 * h.band.gap ≤ h.mask :=
  (add_le_add ((show db m * c 8 = head m (db m) by simp [head]).le.trans
    (slower h.band.scope_le_db)) le_rfl).trans h.bottom

theorem mask_bounds :
    db m * c 8 ≤ h.mask ∧ h.mask ≤ db m * c 8 + 1e11 * db m := by
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) h.band.gap_pos.le)).trans h.mask_low
  · apply (h.top.trans (slower h.band.scale_pos.le)).trans
    rw [head, sub_zero, ← mul_assoc]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num [seats]) (db_pos m).le)

/-- Handles transitions out of the long band too. -/
theorem mask_gap {h k : Hue m} (lt : h < k) :
    k.mask + 1000000 * h.band.gap ≤ h.mask := by
  have split : h.band < k.band ∨ h.band = k.band ∧ h.seat < k.seat :=
    Prod.Lex.lt_iff.mp lt
  rcases split with l | ⟨e, l⟩
  · exact (add_le_add (k.top.trans (slower (Band.scope_le l))) le_rfl).trans h.bottom
  · rw [mask, mask, e]
    have a : (h.seat.val : ℝ) + 1 ≤ k.seat.val := by exact_mod_cast Nat.succ_le_of_lt l
    linarith only [mul_le_mul_of_nonneg_right a k.band.gap_pos.le]

theorem mask_anti : StrictAnti (mask (m := m)) :=
  fun h _ lt =>
    (lt_add_of_pos_right _ (mul_pos (by norm_num) h.band.gap_pos)).trans_le (mask_gap lt)

end Hue

/-! Optional scope enabling the slot bounds as hints to `eprice`. -/

namespace BandPrice
open scoped Ultra.Auction
attribute [scoped price_rule Band.gap] Band.gap_bounds
attribute [scoped price_rule Band.scale] Band.scale_bounds
attribute [scoped price_rule Band.scope] Band.scope_bounds
attribute [scoped price_rule Hue.mask] Hue.mask_bounds

end BandPrice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
