module

public import OAI.NumberTheory.HeckeWeil.AR.Rank

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*}

section
variable [Top L] [Len L]

/-- Length of the quotient by this cut (length in the dual lattice). -/
def qlen (X : L) : ℝ := len (⊤ : L) - len X

theorem qlen_add_len (X : L) : qlen X + len X = len (⊤ : L) := sub_add_cancel _ _

@[simp] theorem qlen_top : qlen (⊤ : L) = 0 := sub_self _

theorem qlen_le_qlen_iff {X Y : L} : qlen X ≤ qlen Y ↔ len Y ≤ len X :=
  sub_le_sub_iff_left _

theorem qlen_eq_qlen_iff {X Y : L} : qlen X = qlen Y ↔ len X = len Y := by
  unfold qlen; simp

theorem qlen_sub_qlen (X Y : L) : qlen X - qlen Y = len Y - len X := by unfold qlen; ring

section
variable [TopologicalSpace L] [ContinuousLen L]

@[fun_prop] theorem continuous_qlen : Continuous (qlen : L → ℝ) :=
  continuous_const.sub continuous_len

theorem _root_.Filter.Tendsto.qlen {ι : Type*} {l : Filter ι} {f : ι → L} {a : L}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => qlen (f i)) l (𝓝 (qlen a)) :=
  (continuous_qlen.tendsto _).comp hf

end
end

section
variable [ValLat L] [OrderTop L]

theorem qlen_nonneg (X : L) : 0 ≤ qlen X := sub_nonneg.mpr (len_mono le_top)

theorem qlen_anti : Antitone (qlen : L → ℝ) :=
  fun _ _ h => qlen_le_qlen_iff.mpr (len_mono h)

theorem qlen_val (X Y : L) : qlen (X ⊓ Y) + qlen (X ⊔ Y) = qlen X + qlen Y := by
  unfold qlen; linarith only [len_val X Y]

theorem gap_top_left (X : L) : gap ⊤ X = qlen X := by simp [gap, qlen]

theorem d1_top_left (X : L) : d1 ⊤ X = qlen X := by simp [d1, gap, qlen]

theorem qlen_inf_le (X Y : L) : qlen (X ⊓ Y) ≤ qlen X + qlen Y := by
  rw [← qlen_val]; exact le_add_of_nonneg_right (qlen_nonneg _)

theorem qlen_finset_inf_le {ι : Type*} (s : Finset ι) (f : ι → L) :
    qlen (s.inf f) ≤ ∑ i ∈ s, qlen (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.inf_insert, Finset.sum_insert h]
    exact (qlen_inf_le _ _).trans (add_le_add le_rfl ih)

section
variable [Strict L]

theorem strictAnti_qlen : StrictAnti (qlen : L → ℝ) :=
  fun _ _ h => sub_lt_sub_left (strictMono_len h) _

theorem eq_of_qlen_le {X Y : L} (h : X ≤ Y) (e : qlen X ≤ qlen Y) : X = Y := by
  by_contra ne; exact (strictAnti_qlen (lt_of_le_of_ne h ne)).not_ge e

theorem eq_of_qlen_eq {X Y : L} (h : X ≤ Y) (e : qlen X = qlen Y) : X = Y :=
  eq_of_qlen_le h e.le

theorem qlen_eq_zero {X : L} : qlen X = 0 ↔ X = ⊤ :=
  ⟨fun h => eq_of_qlen_eq le_top (h.trans qlen_top.symm), fun h => h ▸ qlen_top⟩

end
end

section
variable [RankLat L]

@[simp] theorem qlen_bot : qlen (⊥ : L) = total L := by simp [qlen]

theorem qlen_le_total (X : L) : qlen X ≤ total L := sub_le_self _ (len_nonneg _)

theorem qlen_eq_total {X : L} : qlen X = total L ↔ X = ⊥ :=
  ⟨fun h => (eq_of_qlen_eq bot_le (qlen_bot.trans h.symm)).symm, fun h => h ▸ qlen_bot⟩

end

open OrderDual

namespace DualLen

scoped instance [Top L] [Len L] : Len Lᵒᵈ where len x := qlen (ofDual x)

end DualLen
open scoped DualLen

theorem len_toDual [Top L] [Len L] (X : L) : len (toDual X) = qlen X := rfl

theorem qlen_ofDual [Top L] [Len L] (X : Lᵒᵈ) : qlen (ofDual X) = len X := rfl

section
variable [ValLat L] [OrderTop L]

namespace DualLen

scoped instance : ValLat Lᵒᵈ where
  len_mono := fun {x y} h => qlen_anti (show ofDual y ≤ ofDual x from h)
  len_val x y := by rw [add_comm]; exact qlen_val (ofDual x) (ofDual y)

scoped instance [Strict L] : Strict Lᵒᵈ where
  strictMono_len := fun {x y} h => strictAnti_qlen (show ofDual y < ofDual x from h)

end DualLen

theorem gap_toDual (X Y : L) : gap (toDual X) (toDual Y) = gap Y X := by
  change qlen X - qlen (X ⊔ Y) = len Y - len (Y ⊓ X)
  rw [qlen_sub_qlen, inf_comm]
  linarith only [len_val X Y]

theorem d1_toDual (X Y : L) : d1 (toDual X) (toDual Y) = d1 X Y := by
  rw [d1, d1, gap_toDual, gap_toDual, add_comm]

end

section
variable [RankLat L]

namespace DualLen

scoped instance : RankLat Lᵒᵈ where
  len_bot := qlen_top (L := L)
  strict := inferInstance
  complete := (inferInstance : CompleteSpace L)
  dist_eq_d1 x y := (dist_eq_d1 (ofDual x) (ofDual y)).trans (d1_toDual _ _).symm

end DualLen

theorem total_orderDual : total Lᵒᵈ = total L := qlen_bot (L := L)

theorem qlen_toDual (X : L) : qlen (toDual X) = len X := by
  rw [qlen, len_top, total_orderDual, len_toDual, qlen, len_top]; ring

end

end OAI.NumberTheory.HeckeWeil.AR
