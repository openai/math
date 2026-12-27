module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.Probe.Stone.Privacy
open SharedCat RAb

universe u

variable {P : Probe.{u}} {B : P.Stone} (S q : B.Privacy)
variable (M : Type u) [AddCommGroup M]

theorem h_group : h (S.group q M).part ⊥ = S.info q M := by
  rw [part_group, h_box_univ]

theorem esize_group : esize (S.group q M) = S.info q M := by
  rw [esize_eq]; exact h_group ..

theorem elen_W : elen (q.W M) = (⊤ : B.Privacy).info q M := by
  rw [← h_group, group_top, Subobject.part_top]
  rfl

variable {S q} {s t : ℝ}

theorem Width.esize_group (hs : S.Width q s) (M : Type u) [AddCommGroup M] [Finite M] :
    esize (S.group q M) = ENNReal.ofReal (s * Real.log (Nat.card M)) := by
  rw [Privacy.esize_group, hs.info_eq]

variable {T : B.Privacy}

theorem part_preimage_bot_modulo (ht : q ≤ T) :
    (⊥ : (T.W M).Part).preimage (B.modulo ht M) = (T.group q M).part := by
  rw [← kernel_modulo ht, Subobject.part_kernel]

variable {M}

theorem part_preimage_image_modulo (ht : q ≤ T) (A : (q.W M).Part) :
    (A.image (B.modulo ht M)).preimage (B.modulo ht M) = A + (T.group q M).part := by
  rw [Part.preimage_image, ← Part.bot_eq_zero, part_preimage_bot_modulo]

variable (S)

theorem box_preimage_modulo (ht : q ≤ T) (A : Set M) :
    (S.box T A).preimage (B.modulo ht M) = S.box q A + (T.group q M).part := by
  rw [← S.box_image_modulo ht, part_preimage_image_modulo]

theorem h_box_group (ht : q ≤ T) (A : Set M) :
    h (S.box q A) (T.group q M).part = S.info T A := by
  rw [← part_preimage_bot_modulo M ht, ← h_image, box_image_modulo, h_box]

theorem h_box_add_group (ht : q ≤ T) (A : Set M) (S' : B.Privacy) (D : Set M) :
    h (S.box q A) (S'.box q D + (T.group q M).part) =
      h (S.box T A) (S'.box T D) := by
  rw [← S'.box_preimage_modulo ht, ← h_image, box_image_modulo]

variable (M)

theorem h_group_group (ht : q ≤ T) :
    h (S.group q M).part (T.group q M).part = S.info T M := by
  rw [← part_preimage_bot_modulo M ht, ← h_image, part_group, box_image_modulo, h_box_univ]

variable {M S}

theorem info_add_inf_group (ht : q ≤ T) :
    S.info q M = S.info T M + (S ⊓ T).info q M := by
  rw [← h_group, ← S.h_group_group M ht, ← h_group,
    h_trans_subobject (group_mono (show S ⊓ T ≤ S from inf_le_left)) bot_le,
    group_inf ht, Subobject.part_inf, h_inf_self]

private theorem binary (S q : B.Privacy) :
    S.info q Bool = S.info q (ULift.{u} (Fin 2)) :=
  S.info_card q (by simp [Nat.card_eq_fintype_card])

theorem info_add_inf_bool (ht : q ≤ T) :
    S.info q Bool = S.info T Bool + (S ⊓ T).info q Bool := by
  rw [binary S q, binary S T, binary (S ⊓ T) q, info_add_inf_group ht]

@[simp]
theorem info_bool_eq_zero : S.info q Bool = 0 ↔ S ≤ q := by
  rw [binary, ← h_group, h_eq_zero, ← group_le_group (M := ULift.{u} (Fin 2)) (le_refl q),
    group_self, ← Subobject.part_le_iff, Subobject.part_bot]

@[simp]
theorem width_zero : S.Width q 0 ↔ S ≤ q := by
  constructor
  · intro h
    simpa using h.bool
  · exact fun h => ⟨le_rfl, by simpa⟩

private theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem exists_width : (∃ s, S.Width q s) ↔ S.info q Bool ≠ ∞ := by
  constructor
  · rintro ⟨s, h⟩; rw [h.bool]; simp
  · intro h
    refine ⟨(S.info q Bool).toReal / Real.log 2, div_nonneg ENNReal.toReal_nonneg log2_pos.le, ?_⟩
    rw [div_mul_cancel₀ _ log2_pos.ne', ENNReal.ofReal_toReal h]

namespace Width

theorem mono (hs : S.Width q s) (ht : T.Width q t) (hst : S ≤ T) : s ≤ t := by
  rw [← mul_le_mul_iff_left₀ log2_pos, ← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ht.nonneg log2_pos.le), ← hs.bool, ← ht.bool]
  exact info_mono q hst Bool

theorem unique (hs : S.Width q s) (ht : S.Width q t) : s = t :=
  le_antisymm (mono hs ht le_rfl) (mono ht hs le_rfl)

theorem eq_zero_iff (hs : S.Width q s) : s = 0 ↔ S ≤ q :=
  ⟨fun e => width_zero.mp (e ▸ hs), fun h => hs.unique (width_zero.mpr h)⟩

theorem exists_of_le (hs : S.Width q s) (hts : T ≤ S) : ∃ t, T.Width q t :=
  exists_width.mpr (ne_top_of_le_ne_top (exists_width.mp ⟨s,hs⟩) (info_mono q hts Bool))

/-- Width after making `T` quiet. -/
theorem sub_inf (hs : S.Width q s) (ht : (S ⊓ T).Width q t) (hqt : q ≤ T) :
    S.Width T (s - t) := by
  have hd : 0 ≤ s - t := sub_nonneg.mpr (ht.mono hs inf_le_left)
  refine ⟨hd, (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := t * Real.log 2))).mp ?_⟩
  rw [← ENNReal.ofReal_add (mul_nonneg hd log2_pos.le) (mul_nonneg ht.nonneg log2_pos.le),
    ← add_mul, sub_add_cancel, ← ht.bool, ← hs.bool, ← info_add_inf_bool hqt]

theorem sub (hs : S.Width q s) (ht : T.Width q t) (hqt : q ≤ T) (hts : T ≤ S) :
    S.Width T (s - t) :=
  hs.sub_inf (by rwa [inf_eq_right.mpr hts]) hqt

theorem add_inf (hs : S.Width T s) (ht : (S ⊓ T).Width q t) (hqt : q ≤ T) :
    S.Width q (s + t) := by
  refine ⟨add_nonneg hs.nonneg ht.nonneg, ?_⟩
  rw [info_add_inf_bool hqt, hs.bool, ht.bool, add_mul,
    ENNReal.ofReal_add (mul_nonneg hs.nonneg log2_pos.le) (mul_nonneg ht.nonneg log2_pos.le)]

theorem add (hs : S.Width T s) (ht : T.Width q t) (hqt : q ≤ T) (hts : T ≤ S) :
    S.Width q (s + t) :=
  hs.add_inf (by rwa [inf_eq_right.mpr hts]) hqt

theorem le_iff (hs : S.Width q s) (ht : (S ⊓ T).Width q t) (hqt : q ≤ T) :
    S ≤ T ↔ s = t := by
  rw [← (hs.sub_inf ht hqt).eq_zero_iff, sub_eq_zero]

theorem eq_of_le (hs : S.Width q s) (ht : T.Width q s) (hqs : q ≤ S) (hst : S ≤ T) :
    S = T :=
  le_antisymm hst ((ht.sub hs hqs hst).eq_zero_iff.mp (sub_self _))

theorem lt (hs : S.Width q s) (ht : T.Width q t) (hqs : q ≤ S) (hst : S < T) :
    s < t :=
  (hs.mono ht hst.le).lt_of_ne fun e => hst.ne (hs.eq_of_le (e.symm ▸ ht) hqs hst.le)

end Width

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
