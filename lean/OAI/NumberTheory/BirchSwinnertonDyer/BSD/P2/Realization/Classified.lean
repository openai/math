module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.BitTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity

/-!
# Classes and fields

A classified family of cuts is one that is realized, simultaneously
in every modulus, by a single privacy field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Box P3 CoeffMod SharedCat Probe Probe.Stone

variable (R : Realization)

/-- A family of cuts indexed by positive moduli. -/
abbrev BitCuts (D : R.Rect) := ∀ (m : ℕ) [NeZero m],
  Subobject ((R.bitTest m).obj (R.rectW.obj D))

structure Classifies {D : R.Rect} (a : R.B.up.Privacy) (X : R.BitCuts D) : Prop where
  low : R.q.up ≤ a
  high : a ≤ R.field D
  put (m : ℕ) [NeZero m] : R.bitPut m (X m) = a.group R.q.up (cyc m)

def Classified (D : R.Rect) (X : R.BitCuts D) : Prop :=
  ∃ a, R.Classifies a X

lemma bits_two : bits 2 = 1 := by
  rw [bits, ← testLog_eq (by decide : 1 < 2), div_self (testLog_pos _).ne']

variable {R} {D E : R.Rect} {X : R.BitCuts D} {Y : R.BitCuts E}
variable {a b : R.B.up.Privacy}

namespace Classifies

theorem classified (h : R.Classifies a X) : R.Classified D X := ⟨a,h⟩

theorem size_eq_of_width (h : R.Classifies a X) {w} (hw : a.Width R.q.up w)
    (m : ℕ) [NeZero m] : size (X m) = w * bits m := by
  have hm : 0 ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  rw [R.size_bitPut, h.put, hw.esize_group,
    show Nat.card (cyc m) = m from Nat.card_zmod m,
    ENNReal.toReal_ofReal (mul_nonneg hw.nonneg hm), bits, mul_div_assoc]

theorem width (h : R.Classifies a X) : a.Width R.q.up (size (X 2)) := by
  obtain ⟨w,hw⟩ := (R.field_width D).exists_of_le h.high
  rwa [h.size_eq_of_width hw, bits_two, mul_one]

theorem mono {Y : R.BitCuts D} (h : R.Classifies a X) (h' : R.Classifies b Y)
    (hab : a ≤ b) (m : ℕ) [NeZero m] : X m ≤ Y m := by
  rw [← R.bitPut_le_iff, h.put, h'.put]; exact Privacy.group_mono hab

theorem le_iff {Y : R.BitCuts D} (h : R.Classifies a X) (h' : R.Classifies b Y) :
    a ≤ b ↔ X 2 ≤ Y 2 := by
  have : Nontrivial (cyc 2) := inferInstanceAs (Nontrivial (ZMod 2))
  rw [← R.bitPut_le_iff, h.put, h'.put, Privacy.group_le_group h'.low]

theorem unique (h : R.Classifies a X) (h' : R.Classifies b X) : a = b :=
  le_antisymm ((h.le_iff h').mpr le_rfl) ((h'.le_iff h).mpr le_rfl)

theorem top (R : Realization) (D : R.Rect) :
    R.Classifies (R.field D) (D := D) (fun _ _ => ⊤) :=
  ⟨R.q_le_field D, le_rfl, fun m _ => R.bitPut_top m D⟩

theorem bot (R : Realization) (D : R.Rect) :
    R.Classifies R.q.up (D := D) (fun _ _ => ⊥) :=
  ⟨le_rfl, R.q_le_field D, fun m _ => (R.bitPut_bot m D).trans Privacy.group_self.symm⟩

theorem inf {Y : R.BitCuts D} (h : R.Classifies a X) (h' : R.Classifies b Y) :
    R.Classifies (a ⊓ b) (D := D) (fun m _ => X m ⊓ Y m) :=
  ⟨le_inf h.low h'.low, inf_le_of_left_le h.high,
    fun m _ => by rw [bitPut_inf, h.put, h'.put, Privacy.group_inf h'.low]⟩

theorem iInf {ι : Sort*} [Nonempty ι] {a : ι → R.B.up.Privacy} {X : ι → R.BitCuts D}
    (h : ∀ i, R.Classifies (a i) (X i)) :
    R.Classifies (⨅ i, a i) (D := D) (fun m _ => ⨅ i, X i m) :=
  ⟨le_iInf (fun i => (h i).low), iInf_le_of_le _ (h (Classical.arbitrary _)).high,
    fun m _ => by
      rw [Privacy.group_iInf _ fun i => (h i).low, bitPut, map_iInf, Subobject.push_iInf]
      exact iInf_congr fun i => (h i).put m⟩

theorem push (h : R.Classifies a X) (le : D ≤ E) :
    R.Classifies a (D := E) (fun m _ => (X m).push ((R.bitTest m).map (inc R.rectW le))) :=
  ⟨h.low, h.high.trans (R.field_mono le),
    fun m _ => by rw [bitPut_push, h.put]⟩

theorem pull (h : R.Classifies b Y) (le : D ≤ E) :
    R.Classifies (R.field D ⊓ b) (D := D)
      (fun m _ => (Y m).pull ((R.bitTest m).map (inc R.rectW le))) :=
  ⟨le_inf (R.q_le_field D) h.low, inf_le_left,
    fun m _ => by
      rw [← R.bitPut_push m le, Subobject.push_pull, bitPut_inf, bitPut_image, h.put,
        Privacy.group_inf h.low]⟩

end Classifies

theorem classifies_bitField {a : R.B.Privacy} (low : R.q ≤ a) (high : a ≤ R.rect D) :
    R.Classifies a.up (D := D) (fun m _ => R.bitField m D a) :=
  ⟨Privacy.up_mono low, Privacy.up_mono high, fun m _ => R.bitPut_field m high⟩

namespace Classified

def key (h : R.Classified D X) : R.B.up.Privacy := h.choose
theorem spec (h : R.Classified D X) : R.Classifies h.key X := h.choose_spec
theorem low (h : R.Classified D X) : R.q.up ≤ h.key := h.spec.low
theorem high (h : R.Classified D X) : h.key ≤ R.field D := h.spec.high
theorem width (h : R.Classified D X) : h.key.Width R.q.up (size (X 2)) := h.spec.width
theorem put (h : R.Classified D X) (m) [NeZero m] :
    R.bitPut m (X m) = h.key.group R.q.up (cyc m) := h.spec.put m

theorem size_eq (h : R.Classified D X) (m) [NeZero m] :
    size (X m) = size (X 2) * bits m :=
  h.spec.size_eq_of_width h.width m

theorem le_all {Y : R.BitCuts D} (h : R.Classified D X) (h' : R.Classified D Y)
    (le : X 2 ≤ Y 2) (m) [NeZero m] : X m ≤ Y m :=
  h.spec.mono h'.spec ((h.spec.le_iff h'.spec).mpr le) m

theorem top : R.Classified D (fun _ _ => ⊤) :=
  (Classifies.top ..).classified

theorem bot : R.Classified D (fun _ _ => ⊥) :=
  (Classifies.bot ..).classified

theorem inf {Y : R.BitCuts D} (h : R.Classified D X) (h' : R.Classified D Y) :
    R.Classified D (fun m _ => X m ⊓ Y m) :=
  (h.spec.inf h'.spec).classified

theorem iInf {ι : Sort*} {X : ι → R.BitCuts D} (h : ∀ i, R.Classified D (X i)) :
    R.Classified D (fun m _ => ⨅ i, X i m) := by
  cases isEmpty_or_nonempty ι
  · simp only [iInf_of_empty]; exact top
  · exact (Classifies.iInf (fun i => (h i).spec)).classified

theorem congr {Y : R.BitCuts D} (h : R.Classified D X)
    (e : ∀ m [NeZero m], X m = Y m) : R.Classified D Y := by
  have : X = Y := by funext m _; exact e m
  rwa [← this]

theorem push (h : R.Classified D X) (le : D ≤ E) :
    R.Classified E (fun m _ => (X m).push ((R.bitTest m).map (inc R.rectW le))) :=
  (h.spec.push le).classified

theorem pull (h : R.Classified E Y) (le : D ≤ E) :
    R.Classified D (fun m _ => (Y m).pull ((R.bitTest m).map (inc R.rectW le))) :=
  (h.spec.pull le).classified

end Classified

theorem classified_bitField (D : R.Rect) {a : R.B.Privacy} (low : R.q ≤ a) :
    R.Classified D (fun m _ => R.bitField m D a) :=
  (classifies_bitField (le_inf (R.q_le_rect D) low) inf_le_left).classified.congr
    (fun m _ => R.bitField_crop m D a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
