module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar

/-!
# Hyper page fees

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Filter

variable (d : Desk K) (I : Batch) {x : ℕ} {u v : HP I K} {k m : ℕ → ℕ}

section
variable {I}

/-- Stamp-width spending fee. -/
abbrev spool (u : HP I K) :=
  HP.tag (K := K) (fun _ _ => sparePlace d.S) (HP.width u)

/-- Inside the hyper page for `v`, subtract stamp `u`. -/
def Chamber (x : ℕ) (u v : HP I K) : HD I K :=
  d.Pad x v - mark x u

private lemma wn (hu : 0 ≤ u) : 0 ≤ HP.width u :=
  (map_zero HP.width).ge.trans (HP.width_mono hu)

lemma spool_nonneg (hu : 0 ≤ u) : 0 ≤ d.spool u :=
  HP.tag_nonneg _ (wn hu)

lemma spool_mono : Monotone (d.spool (I := I)) := fun _ _ h =>
  HP.tag_mono _ (HP.width_mono h)

lemma spool_inf (hu : 0 ≤ u) (hv : d.Neat v) : d.spool u ⊓ v = 0 := by
  obtain ⟨h, t, ht⟩ := hv
  refine le_antisymm ?_ (le_inf (d.spool_nonneg hu) h)
  have g : v ≤ HP.stamp d.S (t ⊔ 0) := ht.trans (HP.stamp_mono _ le_sup_left)
  exact (inf_le_inf_left _ g).trans_eq (HP.tag_inf_stamp _ _
    (.of_forall fun _ _ => d.spare) (wn hu) le_sup_right)

lemma spend_nonneg (x : ℕ) (hu : 0 ≤ u) : 0 ≤ d.spend x u :=
  mark_nonneg.mpr (d.spool_nonneg hu)

lemma Pad_mono (x : ℕ) : Monotone (d.Pad (I := I) x) := fun _ _ h =>
  add_le_add_right (mark_le_mark.mpr (d.spool_mono h)) _

lemma leaf_anti (x : ℕ) : Antitone (d.leaf (I := I) x) := fun _ _ h =>
  sub_le_sub_left (mark_le_mark.mpr h) _

lemma leaf_le_start (x : ℕ) (hu : 0 ≤ u) : d.leaf x u ≤ d.start I x :=
  sub_le_self _ (mark_nonneg.mpr hu)

lemma start_le_Pad (x : ℕ) (hu : 0 ≤ u) : d.start I x ≤ d.Pad x u :=
  le_add_of_nonneg_right (d.spend_nonneg _ hu)

lemma Chamber_le (x : ℕ) (hu : 0 ≤ u) (v : HP I K) :
    d.Chamber x u v ≤ d.Pad x v :=
  sub_le_self _ (mark_nonneg.mpr hu)

lemma leaf_fee (x : ℕ) (u : HP I K) : d.start I x - d.leaf x u = mark x u :=
  sub_sub_cancel _ _

lemma Pad_fee (x : ℕ) (u : HP I K) : d.Pad x u - d.start I x = mark x (d.spool u) :=
  add_sub_cancel_left _ _

end

lemma Nice.neat {d : Desk K} {p : Pole K} (h : d.Nice p) :
    d.Neat ((HP.const I) p) := by
  obtain ⟨h₀,t,h⟩ := h
  refine ⟨(map_zero (HP.const I)).ge.trans (REC.hpc_mono h₀), HB.const I t, ?_⟩
  rw [HP.stamp_const]
  exact REC.hpc_mono h

lemma start_eq_charge (x : ℕ) : d.start I x = REC.charge I (d.zero x) := by
  rw [zero, map_sub, REC.charge_single]; rfl

lemma start_rect (x : ℕ) : (d.start I x).2 = 0 := by rw [start_eq_charge]; rfl

variable (P : Packets K)

lemma base_width (x : ℕ) :
    (P.hbed I d.b).w (d.base I) x = HB.const I (d.width x) := by
  rw [base, REC.charge, AddMonoidHom.comp_apply, Bed.w_rect]
  change HB.const I (d.b x) + HP.width ((HP.const I) (d.v x)) = _
  rw [HP.width_const, ← map_add]; rfl

lemma start_width (x i : ℕ) :
    (P.hbed I d.b).w (d.start I x) i =
      if i = x then 0 else HB.const I (d.width i) := by
  rw [start, Bed.w_sub, base_width, head, Bed.shift_mark]
  by_cases h : i = x
  · simp [h, HP.width_const, header_width]
  · simp [h]

section
variable {I}

lemma Pad_rect (x : ℕ) (u : HP I K) : (d.Pad x u).2 = 0 := by
  simp [Pad, spend, start_rect]

lemma Chamber_rect (x : ℕ) (u v : HP I K) : (d.Chamber x u v).2 = 0 := by
  simp [Chamber, Pad_rect]

lemma Pad_width (x i : ℕ) (u : HP I K) :
    (P.hbed I d.b).w (d.Pad x u) i =
      if i = x then HP.width u else HB.const I (d.width i) := by
  rw [Pad, Bed.w_add, start_width, spend, Bed.shift_mark]
  by_cases h : i = x <;> simp [h]

lemma Chamber_width (x i : ℕ) (u v : HP I K) :
    (P.hbed I d.b).w (d.Chamber x u v) i =
      if i = x then HP.width v - HP.width u else HB.const I (d.width i) := by
  rw [Chamber, Bed.w_sub, Pad_width, Bed.shift_mark]
  by_cases h : i = x <;> simp [h]

lemma leaf_width (x i : ℕ) (u : HP I K) :
    (P.hbed I d.b).w (d.leaf x u) i =
      if i = x then -HP.width u else HB.const I (d.width i) := by
  rw [leaf, Bed.w_sub, start_width, Bed.shift_mark]
  by_cases h : i = x <;> simp [h]

end

namespace Valid
variable {d} (h : d.Valid)
include h

private lemma high {a : HD I K} (r : a.2 = 0)
    (w : ∀ i, 0 ≤ (P.hbed I d.b).w a i ∨ (P.hbed I d.b).w a i = HB.const I (d.width i)) :
    (P.hbar I d.b).High a := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [r, Finsupp.coe_zero, Pi.zero_apply]; exact AddSubgroup.zero_mem _
  intro i
  change 0 ≤ (P.hbed I d.b).w a i
  rcases w i with g|g
  · exact g
  rw [g, ← map_zero (HB.const I)]
  exact ((HB.draw_const _).le (HB.draw_const _)).mpr (.of_forall fun _ _ => (h.warm i).le)

lemma base_high : (P.hbar I d.b).High (d.base I) :=
  high I P h rfl (fun _ => Or.inr (base_width ..))

lemma start_high (x : ℕ) : (P.hbar I d.b).High (d.start I x) :=
  high I P h (start_rect ..) (fun _ => by rw [start_width]; split <;> simp)

variable {I}

lemma Pad_high (x : ℕ) (hu : 0 ≤ u) : (P.hbar I d.b).High (d.Pad x u) :=
  high I P h (Pad_rect ..) (fun _ => by rw [Pad_width]; split <;> simp [wn hu])

lemma Chamber_high (x : ℕ) (hu : u ≤ v) : (P.hbar I d.b).High (d.Chamber x u v) :=
  high I P h (Chamber_rect ..) (fun _ => by
    rw [Chamber_width]; split <;> simp [HP.width_mono hu])

end Valid

namespace Shared

variable {d} {e : Desk K} (s : d.Shared x e)
include s

lemma head : d.head I x = e.head I x := by simp [Desk.head, s.header]

lemma stripe (k : ℕ → ℕ) : d.stripe I k = e.stripe I k := by
  simp [Desk.stripe, s.pins]

lemma base : d.base I ≤ e.base I := REC.charge_mono s.le

lemma start : d.start I x ≤ e.start I x := by
  rw [start_eq_charge, start_eq_charge]
  exact REC.charge_mono s.zero

section
variable {I}

lemma neat (hu : d.Neat u) : e.Neat u := by
  simpa only [Neat, s.pins] using hu

lemma spend (u : HP I K) : d.spend x u = e.spend x u := by
  simp [Desk.spend, s.pins]

lemma leaf (u : HP I K) : d.leaf x u ≤ e.leaf x u :=
  sub_le_sub_right (s.start I) _

lemma Pad (u : HP I K) : d.Pad x u ≤ e.Pad x u :=
  add_le_add (s.start I) (s.spend u).le

lemma Chamber (u v : HP I K) : d.Chamber x u v ≤ e.Chamber x u v :=
  sub_le_sub_right (s.Pad v) _

end

lemma Page (k : ℕ → ℕ) : d.Page I x k ≤ e.Page I x k := by
  rw [Desk.Page, Desk.Page, s.stripe]
  exact s.Pad _

lemma bill (k : ℕ → ℕ) : d.bill I x k ≤ e.bill I x k := by
  rw [Desk.bill, Desk.bill, s.stripe]
  exact s.leaf _

end Shared

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
