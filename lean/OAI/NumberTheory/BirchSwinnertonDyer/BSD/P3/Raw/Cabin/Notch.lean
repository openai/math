module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Rotor

/-!
# Marked denominator

Use a notched folio also at arbitrary denominator; in particular,
raising such a denominator by an away-pole does not affect a marked
band. This file also gives guard calculations, via the frame rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4

variable {C : Context} (b : Cabin C) (M : FAb) (a : Spokes)

abbrev notch (p : Cut Pole) (J : b.T) : Folio b.T :=
  ⟨b.stamp a p :: b.spokes a,J⟩

abbrev Notch (p : Cut Pole) : Sh b.I b.T (Curr C) :=
  QSlot (b.X M) (b.stamp a p :: b.spokes a)

abbrev nick (i : ℝ) (p : Cut Pole) : Cut b.T := unaryCut (b.axis i) p

lemma notch_mono (p) : Monotone (b.notch a p) :=
  fun _ _ l => Folio.le_of_subset l fun _ => id


abbrev back (a : Spokes) (i : ℝ) : Cut Seam :=
  revCut ⟨(a.spoke i).seam,(a.spoke i).seam_nonneg⟩

abbrev Neutral (p : Cut Pole) (u : Cut b.T) :=
  SlotAcyclic (RΓ (b.X M)) (u :: b.stamp a p :: b.spokes a)

namespace Fits
variable {b a} (h : b.Fits a) {i : ℝ} {p q g : Cut Pole}
include h

lemma regular_notch (p) :
    QSlot.Regular (b.X M) (b.stamp a p :: b.spokes a) :=
  h.regular_mark M.obj _ _

lemma neutral_inc {u} (hu : b.Neutral M a p u) :
    ∀ d, IsIso (QSlot.inc (b.Notch M a p) u d) :=
  ((b.isSheaf M).iso_qslot_iff (h.regular_notch M p)).mpr hu

lemma notch_iso {u} (hu : b.Neutral M a p u)
    {J K : b.T} (s : Folio.Sends (b.X M) (b.notch a p J) (b.notch a p K))
    (e : J + u.val = K) : IsIso s.res := by
  have e' : J = K - u.val := eq_sub_of_add_eq e
  subst J
  rw [s.res_of_deg]
  have := h.neutral_inc M hu K
  exact inferInstanceAs (IsIso ((sections ..).map (QSlot.inc (b.Notch M a p) u K)))

lemma rule_back (hi : a.Leaf i) (c : costPin (back a i).val p.val g.val) :
    FrameRule (b.seam a i) (b.stamp a p) (b.nick i g) := by
  have ne : b.axis a.root ≠ b.axis i :=
    fun e => hi.2 (b.axis_inj (h hi.1) h.hub e.symm)
  rw [seam,← seamCut_rev]
  exact .costPin ne c

lemma killed_back (hi : a.Leaf i) (c : costPin (back a i).val p.val g.val) :
    QSlot.Killed (b.Notch M a p) (b.nick i g) := by
  apply ((b.frame M).killed_pair (b.isSheaf M) (h.rule_back hi c)).of_epi
    (QSlot.res _ _ _ (fun u hu => QSlot.killed _ ?_))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact List.mem_cons_of_mem _ (b.seam_mem a hi)
  · exact List.mem_cons_self

lemma neutral_leaf (hi : a.Leaf i) (c : costPin (back a i).val p.val g.val)
    (sep : apart g.val q.val) :
    b.Neutral M a p (b.nick i q) := by
  apply ((b.frame M).paid (h.rule_back hi c) sep).subset
  simp [nick,b.seam_mem a hi]

end Fits

variable {p q g : Cut Pole}

lemma neutral_root (sep : apart p.val q.val) :
    b.Neutral M a p (b.stamp a q) := by
  have h : SlotAcyclic (RΓ (b.X M)) [b.stamp a p,b.stamp a q] := (b.frame M).cr _ sep
  apply h.subset
  simp

open Rx

lemma cost_back {i} (hp : p.val.IsPin)
    (h : Guards (ofSeam (a.spoke i).profile.transpose) (ofX p.val) g.val) :
    costPin (back a i).val p.val g.val :=
  (Seam.costPin_iff ..).mpr ⟨_,_,rfl,rfl,p.property,hp,h⟩

lemma mark_val (v) {t : ℝ} (ht : 0 ≤ t) :
    (mark v t).val = t • Pole.atBase v := by simp [mark,ht]

lemma mark_pin (v t) : (mark v t).val.IsPin :=
  (Pole.isPin_atBase v).smul _

lemma mark_back (i) (v t) :
    ∃ r, costPin (back a i).val (mark v t).val (mark v r).val := by
  have hb : (back a i).val.Capped :=
    .of_edge (a.spoke i).compact.transpose
  obtain ⟨r,h⟩ := RefinesPole.exists_costPin Pole (back a i) hb v ⟨max t 0,le_max_right ..⟩
  refine ⟨r.val, ?_⟩
  rw [mark_val _ r.property]
  exact h

/-- A pole avoids a place. -/
def Away (q : Pole) (v : Place ℚ) : Prop :=
  ∀ x : AbsPlace, x.base = v → q (.inl x) = 0

lemma Away.sep {q : Pole} {v} (h : Away q v) (t) : apart (mark v t).val q := by
  rw [Pole.apart_def]
  rintro (x|z)
  · by_cases e : x.base = v
    · exact Or.inr (h x e)
    · left; simp [mark,Pole.atBase_inl,e]
  · left; simp [mark]

lemma away_uniform (p : Ceiling) {v} (h : p v = 0) : Away (Pole.uniform p) v := by
  intro x e; rw [Pole.uniform_inl,e,h]

variable {b a}

lemma Fits.neutral_away (h : b.Fits a) {i : ℝ} (hi : i ∈ a.face)
    {v} (hq : Away q.val v) (t) : b.Neutral M a (mark v t) (b.nick i q) := by
  obtain rfl|ne := eq_or_ne i a.root
  · exact b.neutral_root M a (hq.sep t)
  · obtain ⟨r,c⟩ := mark_back a i v t
    exact h.neutral_leaf M ⟨hi,ne⟩ c (hq.sep r)

variable {D E : Sheet C} {a' : Spokes}

lemma Covers.reads_guardImpl (h' : b.Covers E a') (v)
    (d : D ≤ E) (s : a ≤ a') (ne : a.root ≠ a'.root)
    {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (g : Guards (ofSeam (a'.spoke a.root).profile.transpose)
      (ofX (l' • Pole.atBase v)) (l • Pole.atBase v)) :
    b.Reads M D E a a' v 0 l 0 l' := by
  have cost : costPin (back a' a.root).val (mark v (l'-0)).val (mark v (l-0)).val := by
    apply cost_back _ (mark_pin _ _)
    rwa [sub_zero,sub_zero, mark_val _ hl', mark_val _ hl]
  have hi : a'.Leaf a.root := ⟨s.1 a.root_mem,ne⟩
  have le : (b.slice D a v 0 l).d ≤ (b.slice E a' v 0 l').d := by
    simpa [slice,marked] using b.rect_mono d
  exact ⟨le, (h'.fits.killed_back M hi cost).mono (show (_ : b.T) ≤ _ + _ from
    le_add_of_nonneg_right (sub_nonneg.mpr le))⟩

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
