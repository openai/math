module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Axes
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Joint
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Legal
import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-!
# Cube axes and range lemmas
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube

open Mix Translation Cones Finset

variable {n d : ℕ} {a w : Fin d → ℚ} (p : Fin d → Post n)

lemma Y_nonempty (hd : 0 < d) : (Y d).Nonempty :=
  card_pos.mp (by rwa [card_Y])

lemma Y_mod : ∀ i ∈ Y d, i % 8 = 4 := by
  intro _ hi
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  unfold y; omega

lemma room : VMark.Room .E (Y d) (zs p) :=
  ⟨(Y_disjoint p).mono_right (frames p).mark_sub,
    (frames_valid p).color_mark _⟩

lemma zFrame_axes : (zFrame p).axes = zs p := by
  simp [zFrame]

lemma refFrame_axes : (refFrame p).axes = (marks p).refs := by
  rw [marks_refs]; simp [refFrame, Frame.aux]

lemma split_frames : zFrame p ⊔ refFrame p = frames p := (frames p).split

lemma apart_frames : (zFrame p).Apart (refFrame p) := (frames_valid p).split

lemma yWidth_dp (ha : ∀ i, 0 < a i) : (yWidth a).DP (Y d) :=
  ⟨⟨diagWidth_width .., (posDefOn_diagWidth y_injective).mpr ha⟩, diagWidth_isDiag ..⟩

lemma diag : (marks p).diag a w = yWidth a + zWidth p w := rfl

lemma diag_tail {ta tw : ℚ} :
    (marks p).tail ta tw =
    yWidth (d := d) (fun _ => ta) + zWidth p (fun _ => tw) :=
  diag p

lemma refFrame_ok {x : HMat ℕ} :
    (refFrame p).OK x ↔ x.Width (marks p).refs := by
  rw [marks_refs]
  exact Frame.ok_mk_aux

lemma zFrame_ok {x : HMat ℕ} :
    (zFrame p).OK x ↔ x.PD (zs p) := by
  rw [zFrame, Frame.ok_mk_mark, and_iff_right (frames_valid p).color_mark]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.width,h.pd⟩⟩

lemma diagonal_yWidth (a : Fin d → ℚ) (i : Fin d) :
    (yWidth a).diagonal (y i) = a i :=
  diagonal_diagWidth y_injective _ _

variable {p} (hp : Spread p)
include hp

lemma diagonal_zWidth (w : Fin d → ℚ) (i : Fin d) :
    (zWidth p w).diagonal (mate p (y i)) = w i := by
  rw [mate_y]
  exact diagonal_diagWidth hp.z_injective _ _

lemma zWidth_dp (hw : ∀ i, 0 < w i) : (zWidth p w).DP (zs p) := by
  rw [zs, ← marks_Zs]
  exact ⟨⟨diagWidth_width .., (posDefOn_diagWidth (marks_valid hp).z).mpr hw⟩,
    diagWidth_isDiag ..⟩

lemma zWidth_ok (hw : ∀ i, 0 < w i) : (zFrame p).OK (zWidth p w) :=
  (zFrame_ok p).mpr (zWidth_dp hp hw).toPD

lemma diag_dp (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    ((marks p).diag a w).DP (marks p).markers :=
  ⟨⟨(marks p).width_diag ..,
      (marks_valid hp).posDefOn_diag.mpr ⟨ha,hw⟩⟩, (marks p).diag_isDiag ..⟩

variable {ta tw : ℚ}

lemma diag_mem (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) (u : Finset ℕ) :
    (marks p).diag a w ∈ mixedDom (marks p).markers u ((marks p).tail ta tw) :=
  ⟨((marks p).width_diag ..).mono subset_union_left, ((marks_valid hp).diag_mem ha hw).2⟩

lemma diag_mem_tail (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) :
    (marks p).diag a w ∈ tail p ta tw :=
  diag_mem hp ha hw ∅

omit hp in
lemma tail_mem_iff {x : HMat ℕ} :
    x ∈ tail p ta tw ↔
      x.Width (marks p).markers ∧
      (x - (marks p).tail ta tw).PosDefOn (marks p).markers := by
  rw [tail, mem_mixedDom, union_empty]

omit hp in
lemma tail_le {x : HMat ℕ} (hx : x ∈ tail p ta tw) : (marks p).tail ta tw ≤ x := by
  obtain ⟨hw,h⟩ := tail_mem_iff.mp hx
  exact sub_nonneg.mp (h.nonneg (hw.sub ((marks p).width_tail ..)).on)

lemma tail_dp (ha : 0 < ta) (hw : 0 < tw) :
    ((marks p).tail ta tw).DP (marks p).markers :=
  diag_dp hp (fun _ => ha) (fun _ => hw)

omit hp in
lemma tail_subset (p : Fin d → Post n) (ha : 0 ≤ ta) (hw : 0 ≤ tw) :
    tail p ta tw ⊆ Pen.pdDom (marks p).markers := by
  intro x hx
  obtain ⟨h,k⟩ := tail_mem_iff.mp hx
  have nn : 0 ≤ (marks p).tail ta tw := by
    simpa using (marks p).tail_mono ha hw
  exact ⟨h,k.of_le (sub_le_self _ nn)⟩

variable {Λ : Type*} [Add Λ]

lemma offset_valid (τ : ℕ → Λ) : (offset p τ).Valid (Y d) (zs p) :=
  ⟨subset_rfl, fun _ => mate_mem _, mate_inj hp⟩

namespace Safe

variable {B : Box} {e L : ℝ} (h : Safe B ta tw e L)
omit hp
include h

lemma valid (d : ℕ) : (Event.coneConst (Y d) e L).Valid B (Y d) := by
  unfold Event.coneConst Event.cone Event.Valid
  simpa [Atom.Valid] using Test.valid_const (e := e) (subset_rfl (a := Y d)) h.slope

lemma small' : e < cap ta tw B.lo :=
  lt_of_le_of_lt (by linarith only [h.pos]) h.small

lemma small_mono {x y t : ℝ} (hx : ta ≤ x) (hy : tw ≤ y) (ht : B.lo ≤ t) :
    4*e < cap x y t :=
  h.small.trans_le (cap_mono (Rat.cast_pos.mpr h.ta_pos) (Rat.cast_pos.mpr h.tw_pos)
    hx hy ht)

include hp

lemma small_diag (ha : ∀ i, ta ≤ a i) (hw : ∀ i, tw ≤ w i)
    {i : ℕ} (hi : i ∈ Y d) {t : ℝ} (ht : B.lo ≤ t) :
    let b := (marks p).diag a w
    4 * e < cap (b.diagonal i) (b.diagonal (mate p i)) t := by
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  rw [mate_y]
  change 4 * e < cap (((marks p).diag a w).diagonal ((marks p).Y j))
    (((marks p).diag a w).diagonal ((marks p).Z j)) t
  rw [(marks_valid hp).diagonal_diag_Y,(marks_valid hp).diagonal_diag_Z]
  exact h.small_mono (Rat.cast_le.mpr (ha j)) (Rat.cast_le.mpr (hw j)) ht

lemma legal (τ : ℕ → Λ)
    (ha : ∀ i, ta ≤ a i) (hw : ∀ i, tw ≤ w i) :
    (Event.coneConst (Y d) e L).Legal B (offset p τ) ((marks p).diag a w) :=
  Event.legal_coneConst.mpr fun _ hi _ ht =>
    (show e ≤ 4*e by linarith only [h.pos]).trans_lt (h.small_diag hp ha hw hi ht.1)

lemma tail_legal (τ : ℕ → Λ) :
    (Event.coneConst (Y d) e L).Legal B (offset p τ) ((marks p).tail ta tw) :=
  h.legal hp τ (fun _ => le_rfl) (fun _ => le_rfl)

lemma event_tail (τ : ℕ → Λ) :
    tail p ta tw ⊆ (Event.coneConst (Y d) e L).tail (Y d ∪ zs p) B (offset p τ) := by
  rw [zs, ← marks_markers]
  intro b hb
  exact ⟨(tail_mem_iff.mp hb).1, (marks p).tail ta tw,
    ⟨tail_dp hp h.ta_pos h.tw_pos, h.tail_legal hp τ⟩, tail_le hb⟩

end Safe
end OAI.NumberTheory.BSD.RADCOM.C13.Cube
