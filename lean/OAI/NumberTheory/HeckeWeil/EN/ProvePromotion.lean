module
public import OAI.NumberTheory.HeckeWeil.EN.Witness
public import OAI.NumberTheory.HeckeWeil.EN.PromoteBasic
public import OAI.NumberTheory.HeckeWeil.EN.ProveGrade
public import OAI.NumberTheory.HeckeWeil.EN.PromotionAPI

/-!
# Assembly of PromotionAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

section
variable [EmAPI] [ProjLaw G]

/-- Costing a promotion when a weaker demand is already met. The other
grade (`residue`) emits to that weaker probe, so apply `fresh`. -/
lemma promotedOver {x : G A} {f : Value A B} {y u : Em G B}
    (hu : 0 ≤ u) (hle : u ≤ y) (h : Emit x f u.val) : PromotedOver x f y u := by
  have e := residue_out h ((Em.emit_iff ..).mpr hle)
  constructor
  · rw [promote_len, defect_eq, Em.len_val, ← Em.len_val u]
    exact sub_le_sub_left (len_le e) _
  · rw [← Em.size_val y]
    linarith [fresh e hu, sq_nonneg (dist (residue x f y.val) u.val),
      residue_size x f y.val]
  · apply le_of_sq_le_sq _ dist_nonneg
    have d := residue_dist x f y.val u.val
    rw [diff, ← difference_emit h, Gate.dist_act, dist_tensor_right, Em.dist_val] at d
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans d

/-- Using an upper bound on the probe: residue receives from the probe;
use sort comparison with the upper bound. -/
lemma promote_size_defect (x : G A) (f : Value A B) {y : Em G B} {t : ℝ}
    (hy : y ≤ anchor t) :
    size (promote x f y.val) ^ 2 - size x ^ 2 ≤ 2 * t * defect x f y.val := by
  have h := sort (residue_in x f (member_self y.mem)) hy
  rw [Em.val_anchor, dist_self, anchor, dist_sq_shift_right, dist_sq_shift_right] at h
  rw [defect_eq]
  have s := residue_size x f y.val
  unfold size at *
  linarith [sq_nonneg (dist (residue x f y.val) y.val)]

variable [EA G]

lemma promoted {x : G A} (hx : Lower x 0) (f : Value A B) {y : Em G B}
    (hy : 0 ≤ y) (hc : Capped y) :
    Promoted x f y := by
  have l := (Em.lower_iff y 0).mpr (by simpa using hy)
  have z := promotedOver le_rfl hy (by simpa using hx.emit_anchor f :
    Emit x f (0 : Em G B).val)
  obtain ⟨_, _, _, hi⟩ := hc
  exact {
    lower := lower_grade2 ((hx.tensor l).act (Gate.difference f))
    emit := emit_promote hx f l ((Em.upper_iff ..).mpr hi) (member_self y.mem)
    over := promotedOver
    len_le := by simpa using z.len_le
    size_le := by simpa using z.size_le
    dist_le := z.dist_le
    size_defect := fun _ => promote_size_defect x f
  }

lemma written {a} {x : G A} (hx : Lower x a) {f : Value A B}
    {y : Em G (B ×ₑ C)} (hy : anchor a ≤ y) (hc : Capped y)
    (hp : Emit x f y.port.val) :
    Written a x f y := by
  obtain ⟨_, _, _, hi⟩ := hc
  obtain ⟨l, e⟩ := witness_emit f hx ((Em.lower_iff ..).mpr hy) ((Em.upper_iff ..).mpr hi)
    (member_self y.mem)
  obtain ⟨o, g⟩ := witness_recovery hx ⟨hy, hi⟩ hp
  refine ⟨l, e, g, ?_, ?_⟩
  · rw [← ENProof.grade_len, g, ← Em.len_val]
  · have h := offset_size x f y.val
    rw [o, Em.size_val, Em.size_val y] at h
    linarith

lemma eliminates {w : G (A ×ₑ C)} (hw : Lower w 0)
    (f : Value A B) {y : Em G (B ×ₑ C)} (hy : 0 ≤ y) (hc : Capped y)
    (h : Emit w (fun i u => (f i u.1, u.2)) y.val) :
    Eliminates w f y := by
  obtain ⟨_, _, _, hi⟩ := hc
  obtain ⟨p, k⟩ := witness_test (f := f) hw ((Em.upper_iff ..).mpr hi) h
  rw [← val_port] at p
  rw [← val_ker] at k
  refine ⟨p, ?_, ?_⟩
  · rw [← Em.len_val]
    linarith [ENProof.grade_len w, len_le k]
  · have hz : 0 ≤ y.ker := by
      have h' : anchor 0 ≤ y := by simpa using hy
      have g := ker_mono h'
      rw [← box_anchor, ker_box, anchor_zero] at g
      exact g
    linarith [ENProof.grade_size w, fresh k hz, sq_nonneg (dist (grade w).2 y.ker.val)]

end

lemma promotion (G : Geo s) [ProjLaw G] [EA G] : PromotionResults G where
  promote_len := ENProof.promote_len
  promote_dist := ENProof.promote_dist
  promote_size := ENProof.promote_size
  disp_promote x f y g := ENProof.disp_promote x f y g
  defect_promote := ENProof.defect_promote
  after_promote := ENProof.after_promote
  incoming_promote x f y g := ENProof.incoming_promote x f y g
  disp_witness := ENProof.disp_witness
  after_witness := ENProof.after_witness
  dist_witness := ENProof.dist_witness
  promoted := ENProof.promoted
  written := ENProof.written
  eliminates := ENProof.eliminates

/-- Promotion and witness rules. -/
theorem promotionAPI : PromotionAPI where
  toGradeAPI := gradeAPI
  promotion_inst := promotion

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
