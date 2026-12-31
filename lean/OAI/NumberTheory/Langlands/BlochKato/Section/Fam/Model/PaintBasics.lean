module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Paint
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Algebra of modifications

All valid for arbitrary bounded scores.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam.Model

variable [BasicAPI] {D : DivSys} {F : Fam D} [F.Sound]
variable {d e : D} {X Y : Score F.Generic}

theorem val_paint (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded) :
    (M.paint d X).val = F.bd (⨆ t : ℝ, (twist (t • d) M).val ⊓ F.rep (X.ge t)) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  rw [← Score.ge_eq_top] at ha
  rw [← Score.gt_eq_bot] at hb
  unfold paint
  rw [dite_eq_left]
  · rfl
  refine ⟨(twist (b • d) M).small.mono (iSup_le fun t => ?_),
    (twist (a • d) M).large.mono (le_iSup_of_le a ?_)⟩
  · rcases le_or_gt t b with h|h
    · exact inf_le_of_left_le (twist_mono (smul_le_smul_of_nonneg_right h hd) M)
    rw [bot_unique ((X.ge_le_gt h).trans hb.le), F.basic.rep_bot, inf_bot_eq]
    exact bot_le
  · rw [ha, rep_top, inf_top_eq]

variable {M N : F.Model}

theorem paint_le_iff (hd : 0 ≤ d) (hx : X.Bounded) :
    M.paint d X ≤ N ↔ ∀ t : ℝ, (twist (t • d) M).val ⊓ F.rep (X.ge t) ≤ N.val := by
  rw [le_def,val_paint _ hd hx,bd_le_iff,iSup_le_iff]

theorem inf_rep_le_paint (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded) (t : ℝ) :
    (twist (t • d) M).val ⊓ F.rep (X.ge t) ≤ (M.paint d X).val :=
  (paint_le_iff hd hx).mp le_rfl t

theorem paint_mono (hd : 0 ≤ d) (hx : X.Bounded) (hy : Y.Bounded)
    (h : M ≤ N) (k : X ≤ Y) : M.paint d X ≤ N.paint d Y :=
  (paint_le_iff hd hx).mpr fun t =>
    (inf_le_inf ((le_def ..).mp ((twist _).monotone h)) (F.rep_mono (k t))).trans
      (inf_rep_le_paint N hd hy _)

theorem paint_constant (M : F.Model) (hd : 0 ≤ d) (a) :
    M.paint d (.constant a) = twist (a • d) M := by
  apply le_antisymm
  · refine (paint_le_iff hd (Score.bounded_constant _)).mpr fun t => ?_
    rw [Score.ge_constant]
    split
    next h => exact inf_le_of_left_le (twist_mono (smul_le_smul_of_nonneg_right h hd) M)
    next => rw [F.basic.rep_bot]; exact inf_le_of_right_le bot_le
  · simpa [le_def,Score.ge_constant] using inf_rep_le_paint M hd (Score.bounded_constant a) a

theorem paint_lower (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded)
    {a} (ha : Score.constant a ≤ X) :
    twist (a • d) M ≤ M.paint d X := by
  rw [← paint_constant M hd]
  exact paint_mono hd (Score.bounded_constant _) hx le_rfl ha

theorem paint_upper (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded)
    {b} (hb : X ≤ Score.constant b) :
    M.paint d X ≤ twist (b • d) M := by
  rw [← paint_constant M hd]
  exact paint_mono hd hx (Score.bounded_constant _) le_rfl hb

theorem near_paint (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded) :
    Near d M (M.paint d X) := by
  obtain ⟨a,b,ha,hb⟩ := id hx
  exact ⟨(Near.step hd a M).1.trans (.of_le (paint_lower M hd hx ha)),
    (LeOff.of_le (paint_upper M hd hx hb)).trans (Near.step hd b M).2⟩

private theorem turn_le {u} (h : u ≤ M.val) (d) : F.turn d u ≤ (twist d M).val := by
  rw [← F.basic.turn_model]
  exact F.basic.turn_mono le_rfl (h.trans (F.le_bd _))

private theorem inf_rep_twist {x} (h : M.val ⊓ F.rep x ≤ N.val) (d) :
    (twist d M).val ⊓ F.rep x ≤ (twist d N).val := by
  have h' := turn_le h d
  rwa [F.basic.turn_inf, F.basic.turn_model, F.basic.turn_rep] at h'

theorem paint_twist (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded) (e) :
    (twist e M).paint d X = twist e (M.paint d X) := by
  have h (M : F.Model) (e) : (twist e M).paint d X ≤ twist e (M.paint d X) :=
    (paint_le_iff hd hx).mpr fun t => by
      rw [twist_comm]
      exact inf_rep_twist (inf_rep_le_paint M hd hx t) _
  refine le_antisymm (h M e) (twist_le_iff.mpr ?_)
  simpa using h (twist e M) (-e)

theorem near_paint_of_near (hd : 0 ≤ d) (hx : X.Bounded) (h : Near e M N) :
    Near e (M.paint d X) (N.paint d X) := by
  have g {M N : F.Model} (k : LeOff e M N) : LeOff e (M.paint d X) (N.paint d X) := by
    obtain ⟨a,ha,k⟩ := k
    refine ⟨a,ha,?_⟩
    rw [← paint_twist _ hd hx]
    exact paint_mono hd hx hx k le_rfl
  exact ⟨g h.1, g h.2⟩

theorem paint_glue (M : F.Model) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : X.Bounded) (hy : Y.Bounded) :
    Glue d e (M.paint d X) (M.paint e Y) ((M.paint d X).paint e Y) :=
  ⟨near_paint _ he hy, near_paint_of_near he hy (near_paint M hd hx)⟩

theorem paint_comm (M : F.Model) (hde : d ⊓ e = 0) (hx : X.Bounded) (hy : Y.Bounded) :
    (M.paint d X).paint e Y = (M.paint e Y).paint d X := by
  have hd := hde.symm.trans_le inf_le_left
  have he := hde.symm.trans_le inf_le_right
  exact (paint_glue M hd he hx hy).unique (paint_glue M he hd hy hx).swap hde

theorem paint_twice (M : F.Model) (hd : 0 ≤ d) (he : 0 ≤ e) (hx : X.Bounded) :
    (M.paint d X).paint e X = M.paint (d+e) X := by
  have hde := add_nonneg hd he
  apply le_antisymm _ ((paint_le_iff hde hx).mpr fun t => ?_)
  · refine (paint_le_iff he hx).mpr fun t => ?_
    let x := X.ge t
    let P := M.paint (d+e) X
    let Z := twist (t • (d+e)) M
    have hz : Z.val ⊓ F.rep x ≤ P.val := inf_rep_le_paint M hde hx t
    let N := of (Z.val ⊔ (P.val ⊓ F.rep x))
      (Z.small.sup (P.small.mono inf_le_left)) (Z.large.mono le_sup_left)
    have k : twist (t • e) (M.paint d X) ≤ N := by
      rw [← paint_twist _ hd hx]
      refine (paint_le_iff hd hx).mpr fun s => le_trans ?_ (F.le_bd _)
      rw [← twist_add]
      rcases le_total s t with h|h
      · have v : s • d + t • e ≤ t • (d+e) := by
          rw [smul_add]
          exact add_le_add (smul_le_smul_of_nonneg_right h hd) le_rfl
        exact le_sup_of_le_left (inf_le_of_left_le (twist_mono v M))
      · have v : s • d + t • e ≤ s • (d+e) := by
          rw [smul_add]
          exact add_le_add le_rfl (smul_le_smul_of_nonneg_right h he)
        refine le_sup_of_le_right (le_inf ?_ (inf_le_of_right_le (F.rep_mono (X.ge_antitone h))))
        exact le_trans (inf_le_inf ((le_def ..).mp (twist_mono v M)) le_rfl)
          (inf_rep_le_paint M hde hx s)
    change _ ≤ P.val
    refine le_trans (inf_le_inf ((le_def ..).mp k) (F.le_bd (F.rep x))) ?_
    rw [show N.val = F.bd (Z.val ⊔ (P.val ⊓ F.rep x)) from rfl, ← bd_inf, bd_le_iff,
      sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    exact sup_le inf_le_left hz
  · rw [smul_add, add_comm, twist_add]
    exact (le_inf (inf_rep_twist (inf_rep_le_paint M hd hx t) _) inf_le_right).trans
      (inf_rep_le_paint _ he hx t)

theorem paint_zero_unit (M : F.Model) (hx : X.Bounded) : M.paint 0 X = M :=
  Near.zero.mp (near_paint M le_rfl hx).symm

theorem paint_scale (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded) {s : ℝ} (hs : 0 ≤ s) :
    M.paint d (X.scale s) = M.paint (s • d) X := by
  rcases hs.eq_or_lt with h|h
  · rw [← h,X.scale_neg_or_zero le_rfl,zero_smul,paint_zero_unit _ hx]
    simpa [Score.zero_def] using paint_constant M hd 0
  have hxs : (X.scale s).Bounded := by
    obtain ⟨a,b,ha,hb⟩ := hx
    refine ⟨a*s,b*s,?_,?_⟩
    · rwa [← Score.ge_eq_top, Score.ge_scale _ h, mul_div_cancel_right₀ _ h.ne', Score.ge_eq_top]
    · rwa [← Score.gt_eq_bot, Score.gt_scale _ h, mul_div_cancel_right₀ _ h.ne', Score.gt_eq_bot]
  apply eq_of_forall_ge_iff
  intro N
  rw [paint_le_iff hd hxs, paint_le_iff (smul_nonneg hs hd) hx]
  constructor
  · intro g t
    specialize g (t*s)
    rwa [Score.ge_scale _ h, mul_div_cancel_right₀ _ h.ne', mul_smul] at g
  · intro g t
    rw [Score.ge_scale _ h]
    specialize g (t/s)
    rwa [← mul_smul, div_mul_cancel₀ _ h.ne'] at g

theorem paint_addConst (M : F.Model) (hd : 0 ≤ d) (hx : X.Bounded) (s) :
    M.paint d (X.addConst s) = twist (s • d) (M.paint d X) := by
  have hxs : (X.addConst s).Bounded := by
    obtain ⟨a,b,ha,hb⟩ := hx
    refine ⟨a+s,b+s,?_,?_⟩
    · simpa [← Score.ge_eq_top] using ha
    · simpa [← Score.gt_eq_bot] using hb
  apply eq_of_forall_ge_iff
  intro N
  rw [← paint_twist _ hd hx, paint_le_iff hd hxs, paint_le_iff hd hx]
  constructor
  · intro g t
    specialize g (t+s)
    rwa [Score.ge_addConst, add_sub_cancel_right, add_smul, twist_add] at g
  · intro g t
    rw [Score.ge_addConst]
    specialize g (t-s)
    rwa [← twist_add, ← add_smul, sub_add_cancel] at g

theorem paint_ind (M : F.Model) (hd : 0 ≤ d) (x) :
    M.paint d (.ind x) = M.spec (twist d M) x := by
  have hx := Score.bounded_ind x
  refine le_antisymm ((paint_le_iff hd hx).mpr fun t => ?_) (spec_le_iff.mpr ⟨?_, ?_⟩)
  · rw [Score.ge_ind]
    split
    next ht =>
      have h := twist_mono (smul_le_smul_of_nonneg_right ht hd) M
      rw [zero_smul, twist_zero] at h
      exact inf_le_of_left_le (h.trans (le_spec _ (twist d M) x))
    split
    next ht =>
      have h := twist_mono (smul_le_smul_of_nonneg_right ht hd) M
      rw [one_smul] at h
      exact (inf_le_inf ((le_def ..).mp h) le_rfl).trans inf_rep_le_spec
    next => simp [F.basic.rep_bot]
  · simpa [le_def] using inf_rep_le_paint M hd hx 0
  · simpa [not_le.mpr (zero_lt_one' ℝ)] using inf_rep_le_paint M hd hx 1

end Fam.Model

end OAI.NumberTheory.Langlands.BlochKato.Section
