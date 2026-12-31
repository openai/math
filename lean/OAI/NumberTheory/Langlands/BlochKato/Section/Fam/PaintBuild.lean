module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.StripTest

/-!
# Solar image of bounded actual levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} {F : Fam D} {d : D} {o : F.Model} {H : F.Model → ℝ}

theorem actual_gt {X : Score F.Generic} (h : ∀ s, F.Actual (X.ge s)) (t) :
    F.Actual (X.gt t) :=
  actual_iSup fun _ => actual_iSup fun _ => h _

variable [F.Sound] [BasicAPI]

namespace Model

variable (o) (hd : 0 ≤ d) {X : Score F.Generic} (hx : X.Bounded)
include hd hx

theorem paint_lo (a b : ℝ) :
    (twist (a • d) o).spec (twist (b • d) o) (X.ge b) ≤ o.paint d X ⊔ twist (a • d) o :=
  spec_le_iff.mpr ⟨le_sup_right,
    (o.inf_rep_le_paint hd hx b).trans ((le_def ..).mp le_sup_left)⟩

theorem paint_hi {a b : ℝ} (h : a ≤ b) :
    (o.paint d X ⊔ twist (a • d) o) ⊓ twist (b • d) o ≤
      (twist (a • d) o).spec (twist (b • d) o) (X.gt a) := by
  have k : o.paint d X ≤ (twist (a • d) o).spec (o.paint d X) (X.gt a) := by
    refine (paint_le_iff hd hx).mpr fun t => ?_
    rcases le_or_gt t a with e|e
    · exact inf_le_of_left_le ((le_def ..).mp
        ((twist_mono (smul_le_smul_of_nonneg_right e hd) o).trans (le_spec ..)))
    exact (le_inf (o.inf_rep_le_paint hd hx t)
      (inf_le_of_right_le (F.rep_mono (X.ge_le_gt e)))).trans inf_rep_le_spec
  refine (inf_le_inf (sup_le k (le_spec ..)) le_rfl).trans ?_
  rw [spec_right (twist_mono (smul_le_smul_of_nonneg_right h hd) o)]
  exact spec_mono le_rfl inf_le_right le_rfl

end Model

namespace PaintBuild

variable [OrdinaryAPI] [Scope.RoomAPI] {X : Score2 F.Generic}

omit [F.Sound] [BasicAPI] [OrdinaryAPI] in
private theorem slide {S : F.Model → Prop}
    (h : ({ F.ordinary d o H with Sees := S }).Valid)
    {M} (hm : S M) (t : ℝ) (hn : S (twist (t • d) M)) :
    ({ F.ordinary d o H with Sees := S }).pt (twist (t • d) M) =
      shift (({ F.ordinary d o H with Sees := S }).pt M) t := by
  rcases le_total 0 t with e|e
  · exact h.fm.pt_slide hm e
  · have k := h.fm.pt_slide hn (neg_nonneg.mpr e)
    simp only [slide_ordinary, neg_smul, twist_neg] at k
    rw [k, shift_shift, neg_add_cancel, shift_zero]

omit [BasicAPI] in
theorem pt_twist (h : F.IsHeight d o H) {M} (hm : Near d o M) (t : ℝ) :
    (F.ordinary d o H).pt (twist (t • d) M) = shift ((F.ordinary d o H).pt M) t :=
  slide h.valid hm t (hm.trans (.step h.nonneg t M))

theorem pt_paint (h : F.IsHeight d o H) (hx : X.Bounded)
    (ha : ∀ t, F.Actual (X.ge t)) :
    (F.ordinary d o H).pt (o.paint d X) = (F.ordinary d o H).sun X :=
  h.valid.pt_eq_sun (o.near_paint h.nonneg hx) ha (actual_gt ha)
    (fun _ => o.paint_lo h.nonneg hx ..) (fun e => o.paint_hi h.nonneg hx e.le)

theorem charges [AxisAPI] [Scope.SunAPI] (hd : 0 ≤ d) (M : F.Model)
    {X : Score F.Generic} (hx : X.Bounded) (ha : ∀ t, F.Actual (X.ge t)) (i) :
    (M.paint d X).charges i = M.charges i + D.deg d i * X.mean := by
  rcases (show 0 ≤ D.deg d i from D.deg_nonneg hd i).eq_or_lt with e|e
  · obtain ⟨a,b,l,u⟩ := id hx
    have l := F.ax.charges_mono (M.paint_lower hd hx l) i
    have u := F.ax.charges_mono (M.paint_upper hd hx u) i
    simp [F.ax.charges_twist, ← e] at l u ⊢
    exact le_antisymm u l
  have h := F.ord.isHeight hd M e
  let x : Score2 F.Generic := ⟨X,hx.l2⟩
  have k := h.valid.sf.sun_rk x
  rw [← pt_paint h hx ha, h.valid.fm.rk_pt (M.near_paint hd hx),
    height_ordinary, axisHeight, div_eq_iff e.ne'] at k
  rw [← sub_eq_iff_eq_add', mul_comm]
  exact k

theorem total_paint (h : F.IsGlobalHeight d o H) (hx : X.Bounded)
    (ha : ∀ t, F.Actual (X.ge t)) :
    (F.totalScope d o H).pt (o.paint d X) = (F.totalScope d o H).sun X :=
  h.valid.pt_eq_sun trivial ha (actual_gt ha)
    (fun _ => o.paint_lo h.nonneg hx ..) (fun e => o.paint_hi h.nonneg hx e.le)

variable {r : D → ℝ} (h : F.ReadsGlobal d o H r) {e f : D}
include h

section
omit [BasicAPI]

theorem global_twist (M : F.Model) (e) :
    (F.totalScope d o H).pt (twist e M) = shift ((F.totalScope d o H).pt M) (r e) := by
  have k := h.toIsGlobalHeight.valid
  refine Eq.trans (b := (F.totalScope d o H).pt (twist (r e • d) M)) ?_ (slide k trivial _ trivial)
  rw [k.pt_eq_iff trivial trivial]
  simp [Scope.Same, Scope.gapAt, totalScope, ← twist_inf, h.twist, h.inf, h.smul, h.unit]

theorem global_null (he : r e = 0) {M N} (hn : Near e M N) :
    (F.totalScope d o H).pt M = (F.totalScope d o H).pt N := by
  have one {M N} (k : LeOff e M N) : (F.totalScope d o H).pt M ≤ (F.totalScope d o H).pt N := by
    obtain ⟨a,-,k⟩ := k
    simpa [global_twist h, h.smul, he] using h.toIsGlobalHeight.valid.pt_mono trivial trivial k
  exact le_antisymm (one hn.1) (one hn.2)

end

theorem global_paint_le (he : 0 ≤ e) (hef : e ≤ f) (k : r e = r f) (hx : X.Bounded) :
    (F.totalScope d o H).pt (o.paint e X) = (F.totalScope d o H).pt (o.paint f X) := by
  have c := sub_nonneg.mpr hef
  have p := h.add e (f-e)
  rw [add_sub_cancel, k] at p
  simpa only [Model.paint_twice _ he c hx, add_sub_cancel] using
    global_null h (show r (f-e) = 0 by linarith) ((o.paint e X).near_paint c hx)

theorem global_paint (he : 0 ≤ e) (hx : X.Bounded)
    (ha : ∀ t, F.Actual (X.ge t)) :
    (F.totalScope d o H).pt (o.paint e X) = (F.totalScope d o H).sun (X.scale (r e)) := by
  have zero : r 0 = 0 := by simpa using h.smul 0 0
  have re : 0 ≤ r e := inf_eq_left.mp (by rw [← zero, ← h.inf, inf_eq_left.mpr he])
  have rd := smul_nonneg re h.nonneg
  have g (t) : F.Actual ((X.scale (r e)).ge t) := by
    change F.Actual ((X.toScore.scale (r e)).ge t)
    rcases re.eq_or_lt with c|c
    · rw [← c, Score.scale_neg_or_zero _ le_rfl, Score.zero_def, Score.ge_constant]
      split
      · exact F.actual_top
      · exact F.actual_bot
    rw [Score.ge_scale _ c]; exact ha _
  have b : (X.scale (r e)).Bounded := hx.scale _
  rw [← total_paint h.toIsGlobalHeight b g, Score2.toScore_scale,
    Model.paint_scale o h.nonneg hx re]
  exact (global_paint_le h (le_inf he rd) inf_le_left
    (by simp [h.inf, h.smul, h.unit]) hx).symm.trans
      (global_paint_le h (le_inf he rd) inf_le_right (by simp [h.inf, h.smul, h.unit]) hx)

end PaintBuild

open PaintBuild

theorem paintAPI [AxisAPI] [Scope.SunAPI] [OrdinaryAPI] [Scope.RoomAPI] : PaintAPI where
  pf _ := {
    pt_twist := pt_twist
    pt_paint := fun {_ _ _} h {_} => pt_paint h
    charges := charges
    global_twist := global_twist
    global_null := fun {_ _ _ _} h {_ _ _} he hn => global_null h he hn
    global_paint := fun {_ _ _ _} h {_} he {_} hx ha => global_paint h he hx ha
  }

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
