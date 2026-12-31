module

public import OAI.Geometry.PlaneColoring.Cover.PostTokenSystem
public import OAI.Geometry.PlaneColoring.Cover.KeptCorners
import OAI.Geometry.PlaneColoring.Cover.Wheel.Pockets
import OAI.Geometry.PlaneColoring.Cover.Pod.DangerBounds
import OAI.Geometry.PlaneColoring.Cover.Token.SynchronizedApproximation
import OAI.Geometry.PlaneColoring.Cover.Exceptional.ClosedDust

/-!
# Lifting the surgery data to post tokens
-/

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}
variable [H.Knots] [H.Shapes]

/-- Preserve each posted token, choosing an arbitrary posted token elsewhere. -/
private def promote (s : H.Token) : {t : H.Token // t.Posted} := by
  classical
  exact if h : s.Posted then ⟨s,h⟩ else
    ⟨Classical.choose exists_posted, Classical.choose_spec exists_posted⟩

private theorem pro_val (hs : s.Posted) : (promote s).val = s := by
  rw [promote, dite_eq_left hs]

private theorem pro_pos (h : s.Pos x) : (promote s).val.Pos x := by rwa [pro_val h.posted]

private theorem pro_special (h : s ≠ t → Special s t) (hne : promote s ≠ promote t) :
    Special (promote s).val (promote t).val := by
  have e := h (fun he => hne (congrArg _ he))
  rwa [pro_val e.posted, pro_val e.symm.posted]

variable [H.Good] [H.HasParity]

private theorem pro_eq {p : H.post.Token} (h : s = p.val) : promote s = p := by
  subst s
  exact Subtype.ext (pro_val p.property)

private def column (H : Cover) [H.Good] [H.HasParity] [H.Knots] [H.Shapes]
    (x : ℂ) (a : Color) : H.post.Token :=
  promote (corner H x a)

private theorem col_val (hg : x ∈ H.ground) (ha : a ∈ H.M x) :
    (column H x a).val = corner H x a := pro_val (corner_pos hg ha).posted

private theorem col_image (hg : x ∈ H.ground) {q} (hl : H.Legal x q) :
    q.image (H.post.color ∘ column H x) = q.image (color ∘ corner H x) :=
  Finset.image_congr fun _ ha => congrArg color (col_val hg (hl.subset ha))

private def restrictApprox {F} {δ : ℝ} (g : Approx H F δ) (d : 0 < δ) :
    H.post.Comparison δ where
  b s t := g.b s.val t.val
  lc := ((g.row d).comp_continuous continuous_subtype_val).comp
    (fun f (t : H.post.Token) => f t.val)
  symm _ _ := g.symm _ _
  diag _ := g.diag _
  color _ _ h := g.color h
  firm _ _ h := g.firm h
  pos_bound s t x y e hx hy := by
    change g.b s.val t.val = true at e
    rcases H.post.occ_or_firm hx with ho|hf
    · rcases H.post.occ_or_firm hy with ho'|hf
      · exact g.near d e (Occ.loc ho) (Occ.loc ho')
      · rw [g.symm,g.firm hf] at e
        rw [dist_comm]
        exact (H.post.reach hf e hy hx).trans (le_add_of_nonneg_right d.le)
    · rw [g.firm hf] at e
      exact (H.post.reach hf e hx hy).trans (le_add_of_nonneg_right d.le)
  occ_bound _ _ _ _ hc e hx hy := g.far d hc e (Occ.loc hx) (Occ.loc hy)

theorem surgery_post (H : Cover) [H.Good] [H.HasParity] [H.ResidualPaletteSeparation] [H.Knots]
    [H.Shapes] [H.Recurrent] : Nonempty (H.Surgery H.post) := ⟨{
  fill S := promote (fill S)
  side k := promote (side k)
  corner := column H
  Special s t := Special s.val t.val
  raw := rfl
  outside := rfl
  exterior _ _ := Occ.ext
  exists_occ _ _ h := by
    have ha := H.at_tok h.mem
    exact ⟨⟨_,(ha.occ h).posted⟩, ha.occ h, ha.col⟩
  ground_occ _ h := by
    obtain ⟨_,ho⟩ := ground_occ h
    exact ⟨⟨_,ho.posted⟩,ho⟩
  center_not_occ _ _ h ho := Occ.not_center ho h
  live_edge _ _ _ h := Step.exterior h.left h.right h.ne h.live
  special_edge _ _ := Special.step
  special_symm _ _ := Special.symm
  edge_split _ _ e := by
    cases e with
    | special h => exact .inl h
    | exterior h h' hn hl => exact .inr ⟨_, h, h', hn, hl⟩

  fill_pos _ hs _ hx := pro_pos (fill_pos hs hx)
  side_color S k hs hk := by
    have ho := occ_side hs hk (k.arc.tip_mem _ false)
    change _ = {S.center, (promote (side k)).val.color}
    rw [pro_val ho.posted]
    exact (side_arc S hk).pair
  side_occ _ k hs hk x hx := by
    have ho := occ_side hs hk hx
    change (promote (side k)).val.Occ x
    rwa [pro_val ho.posted]
  side_special _ _ hs hk := pro_special (side_special hs hk)

  corner_occ _ _ _ h := pro_eq (Occ.corner_color h)
  corner_fill _ _ hg S _ hs := congrArg promote (corner_fill hg S hs)
  corner_pos _ _ hg _ ha := pro_pos (corner_pos hg ha)
  corner_special _ hc hg _ _ hl := pro_special (corner_special hc hg hl)
  corner_aa x hc hg a b c hl hn := by
    have hne : corner H x a ≠ corner H x b := fun e => hn (congrArg promote e)
    let col := fun i => (column H x i).val
    change (col a).color = (col b).color → (col a).color ≠ (col c).color →
      ∃ J, AA (col a) (col b) J ∧ (col c).color ∈ J
    unfold col
    rw [col_val hg (a := a) (hl.subset (by simp)), col_val hg (a := b) (hl.subset (by simp)),
      col_val hg (a := c) (hl.subset (by simp))]
    exact corner_aa hc hg hl hne
  corner_tri x hc hg q hl := by
    rw [col_image hg hl]
    intro he
    obtain ⟨hl',ho⟩ := corner_tri hc hg hl he
    refine ⟨hl',fun ht a ha => ?_⟩
    change (column H x a).val.Occ x
    rw [col_val hg (hl.subset ha)]
    exact ho ht a ha

  boss W := ⟨W.boss, (center_boss W).posted⟩
  jump W i := ⟨W.jump i, (W.jump_special i).symm.posted⟩
  arc W i := ⟨W.arc i, (W.arc_special i).symm.posted⟩
  wheel_fill _ := pro_eq rfl
  boss_color W := W.boss_color
  boss_pos W := boss_pos W
  boss_fill W _ hs e :=
    boss_fill W hs ((pro_val (fill_posted hs)).symm.trans (congrArg Subtype.val e))
  boss_center := center_boss
  center_range h := by
    obtain ⟨W,e⟩ := h
    exact ⟨W,Subtype.ext e⟩
  edge_boss W {t} := by
    change Step W.boss t.val ↔ _
    rw [W.edge_boss]
    refine or_congr (exists_congr fun _ => ?_) (exists_congr fun _ => ?_) <;>
      exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  jump_color W := W.jump_color
  arc_color W := W.arc_color
  jump_eq W := Subtype.val_inj.symm.trans W.jump_eq
  arc_eq W := Subtype.val_inj.symm.trans W.arc_eq
  jump_ne_arc W i j e := W.jump_ne_arc i j (congrArg Subtype.val e)
  opposite W := W.opposite
  arc_side _ _ := pro_eq rfl
  wheel_corner W _ := ⟨pro_eq (W.corner_boss _), pro_eq (W.corner_jump _),
    pro_eq (W.corner_arc .next), pro_eq (W.corner_arc .prev)⟩
  test W i := by
    obtain ⟨x,p,hd,hx,hp,h⟩ := W.sg_test i
    exact ⟨x,p,hd,hx,hp,h.mono fun _ hy t => hy t.val⟩
  shield W i j := W.sg_shield i j

  Exceptional a b := H.Exceptional {a,b}
  dust _ _ := Exceptional.dust H _
  closed _ _ := H.closed_exceptional_ends _
  exceptional_symm := Exceptional.symm
  exceptional_nonCrown := Exceptional.noLeft
  exceptional_hits := Exceptional.hits
  exceptional_tri j := j.triple
  sync F δ d hc h := by
    obtain ⟨g⟩ := exists_approx H F δ d hc h
    refine ⟨restrictApprox g d, ?_, ?_⟩
    · intro s t u v e f clash
      have n : g.b s.val u.val ≠ g.b t.val v.val := clash.conflict
      change Special s.val t.val at e
      rw [g.firm e.firm,g.firm e.symm.firm] at n
      exact (e.share f clash.diff clash.eq_left clash.eq_right n).imp
        (fun p => ⟨p.1,Subtype.ext p.2⟩) (fun p => ⟨p.1,Subtype.ext p.2⟩)
    · intro x y s t u v e f clash m
      have lf := f.live
      rw [← clash.eq_left, ← clash.eq_right] at lf
      obtain ⟨β,b⟩ := g.agree clash.diff e.live lf m
      exact clash.conflict ((b (H.post.color s) (by simp) _ _ (Occ.at_color e.left)
          ⟨Occ.loc f.left,clash.eq_left.symm⟩).trans
        (b (H.post.color t) (by simp) _ _ (Occ.at_color e.right)
          ⟨Occ.loc f.right,clash.eq_right.symm⟩).symm)

  cases_no_five h5 := by
    by_cases hw : Nonempty H.Wheel
    · exact .inr (.inl (hw.some.pocket_case h5))
    have hn := not_nonempty_iff.mp hw
    by_cases hd : ∃ x, H.Double x
    · obtain ⟨_,hd⟩ := hd
      exact .inr (.inr (Pod.pocket_case isEmptyElim hd))
    · exact .inl ⟨isEmptyElim, fun _ hx => hd ⟨_,hx⟩⟩
}⟩

end OAI.Geometry.PlaneColoring.Cover
