module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame

/-!
# Support via formulas

Given a sail (resp. family of strict band formulas) in a layout,
each move is over the window support. Thus using a singleton
layout with exactly the desired axes we establish support locally.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory
variable {C : Context}

namespace WX.Pose.Lays

open P2
variable {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
variable {hx : p.Lays X} {hy : q.Lays Y}

lemma frame_over (hx : p.Lays X) (i) :
    ((X i).frame C).Over (C.R.palette.live (W.support i)) :=
  (Ribbon.Valid.frame_over (hx.valid i)).mono
    (C.R.palette.live.mono (W.spread_subset i (hx.axes i)))

lemma Sail.over {r} {m} {d f} (h : hx.Sail hy r m (d:=d) f) (i) :
    (m i).Over (C.R.palette.live (W.support i)) := by
  refine .of_onE (hx.frame_over i) (hy.frame_over i) fun a ha => ?_
  obtain ⟨b,pay⟩ := h.funded (Ctrl.const W.b.u a)
  obtain ⟨c,hc,_⟩ := ((Y i).wide C).exists_high_ge 0
  have z := h.onE (pay.weaken le_rfl (le_sup_left (b:=Ctrl.const W.b.u c)))
  refine ⟨_,hc.mono le_sup_right,z.allows i,?_⟩
  erw [← z.sees i ha (hc.mono le_sup_right)]
  exact Box.SeesG.send_over _ _ _

lemma strict_over (hx : p.Lays X) (hy : q.Lays Y)
    {v : W.Plc} {m : LocalMoves X Y v}
    (h : ∀ k l, ∃ f, hx.ScribeB hy v k l k l m f) (i) :
    (m i).Over (C.R.palette.live (W.support i)) := by
  refine .of_test (.of_tests ((hx.frame_over i).band (v i)).tame
    ((hy.frame_over i).band (v i)).tame ?_)
  intro k l mk ml
  obtain ⟨_,z⟩ := h (Ctrl.const _ (k ())) (Ctrl.const _ (l ()))
  exact ⟨_,_,mk,ml,fun | () => z.start i,fun | () => z.stop i,
    fun | () => z.lifts.hom.over i⟩

end WX.Pose.Lays

namespace Ribbon

open WX

variable {X Y : Ribbon}

lemma Valid.basecamp {P : Prop} (hx : X.Valid C)
    (h : ∀ (W : WX C) [Nonempty W.α] [Subsingleton W.α] (i) {p : W.Pose},
      C.inBlock (X.axes C) = C.R.palette.live (W.support i) →
      W.b.Light → p.Lays (fun _ => X) → P) : P := by
  obtain ⟨W,i,c,e⟩ := hx.block.exists_exact
  have : Nonempty W.α := ⟨i⟩
  have := c.one
  obtain ⟨_,x⟩ := c.lays hx
  exact h W i (e ▸ rfl) (Log.Budget.light_finite _) x

lemma Valid.basecamp₂ {P : Prop} (hx : X.Valid C) (hy : Y.Valid C)
    (h : ∀ (W : WX C) [Nonempty W.α] [Subsingleton W.α] (i) {p q : W.Pose},
      C.inBlock (X.axes C ∪ Y.axes C) = C.R.palette.live (W.support i) →
      W.b.Light → p.Lays (fun _ => X) → q.Lays (fun _ => Y) → P) : P := by
  obtain ⟨W,i,c,e⟩ := (hx.block.union hy.block).exists_exact
  have : Nonempty W.α := ⟨i⟩
  have := c.one
  obtain ⟨_,x⟩ := (c.mono Set.subset_union_left).lays hx
  obtain ⟨_,y⟩ := (c.mono Set.subset_union_right).lays hy
  exact h W i (e ▸ rfl) (Log.Budget.light_finite _) x y

lemma Switch.haven (s : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  hx.basecamp₂ hy fun _ _ _ i _ _ e _ x y => e.symm ▸ (x.sail_go y (fun _ => s)).over i

lemma Reset.haven {v} (s : Reset X Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  hx.basecamp₂ hy fun _ _ _ i _ _ e _ x y =>
    e.symm ▸ (x.sail_reset y (Places.const _ v) (fun _ => s)).over i

lemma unary_paint_haven (hx : X.Valid C) {x y : Wrd Unit} {f} (h : Wrd.Unary x y f) :
    (paint C (X.tag x) (X.tag y) f).Over (C.inBlock (X.axes C)) := by
  apply hx.basecamp
  intro W _ _ i _ e l z
  rw [e]
  exact ((z.tag (.const _ x) (.inl l)).sail_unary (z.tag (.const _ y) (.inl l))
    l (h.ctrl _)).over i

lemma betti_haven (hx : X.Valid C) (A c) :
    (bres C (X.prim A c) (X.betti A.obj)).Over (C.inBlock (X.axes C)) ∧
    (bres C (X.betti A.obj) (X.prim A c)).Over (C.inBlock (X.axes C)) := by
  apply hx.basecamp
  intro W _ _ i p e l z
  rw [e]
  have x : p.Lays (fun _ => X.prim A c) := z.tag (.const ..) (.inl l)
  have y : p.Lays (fun _ => X.betti A.obj) := z.tag (.const ..) (.inl l)
  have short : ∀ t, W.FlashShort (fun _ => c) t := by
    intro t
    exact (fun f => show Bound.Poly W.b.u f from (Bound.Poly.const _ (f i)).congr fun j =>
      congrArg f (Subsingleton.elim _ j)) _
  exact ⟨x.strict_over y (fun k l => ⟨_,x.onB_bettiOut y k l⟩) i,
    y.strict_over x (fun k l => ⟨_,x.onB_bettiIn y k l (short _)⟩) i⟩

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
