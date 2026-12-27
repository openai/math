module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula

/-!
# Exteriority for the generators

Run local formulas in a deck (paired scene). For switch and
unary paint use the nominal criterion on high sections. For Betti
comparison use the direct marked formula.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory WX Limb

variable {C : Context} {X Y X' Y' : Ribbon} {D D' : C.R.Rect}

public theorem Switch.moves_impl (s : Switch X X') (h : More C X D Y) (h' : More C X' D' Y')
    (le : D ≤ D') (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live)) :
    h.Moves h' (Box.inc C.specs le) (res C X X') (res C Y Y') := by
  have s' : Switch Y Y' :=
    ⟨by rw [h.star,h'.star]; exact s.star, h.base_le h' s.base le,
      by rw [h.star,h'.star,h.coeff,h'.coeff]; exact s.coeff⟩
  apply h.decks h' d
  intro W i L M p p' q q' hx hy hx' hy' t t'
  have : Nonempty W.α := ⟨i⟩
  exact t.sail t' le (h.canMove_inc h' le (d.mono Set.subset_union_left Set.subset_union_right))
    (hx.sail_go hx' (fun _ => s))
    (hy.sail_go hy' (fun _ => s'))
    (t.peel.rel_go t'.peel (t.goMatch t' s.star) t.solid (fun _ => s) (fun _ => s'))

namespace More.Deck

variable {h : More C X D Y} {W : WX C} {i : W.α} {L M : W.Limb}
variable {p : L.wx.Pose} {q : W.Pose}
variable {hx : p.Lays (fun _ => X)} {hy : q.Lays (fun _ => Y)}
variable (t : h.Deck i L M hx hy)

abbrev tagLeft (x) : p.Lays (fun _ => X.tag x) :=
  hx.tag (.const ..) (.inl t.light)

abbrev tagRight (x) : q.Lays (fun _ => Y.tag x) :=
  hy.tag (.const ..) (.inl t.light)

include t

lemma unary {x y : Wrd Unit} {f} (w : Wrd.Unary x y f) :
    (h.tag x).Moves (h.tag y) (𝟙 _)
      (paint C (X.tag x) (X.tag y) f)
      (paint C (Y.tag x) (Y.tag y) f) := by
  have : Nonempty W.α := ⟨i⟩
  have a := t.tag x
  have b := t.tag y
  have f := w.ctrl W.b.u
  rw [← Box.inc_id C.specs D]
  refine a.sail b le_rfl (by rw [Box.inc_id]; exact (h.tag x).canMove_id)
    ((t.tagLeft x).sail_unary (t.tagLeft y) t.light f)
    ((t.tagRight x).sail_unary (t.tagRight y) t.light f) ?_
  exact QWeft.rel _ _
    (a.peel.of_step_matches b.peel.toTwo
      ((Step.Matches.of_works (f.works (W := L.wx) t.light p.root) (f.works t.light q.root)
        (fun _ => rfl) (fun _ _ _ _ => .refl _)).restrict
        (L.wx.station.restr (List.nil_subset _)) (W.station.restr (List.nil_subset _))))
    ((t.tagLeft x).unary_has t.light f)
    ((t.tagRight x).unary_has t.light f) t.solid (map_zero _).ge

attribute [local irreducible] Γ Γmap

lemma square_frost {x y : Wrd Unit}
    {f : p.FaceOp (fun _ => x) (fun _ => y)} {g : q.FaceOp (fun _ => x) (fun _ => y)}
    (v : W.Plc) (k l : W.Depth)
    (hf : L.wx.station.Has (hx.frost v (l-k)) 0 f)
    (hg : W.station.Has (hy.frost v (l-k)) 0 g)
    (m : L.step.Matches (hx.frost v (l-k)) (hy.frost v (l-k)) f g) :
    (t.tag x).SquareB (t.tag y) v k l
      ((t.tagLeft x).frostB (t.tagLeft y) v k l f)
      ((t.tagRight x).frostB (t.tagRight y) v k l g) := by
  have a := (t.tag x).peelB v k l
  have b := (t.tag y).peelB v k l
  let u := a.qWeft hf.src.wxBlank t.solid.blank hg.src.wxBlank
  let u' := b.qWeft hf.tgt.wxBlank t.solid.blank hg.tgt.wxBlank
  have r := QWeft.rel u u' (a.of_step_matches b.toTwo m) hf hg t.solid (map_zero _).ge
  have e := a.square_of_sat b
    hf.src.wxBlank t.solid.blank hg.src.wxBlank
    hf.tgt.wxBlank t.solid.blank hg.tgt.wxBlank
    r (add_zero _).le (add_zero _).le
  simpa using! e

lemma matches_bettiOut (A : Primary) (c : ℝ) (d : W.Depth) :
    L.step.Matches (hx.frost W.north d) (hy.frost W.north d)
      (p.flashOut A (fun _ => c) (W.span d)) (q.flashOut A (fun _ => c) (W.span d)) := by
  have hc : Bound.Lin W.b.u (fun _ => c) := .const ..
  refine (Step.Matches.of_works
    (L.wx.works_prismOut t.light A p.root hc (L.wx.span d))
    (W.works_prismOut t.light A q.root hc (W.span d)) ?_ ?_).restrict
      (L.wx.station.restr (by rw [L.wx.span_cuts]; exact hx.pin_sub_frost _ _))
      (W.station.restr (by rw [W.span_cuts]; exact hy.pin_sub_frost _ _))
  · intro
    simp only [Gate.key_arch]
    rw [← t.root]
    rfl
  · intro j a g _
    rw [WOp.mat_prismOut,WOp.mat_prismOut,Function.comp_apply,t.root]

lemma bettiOut (A : Primary) (c : ℝ) :
    (h.tag _).BMoves (h.tag _) (𝟙 _)
      (bres C (X.prim A c) (X.betti A.obj))
      (bres C (Y.prim A c) (Y.betti A.obj)) := by
  have : Nonempty W.α := ⟨i⟩
  have lx : p.Lays (fun _ => X.prim A c) := t.tagLeft _
  have ly : p.Lays (fun _ => X.betti A.obj) := t.tagLeft _
  have rx : q.Lays (fun _ => Y.prim A c) := t.tagRight _
  have ry : q.Lays (fun _ => Y.betti A.obj) := t.tagRight _
  refine (t.tag _).bMoves (t.tag _) _ _ fun k l => ⟨_,_,
    lx.onB_bettiOut ly k l, rx.onB_bettiOut ry k l, ?_⟩
  exact t.square_frost W.north k l
    (hx.frost_has (lx.flashOut_pin (W := L.wx) (l-k)))
    (hy.frost_has (rx.flashOut_pin (l-k)))
    (t.matches_bettiOut A c (l-k))

end More.Deck

public theorem More.unary_paint_impl (h : More C X D Y) {x y : Wrd Unit} {f} (w : Wrd.Unary x y f) :
    (h.tag x).Moves (h.tag y) (𝟙 _)
      (paint C (X.tag x) (X.tag y) f)
      (paint C (Y.tag x) (Y.tag y) f) :=
  h.with_deck fun _ _ _ _ _ _ _ _ t => t.unary w

public theorem More.bettiOut_impl (h : More C X D Y) (A c) :
    (h.tag _).BMoves (h.tag _) (𝟙 _)
      (bres C (X.prim A c) (X.betti A.obj))
      (bres C (Y.prim A c) (Y.betti A.obj)) :=
  h.with_deck fun _ _ _ _ _ _ _ _ t => t.bettiOut A c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
