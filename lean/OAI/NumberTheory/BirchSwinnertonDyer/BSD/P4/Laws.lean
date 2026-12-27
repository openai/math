module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
# Verifying the wide-system laws

In a window that records (the constant family of) a valid wire,
the inclusion, reading and transition operations have lifts to
the captures. This simple fact implies all the laws, including
existence of splittings; the splittings too are available in lifted
form and therefore on the prescribed support.

Here we formulate the argument for any candidate wide operations
that are so tracked in the window.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace WX
variable {C : Context} {W : WX C}

/-- Equality of section arrows implies pointwise equality
of lifted arrows. -/
lemma Box.CapturesG.Lifts.point
    {g : Glass C.R} {x y : W.Box} {X Y} {cx : x.CapturesG g X} {cy : y.CapturesG g Y}
    {f f' a b}
    (ha : cx.Lifts cy f a) (hb : cx.Lifts cy f' b) (e : f = f') (i) :
    a i = b i := by
  subst e
  exact (ha i).symm.trans (hb i)


/-- Constant pole in a window. -/
abbrev cap0 (W : WX C) (a : Wide.Pole (Place ℚ)) : W.Cap := Ctrl.const _ a
/-- Constant place in a window. -/
abbrev plc0 (W : WX C) (v : Place ℚ) : W.Plc := Places.const _ v
/-- Constant depth in a window. -/
abbrev dp0 (W : WX C) (k : ℝ) : W.Depth := Ctrl.const _ k



namespace WireBox.Valid

variable {x : W.WireBox} (hx : x.Valid) {v : W.Plc} {a b : W.Cap} {k l : W.Depth}

lemma ses_bump' (ha : x.High a) (h : v.Bump a b)
    (hk : k = -v.get b) (hl : l = -v.get a) :
    IsSES (x.refinesE h.le).hom (hx.read v l hk.le) := by
  subst k; subst l
  exact hx.ses_bump ha h

lemma mono_detect' (ha : x.Low a) (h : v.Bump a b)
    (hk : k = -v.get b) (hl : l = -v.get a) :
    Mono (hx.read v l hk.le) := by
  subst k; subst l
  exact hx.mono_detect ha h

end WireBox.Valid

namespace WireBox.Records
variable {x : W.WireBox} {X : TreeWire C} (hx : x.Records (fun _ => X))


include hx

lemma capE {a} (ha : X.High a) :
    (x.boxE (W.cap0 a)).Captures (fun _ => X.dressE a) :=
  hx.capturesE _ (hx.const_high ha)

lemma capB (v k l) :
    (x.boxB (W.plc0 v) (W.dp0 k) (W.dp0 l)).Captures (fun _ => X.dressB v k l) :=
  hx.capturesB ..


/-- Tracking candidate operations in a window. -/
structure Tracks (p : X.shape.Ops) : Prop where
  inc {a b} (ha : X.High a) (ab : a ≤ b) :
    (hx.capE ha).Lifts (hx.capE (ha.trans (Wide.deg_mono ab)))
      (x.refinesE (fun _ => ab)).hom
      (fun _ => p.inc ha ab)
  tr (v) {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (hx.capB v k l).Lifts (hx.capB v k' l')
      (x.refinesB _ (fun _ => hk) (fun _ => hl)).hom
      (fun _ => p.tr v hk hl)
  read (v) {k} (l) {a} (ha : X.High a) (hk : k ≤ -a v) :
    (hx.capE ha).Lifts (hx.capB v k l)
      (hx.valid.read _ _ (fun _ => hk))
      (fun _ => p.read v l ha hk)


lemma tracks_play : hx.Tracks X.playOps where
  inc {_ b} ha ab := hx.lifts_inc_ops (b := W.cap0 b) (hx.const_high ha) (fun _ => ab)
  tr v {k l k' l'} hk hl :=
    hx.lifts_tr_ops (k := W.dp0 k) (l := W.dp0 l) (k' := W.dp0 k') (l' := W.dp0 l')
      (W.plc0 v) (fun _ => hk) (fun _ => hl)
  read v {k} l {_} ha hk :=
    hx.lifts_read_ops (W.plc0 v) (W.dp0 l) (k := W.dp0 k) (hx.const_high ha) (fun _ => hk)


namespace Tracks

variable {hx} {p : X.shape.Ops} (t : hx.Tracks p)
include t

lemma band (v) {k l m} (hk : k ≤ l) (hl : l ≤ m) :
    Wide.Splits (t.tr v hk le_rfl).hom (t.tr v le_rfl hl).hom :=
  Box.CapturesG.Lifts.splits _ _ (hx.valid.ses_band _ (fun _ => hk) (fun _ => hl))

lemma bump {v a b} (ha : X.High a) (h : Wide.Bump v a b) :
    Wide.Splits (t.inc ha h.le).hom
      (t.read v (-a v) (ha.trans (Wide.deg_mono h.le)) le_rfl).hom :=
  Box.CapturesG.Lifts.splits _ _
    (hx.valid.ses_bump' (v := W.plc0 v) (a := W.cap0 a) (b := W.cap0 b)
      (k := W.dp0 (-b v)) (l := W.dp0 (-a v))
      (hx.const_high ha) (Places.Bump.const h _) rfl rfl)

lemma detect {v a b} (ha : X.Low a) (hb : X.High b) (h : Wide.Bump v a b) :
    IsSplitMono (t.read v (-a v) hb le_rfl).hom :=
  (t.read v (-a v) hb le_rfl).mono.mp
    (hx.valid.mono_detect' (v := W.plc0 v) (a := W.cap0 a) (b := W.cap0 b)
      (k := W.dp0 (-b v)) (l := W.dp0 (-a v))
      (hx.const_low ha) (Places.Bump.const h _) rfl rfl)


lemma laws (i : W.α) : Wide.Shape.Laws p where
  inc_refl ha :=
    (t.inc ha le_rfl).point (Box.CapturesG.lifts_id _) (Box.Refines.hom_id _) i
  inc_inc ha ab bc :=
    ((t.inc ha ab).comp (t.inc (ha.trans (Wide.deg_mono ab)) bc)).point
      (t.inc ha (ab.trans bc)) (Box.Refines.hom_comp ..) i
  inc_read ha ab v _ l hk :=
    ((t.inc ha ab).comp (t.read v l (ha.trans (Wide.deg_mono ab)) hk)).point
      (t.read v l ha (hk.trans (neg_le_neg (ab v))))
      (hx.valid.inc_read _ _ (fun _ => ab) _) i
  read_tr v _ l _ l' _ ha hk kk ll :=
    ((t.read v l ha hk).comp (t.tr v kk ll)).point (t.read v l' ha (kk.trans hk))
      (hx.valid.read_tr _ _ (fun _ => kk) (fun _ => ll)) i
  tr_refl v k l :=
    (t.tr v (le_refl k) (le_refl l)).point (Box.CapturesG.lifts_id _)
      (Box.Refines.hom_id _) i
  tr_tr v _ _ _ _ _ _ hk hl hk' hl' :=
    ((t.tr v hk hl).comp (t.tr v hk' hl')).point
      (t.tr v (hk'.trans hk) (hl'.trans hl)) (Box.Refines.hom_comp ..) i
  empty v k l h := (Limits.IsZero.iff_id_eq_zero _).mpr
    ((hx.capB v k l).lifts_id.point (Box.CapturesG.lifts_zero _ _)
      ((hx.valid.empty _ (fun _ => h)).eq_of_src ..) i)
  band v _ _ _ hk hl := by
    obtain ⟨s⟩ := t.band v hk hl
    exact ⟨s.map (VP.eval i)⟩
  bump ha h := by
    obtain ⟨s⟩ := t.bump ha h
    exact ⟨s.map (VP.eval i)⟩
  detect ha hb h := by
    obtain ⟨⟨s⟩⟩ := t.detect ha hb h
    exact ⟨⟨s.map (VP.eval i)⟩⟩

end Tracks
end WireBox.Records
end WX

/-- The operations satisfy all wide-system laws. -/
theorem TreeWire.laws {C : Context} (X : TreeWire C) :
    Wide.Shape.Laws X.playOps := by
  by_cases h : X.Valid
  · obtain ⟨_,i,c⟩ := h.block.exists_cover
    obtain ⟨_,hx⟩ := h.exists_records c
    exact hx.tracks_play.laws i
  exact X.laws_of_not_valid h _


end BSD.P4
end
end

public section
noncomputable section

namespace BSD.P4.TreeWire

-- Keep the actual filling sealed. We need to compute its operations
-- by lemma, but don't want definitional reduction past the seal.
private opaque parcel :
    {f : (C : Context) → (X : TreeWire C) → X.shape.Fill //
      ∀ C X, (f C X).ops = X.playOps} :=
  ⟨fun _ X => ⟨X.playOps,X.laws⟩,fun _ _ => rfl⟩

noncomputable def sealed {C : Context} (X : TreeWire C) : X.shape.Fill :=
  parcel.val C X

lemma sealed_ops {C : Context} (X : TreeWire C) : X.sealed.ops = X.playOps :=
  parcel.property C X

end BSD.P4.TreeWire

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
