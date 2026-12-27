module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Kron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Points

/-!
# Ink and paint on rails

Realization of the integral model slot at exact Arch and at soft moment precision.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

variable {C : Context}

namespace P4.WX

open Paint

abbrev ink (W : WX C) : W.Paint W.arch.Cat :=
  (gloss (.rat _) W).extend W.toArch

lemma ink_via (W : WX C) : W.ink.Via (.rat _) W.toArch := ⟨rfl⟩

/-- Step in Arch. -/
def Step.inkAlong {W V : WX C} (s : W.Step V) :
    W.ink.Along V.ink s s.archPass.p :=
  (glossAlong (.rat _) s).extend s.toArchIso

lemma Step.inkAlong_pointed {W V : WX C} (s : W.Step V) :
    s.inkAlong.Pointed :=
  (glossAlong _ s).pointed_extend (glossAlong_pointed ..) (s.toArchIso_vec _)

variable {W : WX C} {L M : W.Limb}

def Limb.Apart.inkPair (h : L.Apart M) :
    Paint.Pair L M L.wx.ink M.wx.ink W.ink h.tensorArch :=
  (glossPair (.rat _) h).extend h.toArchCompare

lemma Limb.Apart.inkPair_pointed (h : L.Apart M) : h.inkPair.Pointed :=
  (glossPair _ h).pointed_extend (glossPair_pointed ..) (h.toArchCompare_vec ..)

end P4.WX


variable {s t z : Finset ℝ} {u : I → ℝ} {v : J → ℝ} {r : J → I}

namespace P4.Context.Zone
open P6

def ink (hs : C.Zone s) (u : I → ℝ) :
    (hs.wx u).Paint (C.exactCat s u) :=
  (hs.wx u).ink

variable (hs : C.Zone s)


instance : Vec.Push (A := no_index ((hs.wx u).vp)) (B := no_index (C.exactCat s u))
    (WX.Paint.f (P := no_index (C.exactCat s u)) (hs.ink u)) :=
  inferInstanceAs (Vec.Push (hs.wx u).ink.f)

instance : Vec.SpanPush (A := no_index ((hs.wx u).vp)) (B := no_index (C.exactCat s u))
    (WX.Paint.f (P := no_index (C.exactCat s u)) (hs.ink u)) :=
  inferInstanceAs (Vec.SpanPush (hs.wx u).ink.f)


abbrev inkAlong (hs : C.Zone s) (hr : Lin v (u ∘ r)) :
    (hs.ink u).Along (hs.ink v) (hs.step r hr) (C.exactPull s hr) :=
  (hs.step r hr).inkAlong

lemma inkAlong_pointed (hr : Lin v (u ∘ r)) : (hs.inkAlong hr).Pointed :=
  (hs.step r hr).inkAlong_pointed

abbrev inkPair (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    WX.Paint.Pair (d.limbL hz u) (d.limbR hz u) ((hz.mono d.sub_left).ink u)
      ((hz.mono d.sub_right).ink u) (hz.ink u) (hz.exactTensor d u) :=
  (d.apart hz u).inkPair

lemma inkPair_pointed (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    (hz.inkPair d u).Pointed :=
  (d.apart hz u).inkPair_pointed

end P4.Context.Zone


namespace P6.Rail
variable {P : Rail u} {Q : Rail v}

abbrev paint (P : Rail u) (hs : C.Zone s) : (hs.wx u).Paint (P.Cat C s) :=
  (hs.ink u).extend (P.soft C s)

abbrev softTxn (P : Rail u) (hs : C.Zone s) :=
  (hs.ink u).nextTxn (P.soft C s)

abbrev Pass.along (h : P.Pass Q r) (hs : C.Zone s) :
    (P.paint hs).Along (Q.paint hs) (hs.step r h.param) (h.pull C s) :=
  (hs.inkAlong h.param).extend (h.softIso C s)

lemma Pass.softIso_pointed (h : P.Pass Q r) (C : Context) (s) :
    Vec.PointedSq (h.softIso C s) :=
  Vec.ap_id _

lemma Pass.along_pointed (h : P.Pass Q r) (hs : C.Zone s) : (h.along hs).Pointed :=
  WX.Paint.Along.pointed_extend _ (hs.inkAlong_pointed h.param) (h.softIso_pointed C s)

abbrev pair (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z) :
    WX.Paint.Pair (d.limbL hz u) (d.limbR hz u) (P.paint (hz.mono d.sub_left))
      (P.paint (hz.mono d.sub_right)) (P.paint hz) (P.tensor hz d) :=
  (hz.inkPair d u).extend (P.softCmp hz d)

lemma softCmp_pointed (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z) :
    (P.softCmp hz d).Pointed :=
  P.softCmp_vec ..

lemma pair_pointed (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z) :
    (P.pair hz d).Pointed :=
  WX.Paint.Pair.pointed_extend _ (hz.inkPair_pointed d u) (P.softCmp_pointed hz d)


lemma Pass.softSquare (h : P.Pass Q r) (hs : C.Zone s)
    {x : (hs.wx u).Tray} {y : (hs.wx v).Tray} (hx : x.Blank) (hy : y.Blank)
    (e : (hs.step r h.param).MatchTray x y) :
    ((hs.inkAlong h.param).txn hx hy e).Square ((h.along hs).txn hx hy e)
      (P.softTxn hs x.w x.ps) (Q.softTxn hs y.w y.ps)
      (Obj.changeSq (h.softIso C s)) :=
  (hs.inkAlong h.param).square_extend (h.softIso C s) hx hy e

/-- Instance aliases to accommodate discrimin-tree reduction at composite limbs. -/
instance (priority := low) instFinLimb {W : WX C} (L : W.Limb) : Fintype L.wx.I := L.wx.fin

instance (priority := low) instOrdLimb {W : WX C} (L : W.Limb) : LinearOrder L.wx.I := L.wx.ord

lemma pair_softSquare (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z)
    {x : ((hz.mono d.sub_left).wx u).Tray}
    {y : ((hz.mono d.sub_right).wx u).Tray}
    {w : (hz.wx u).Tray}
    (e : WX.Limb.QWeft (d.limbL hz u) (d.limbR hz u) (.clear _) x y w) :
    ((hz.inkPair d u).stack e).Square ((P.pair hz d).stack e)
      (P.softTxn (hz.mono d.sub_left) x.w x.ps) (P.softTxn (hz.mono d.sub_right) y.w y.ps)
      (P.softTxn hz w.w w.ps) (P.softCmp hz d).day :=
  (hz.inkPair d u).square_extend (P.softCmp hz d) e

end P6.Rail

namespace Log.Reindex
variable {R : I → Type*} [∀ i, Ring (R i)] {g : K → J}

attribute [local instance] Vec.pushId Vec.pushComp

lemma samePush_id (A : Control R) : Vec.SamePush (id A).functor (𝟭 _) :=
  .of_unit functor_id (heq_of_eq (Vec.ext (id_map _)))

lemma samePush_trans {A : Control R} {B : Control (fun j => R (r j))}
    {D : Control (fun k => R (r (g k)))}
    (h : Reindex A r B) (k : Reindex B g D) :
    Vec.SamePush (h.trans k).functor (h.functor ⋙ k.functor) :=
  .of_unit (functor_comp h k).symm (heq_of_eq (Vec.ext (map_map h k _).symm))

end Log.Reindex

namespace P4.WX.Step
variable {W V U : WX C}

lemma inkAlong_same_refl {x : W.Tray} (hx : x.Blank) :
    ((refl W).inkAlong.txn hx hx (.refl x)).Same (Txn.id _) := by
  refine (refl W).inkAlong.same_refl ?_ (refl W).inkAlong_pointed hx
  exact Reindex.samePush_id _

lemma inkAlong_same_trans (s : W.Step V) (t : V.Step U)
    {x : W.Tray} {y : V.Tray} {z : U.Tray}
    (hx : x.Blank) (hy : y.Blank) (hz : z.Blank)
    (hs : s.MatchTray x y) (ht : t.MatchTray y z) :
    ((s.trans t).inkAlong.txn hx hz (hs.trans ht)).Same
      ((s.inkAlong.txn hx hy hs).trans (t.inkAlong.txn hy hz ht)) := by
  refine s.inkAlong.same_trans t.inkAlong (s.trans t).inkAlong ?_
    s.inkAlong_pointed t.inkAlong_pointed (s.trans t).inkAlong_pointed
    hx hy hz hs ht
  exact s.archPass.reindex.samePush_trans t.archPass.reindex

end P4.WX.Step


variable {w : K → ℝ} {l : K → J}

namespace P4.Context.Zone

lemma inkAlong_same_id (hs : C.Zone s) {x : (hs.wx u).Tray} (hx : x.Blank) :
    ((hs.inkAlong (r := id) (Lin.refl u)).txn hx hx (.refl x)).Same (Txn.id _) :=
  WX.Step.inkAlong_same_refl hx

lemma inkAlong_same_trans (hs : C.Zone s) (h : Lin v (u ∘ r)) (k : Lin w (v ∘ l))
    {x : (hs.wx u).Tray} {y : (hs.wx v).Tray} {z : (hs.wx w).Tray}
    (hx : x.Blank) (hy : y.Blank) (hz : z.Blank)
    (a : (hs.step r h).MatchTray x y) (b : (hs.step l k).MatchTray y z) :
    ((hs.inkAlong (r := r ∘ l) (k.trans (h.comp l))).txn hx hz (a.trans b)).Same
      (((hs.inkAlong h).txn hx hy a).trans ((hs.inkAlong k).txn hy hz b)) :=
  WX.Step.inkAlong_same_trans (hs.step r h) (hs.step l k) hx hy hz a b

end P4.Context.Zone


namespace P6.Rail

lemma along_same_id (P : Rail u) (hs : C.Zone s)
    {x : (hs.wx u).Tray} (hx : x.Blank) :
    ((P.pass_id.along hs).txn hx hx (.refl x)).Same (Txn.id _) := by
  refine (P.pass_id.along hs).same_refl ?_ (P.pass_id.along_pointed hs) hx
  exact Reindex.samePush_id _

lemma Pass.along_same_trans {P : Rail u} {Q : Rail v} {R : Rail w}
    (h : P.Pass Q r) (k : Q.Pass R l) (hs : C.Zone s)
    {x : (hs.wx u).Tray} {y : (hs.wx v).Tray} {z : (hs.wx w).Tray}
    (hx : x.Blank) (hy : y.Blank) (hz : z.Blank)
    (a : (hs.step r h.param).MatchTray x y) (b : (hs.step l k.param).MatchTray y z) :
    (((h.trans k).along hs).txn hx hz (a.trans b)).Same
      (((h.along hs).txn hx hy a).trans ((k.along hs).txn hy hz b)) := by
  refine (h.along hs).same_trans (k.along hs) ((h.trans k).along hs) ?_
    (h.along_pointed hs) (k.along_pointed hs) ((h.trans k).along_pointed hs)
    hx hy hz a b
  exact (h.re C s).samePush_trans (k.re C s)

end P6.Rail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
