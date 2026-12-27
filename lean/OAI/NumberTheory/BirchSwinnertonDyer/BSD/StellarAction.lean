module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Motion

/-!
# Arithmetic action at gates

Criterion for a ready motion presented at physical caps.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}

namespace Roster
variable {X Y Z : e.Roster hs b k}
variable {d t d' t' d'' t'' : Rise b.u}
variable {z z' : (hs.wx b.u).T}
variable {p : Spend b}

abbrev Actions (X Y : e.Roster hs b k) :=
  ∀ i, (X.band i).wide e.toContext ⟶ (Y.band i).wide e.toContext

@[instance_reducible]
def Actions.nominal (f : X.Actions Y) (i) :
    (X.spool i).wide ⟶ (Y.spool i).wide :=
  (f i).rescale (X.dil i) (Y.dil i)

structure Gesture (X Y : e.Roster hs b k) where
  run : X.Actions Y
  lag : ℝ
  ready : e.signal.ReadyMap (e.base s b) lag run.nominal

namespace Gesture
variable (G : X.Gesture Y)

def map : X.y ⟶ Y.y := X.ready.mapY Y.ready G.ready

lemma static : G.map.Static := rfl

def Low (d d' : Rise b.u) : Prop :=
  ∀ i, (G.run.nominal i).Allows (e.station.low (d i)) (e.station.low (d' i))

lemma respects (hd : X.head ≤ d) (hd' : Y.head ≤ d') (h : G.Low d d') :
    G.map.floor.Respects d.level d' :=
  X.ready.mapY_respects Y.ready G.ready hd hd' h

lemma stable (hd : X.head ≤ d) (hd' : Y.head ≤ d') (h : G.Low d d')
    (ok : (p.atZone e s).Ok G.map) :
    (p.atZone e s).Stable d d' G.map := by
  refine Precision.stable_of_respects ok ?_
  rw [show G.map.mat = G.map.floor.const from rfl]

  intro i r c a b
  rw [PMatrix.const_apply, G.respects hd hd' h i r c a b, map_zero]


variable {m m' : Finset Bool}

abbrev sections (X : e.Roster hs b k) (d t : Rise b.u) (m : Finset Bool) :=
  (Γ X.slot).obj (X.hat d t m)

abbrev Plays (d t : Rise b.u) (m) (d' t' : Rise b.u) (m')
    (f : sections X d t m ⟶ sections Y d' t' m') :=
  X.lay.records.OnE Y.lay.records (X.cap d t m) (Y.cap d' t' m') G.run f

variable {G} {f : sections X d t m ⟶ sections Y d' t' m'}

lemma Plays.pay (h : G.Plays d t m d' t' m' f) (i) :
    (G.run.nominal i).Allows (e.square d t m i) (e.square d' t' m' i) :=
  (Wide.Hom.rescale_allows ..).mpr (h.allows i)

lemma Plays.low {f} (h : G.Plays d t ∅ d' t' ∅ f) : G.Low d d' :=
  h.pay


variable (g : X.Gate d t) (g' : Y.Gate d' t')

lemma Plays.lift (h : G.Plays d t m d' t' m' f) (hm : m.Nonempty) (hm' : m'.Nonempty) :
    (X.capture g hm).Lifts (Y.capture g' hm') f (fun i =>
      (G.run.nominal i).onE ((g.pole hm).high i) ((g'.pole hm').high i) (h.pay i)) :=
  fun i => (h.lifts (X.high g hm) (Y.high g' hm') i).trans
    (Wide.Hom.rescale_onE _ _ _ _ _ (h.pay i)).symm

lemma Plays.pin {f} (h : G.Plays d t Finset.univ d' t' Finset.univ f)
    (l : G.Low d d') :
    X.pin g ≫ G.map.cut d d' = X.ready.onE Y.ready.toGood G.ready.toGoodMap
      g.top g'.top h.pay ≫ Y.pin g' :=
  X.ready.pin_cut Y.ready G.ready g g' l h.pay


variable (G)

/-- If this motion is presented here by an integral satellite.
Section criterion with caps in the physical world. -/
structure Acts (d t : Rise b.u) (m) (d' t' : Rise b.u) (m')
    (f : Sat X.slot Y.slot z) : Prop where
  paid : X.hat d t m + z ≤ Y.hat d' t' m'
  play : G.Plays d t m d' t' m' (f.Γ.app _ _ paid)

variable {G}

namespace Acts
variable {u : Sat X.slot Y.slot z}

lemma badge (h : G.Acts d t m d' t' m' u) (hm : m.Nonempty) (hm' : m'.Nonempty) :
    (X.badge g hm).send (Y.badge g' hm') (((hs.ink b.u).push u).Γ.app _ _ h.paid) =
      X.ready.onE Y.ready.toGood G.ready.toGoodMap (g.pole hm) (g'.pole hm') h.play.pay :=
  X.badge_onE Y g g' hm hm' u h.paid G.ready.toGoodMap h.play.pay (h.play.lift g g' hm hm')

lemma spell (h : G.Acts d t Finset.univ d' t' Finset.univ u) (l : G.Low d d') :
    InkSpell g g' ((hs.ink b.u).push u) (G.map.cut d d') :=
  ⟨h.paid, by rw [h.badge]; exact h.play.pin g g' l⟩

lemma stencil (h : G.Acts d t Finset.univ d' t' Finset.univ u) (l : G.Low d d')
    (ok : (p.atZone e s).Ok G.map) :
    Stencil p g g' ((p.rail.paint hs).push u) G.map := by
  refine ⟨G.stable g.deep g'.deep l ok, ?_⟩
  rw [Precision.cut_static _ _ G.static]
  exact (h.spell g g' l).soft p

end Acts

end Gesture
end Roster
end P6.Epoch


namespace P4.WX
variable {C : Context} {W : WX C} {x y : W.Box} {X Y : W.vp}

/-- Ink compatibility, variant not requiring a satellite
(e.g. zigzags). -/
lemma color_compat (r : RepAt x.slot x.d X) (t : RepAt y.slot y.d Y)
    (h : X.IsConcrete) (k : Y.IsConcrete)
    {f : x.sec ⟶ y.sec} {g}
    (sq : W.ink.obs.map f ≫ ((W.ink.txn y.w y.ps).app y.d).hom =
      ((W.ink.txn x.w x.ps).app x.d).hom ≫ g) :
    (color (x := x) r h).send (color (x := y) t k) g =
      imageMap h k (r.send t f) := by
  unfold color
  rw [← cancel_epi (imageIso h).hom, RepBy.send_post_sq]
  exact (congrArg (· ≫ (imageIso k).hom)
    (Txn.viaTxn_send _ _ _ _ sq)).trans (imageMap_square h k _)

lemma Box.CapturesG.badge_compat
    {D E : W.α → Dress C} (h : x.Captures D) (k : y.Captures E)
    (p : h.Strict) (q : k.Strict)
    {f : x.sec ⟶ y.sec} {g}
    (sq : W.ink.obs.map f ≫ ((W.ink.txn y.w y.ps).app y.d).hom =
      ((W.ink.txn x.w x.ps).app x.d).hom ≫ g)
    {a : ∀ i, (D i).raw ⟶ (E i).raw} (e : h.Lifts k f a) (i) :
    (Proj.eval W.arch.ctrl i).map ((h.badge p).send (k.badge q) g) =
      (Glass.real _).push.map (a i) := by
  rw [badge, badge]
  erw [color_compat _ _ _ _ sq, imageMap_eval, e.eq]
end P4.WX


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y Z : e.Roster hs b k}
variable {d t d' t' d'' t'' : Rise b.u}
variable {z z' : (hs.wx b.u).T}

abbrev inks (X : e.Roster hs b k) := (hs.ink b.u).txn X.w X.ps

lemma Gesture.Plays.badge_compat {G : X.Gesture Y} (g : X.Gate d t) (g' : Y.Gate d' t')
    {m m' : Finset Bool} {f} (h : G.Plays d t m d' t' m' f) (hm : m.Nonempty) (hm' : m'.Nonempty)
    {a} (sq : (hs.ink b.u).obs.map f ≫ (Y.inks.app (Y.hat d' t' m')).hom =
      (X.inks.app (X.hat d t m)).hom ≫ a) :
    (X.badge g hm).send (Y.badge g' hm') a =
      X.ready.onE Y.ready.toGood G.ready.toGoodMap (g.pole hm) (g'.pole hm') h.pay :=
  Cable.finite_ext (b := e.base s b) (fun i =>
    ((X.capture g hm).badge_compat (Y.capture g' hm')
      (X.strict.strictE _ (X.high g hm)) (Y.strict.strictE _ (Y.high g' hm'))
      sq (h.lift g g' hm hm') i).trans
      (X.ready.eval_onE Y.ready.toGood G.ready.toGoodMap (g.pole hm) (g'.pole hm') h.pay i).symm)

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
