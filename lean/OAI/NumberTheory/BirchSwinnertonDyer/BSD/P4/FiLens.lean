module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.FiTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Integral traces and raw sensor tests

A comparison criterion at a fixed probe. Uses the Sonar change-of-viewer
calculus. In particular takes Fi traces on F slots to tests for F arrows
of raw beads.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Box

open _root_.CategoryTheory CategoryTheory P2 SharedCat Skip Log

variable {C : Context} {W : WX C} (s : W.Probe) {x y : W.Box}

abbrev boxF (x : W.Box) (p : Nat.Primes) :=
  x.secG (.towerPlus _ p)

abbrev goF (x : W.Box) (p) : Skip x.sec (x.boxF p) :=
  x.skip (.clear _) (Glass.towerPlus _ p)

abbrev leaveFi (x : W.Box) (p) : Skip (x.xsFi p) (x.boxF p) :=
  (x.exitFi p).stamp x.d

lemma skip_leaveFi (x : W.Box) (p) :
    x.skipFi p ≫ₛ x.leaveFi p = x.goF p :=
  (x.same_exitFi p).stamp_seq x.d

variable {X Y : Raw C.R.A}

abbrev forwardF {i p}
    (r : Viewer (VP.eval i) x.sec X)
    (r' : Viewer (VP.eval i) (x.boxF p) (X.finite p)) : Prop :=
  r.Bridge r' (x.goF p) (Glass.towerPlus C.R p).push (𝟙 _)

lemma bridge_leaveFi {p i} {r : Viewer (VP.eval i) x.sec X}
    {r' : Viewer (VP.eval i) (x.boxF p) (X.finite p)}
    (e : forwardF r r') :
    (wxFi p i r).Bridge r' (x.leaveFi p) (Raw.baseChange (C.R.fi p).subtype) (𝟙 _) := by
  refine (bridge_wxFi p i r).cancel_id (tight_skipFi p)
    (W.more_test (.towerIntPlus _ p) (Glass.towerIncPlus _ p) i) ?_
  rw [skip_leaveFi]
  exact e

variable {hx : x.Solid} {hy : y.Solid}

lemma test_forwardF
    {r : Viewer (VP.eval s.i) x.sec X}
    {r' : Viewer (VP.eval s.i) (x.boxF s.p) (X.finite s.p)}
    {t : Viewer (VP.eval s.i) y.sec Y}
    {t' : Viewer (VP.eval s.i) (y.boxF s.p) (Y.finite s.p)}
    (er : forwardF r r') (et : forwardF t t')
    {f : x.xsFi s.p ⟶ y.xsFi s.p} {g : x.boxF s.p ⟶ y.boxF s.p}
    {a : x.xs s ⟶ y.xs s}
    (w : here f ≫ₛ y.leaveFi s.p = x.leaveFi s.p ≫ₛ here g)
    (h : TracksFi s hx hy f a) :
    C.R.TestF s.p s.n (r'.peer t' g)
      ((sonar s hx r).peer (sonar s hy t) a) := by
  have k : r'.peer t' g = (Raw.baseChange (C.R.fi s.p).subtype).map
      ((wxFi s.p s.i r).peer (wxFi s.p s.i t) f) :=
    Viewer.Bridge.square_id (A := Raw.baseChange (C.R.fi s.p).subtype)
      (x := (C.R.floorF s.p).obj X) (x' := (C.R.floorF s.p).obj Y)
      (bridge_leaveFi er) (bridge_leaveFi et) w
  rw [k]
  exact .of_floor _ _ _ _ _ (peer_sonar_tracksFi s hx hy r t h).symm

variable {A B : W.vp}

abbrev atop (r : RepBy x.sec A) (g : Glass C.R) :=
  x.moreRep (g := .clear _) g r

lemma atop_bridge (r : RepBy x.sec A) (g : Glass C.R) (i : W.α) :
    Viewer.Bridge (r.change (VP.eval i)) ((atop r g).change (VP.eval i))
      (x.skip (.clear _) g) g.push (𝟙 _) := by
  unfold Viewer.Bridge Viewer.ray
  rw [RepBy.ray_change, RepBy.ray_change, ← Skip.assoc]
  have e := x.along_more (g := .clear _) g r
  rw [show _ ≫ₛ (atop r g).skip = _ from e.square, Skip.assoc,
    Skip.assoc, repSkip_seq_id, repSkip_seq_id]
  rfl

lemma at_peer (r : RepBy x.sec A) (t : RepBy y.sec B) {g : Glass C.R}
    {f : x.secG g ⟶ y.secG g} {b}
    (e : (atop r g).Rel (atop t g) f b) (i : W.α) :
    Viewer.peer ((atop r g).change (VP.eval i)) ((atop t g).change (VP.eval i)) f = b.raw i := by
  rw [Viewer.peer, RepBy.change_send, e.send]
  rfl

abbrev atopF (r : RepBy x.sec A) (p) := atop r (.towerPlus _ p)

lemma atop_forwardF (r : RepBy x.sec A) (p) (i : W.α) :
    forwardF (r.change (VP.eval i)) ((atopF r p).change (VP.eval i)) :=
  atop_bridge ..

lemma test_boxF (r : RepBy x.sec A) (t : RepBy y.sec B)
    {f : x.xsFi s.p ⟶ y.xsFi s.p} {g : x.boxF s.p ⟶ y.boxF s.p}
    {a : x.xs s ⟶ y.xs s} {b}
    (w : here f ≫ₛ y.leaveFi s.p = x.leaveFi s.p ≫ₛ here g)
    (h : TracksFi s hx hy f a)
    (e : (atopF r s.p).Rel (atopF t s.p) g b) :
    C.R.TestF s.p s.n (X := A.raw s.i) (Y := B.raw s.i) (b.raw s.i)
      ((lamp s hx r).peer (lamp s hy t) a) := by
  rewrite [← at_peer r t e s.i]
  exact test_forwardF s (atop_forwardF ..) (atop_forwardF ..) w h

end BSD.P4.WX.Box

namespace BSD.P4.WX.Tray

open _root_.CategoryTheory CategoryTheory P2 SharedCat Skip Log Box
variable {C : Context} {W : WX C} {x y : W.Tray} {hx : x.Solid} {hy : y.Solid}

lemma test_slotF (s : W.Probe) {d} {A B : W.vp}
    (r : RepBy (x.box d).sec A) (t : RepBy (y.box d).sec B)
    {f : x.slotFi s.p ⟶ y.slotFi s.p}
    {g : x.slotF s.p ⟶ y.slotF s.p}
    {a : x.probeSlot s ⟶ y.probeSlot s} {b}
    (w : (x.exitFi s.p).NatRel (y.exitFi s.p) f g)
    (h : (hx.testFi s.p s.i s.n).NatRel (hy.testFi s.p s.i s.n) f a)
    (e : (atopF r s.p).Rel (atopF t s.p) ((Γmap g).app d) b) :
    C.R.TestF s.p s.n (X := A.raw s.i) (Y := B.raw s.i) (b.raw s.i)
      ((lamp s hx r).peer (lamp s hy t) ((Γmap a).app (s.tw W.dial d))) :=
  test_boxF s r t (f := (Γmap f).app d) (square_iff.mpr (w d)) (h d) e

lemma test_traceF {p : Nat.Primes} {d} {A B : W.vp}
    (r : RepBy (x.box d).sec A) (t : RepBy (y.box d).sec B)
    {g : x.slotF p ⟶ y.slotF p} {a : Tip x y p} {b}
    (h : hx.TraceF hy g a)
    (e : (atopF r p).Rel (atopF t p) ((Γmap g).app d) b)
    (i : W.α) (n : ℕ) :
    C.R.TestF p n (X := A.raw i) (Y := B.raw i) (b.raw i)
      ((lamp (probe% W p i n) hx r).peer (lamp (probe% W p i n) hy t)
        ((Γmap (a i n)).app ((probe% W p i n).tw W.dial d))) :=
  let ⟨_,w,h⟩ := h
  test_slotF (probe% W p i n) r t w (h i n) e

end BSD.P4.WX.Tray

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat WX.Box Scroll

variable (C : Context) (s : Spec) (w : Wrd Unit) (τ : ℕ) (g : Glass C.R)

lemma master_groundMore :
    (master C).groundMore s w τ (hub_loose C g) =
      atop (boxRep C s w τ) g :=
  WX.Step.stepRep_refl (x := box C s w τ) ((hub_blank ..).push g) (atop _ g)

lemma atop_scalar :
    atop (boxRep C s 1 τ) g =
    (hub C).beadBoxRep (hub_light C) () s 1 τ (hub_loose C g) :=
  (master_groundMore C s 1 τ g).symm.trans ((master C).ground_scalar ..)

lemma atop_plus (V : Primary) (c : ℝ) :
    atop (boxRep C s (plus V c) τ) g =
    (hub C).beadBoxRep (hub_light C) () s (plus V c) τ (hub_loose C g) :=
  (master_groundMore C s (plus V c) τ g).symm.trans ((master C).ground_plus ..)

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
