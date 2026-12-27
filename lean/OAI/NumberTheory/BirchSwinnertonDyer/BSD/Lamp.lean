module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonar

/-!
# Raw sensor gauges

Given a representation by VP, we use as our gauge at a sensor
the Viewer from sonar, with raw target given by the pointwise reduction.

For scalar sheets and panes we match this to the breeze.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.VP
open _root_.CategoryTheory CategoryTheory SharedCat
variable {I : Type} {R R' : Type*} [Ring R] [Ring R']
variable {L : Plot R} {b : Budget I} {S T : I → Subring R} {U : Subring R'}
variable (i : I)

lemma sample_push_enlarge {A : VP L b S} (v : Vec A) (h : S ≤ T)
    (φ : R →+* R') (bnd : ∀ x ∈ T i, φ x ∈ U) :
    Vec.push (RawOver.baseChange φ (fun x hx => bnd x (h i hx)))
      (Vec.push (evalOver (S := S) i) v) =
    Vec.push (RawOver.baseChange φ bnd) (Vec.push (evalOver i) (Vec.push (enlarge h) v)) := rfl

end BSD.Log.VP

namespace BSD.P4.WX.Box

open _root_.CategoryTheory CategoryTheory P2 Log Skip

variable {C : Context} {W : WX C} (k : W.Probe)
variable {x y : W.Box} (hx : x.Solid) (hy : y.Solid)
variable {p q : W.vp} (r : RepBy x.sec p) (s : RepBy y.sec q)

/-- Sensor Viewer from representation by VP. -/
abbrev lamp : Viewer k.forget (x.xs k) (k.raw.obj (p.raw k.i)) :=
  sonar k hx (r.change (VP.eval k.i))

abbrev lampRep : RepBy (x.xs k) (k.change.obj p) :=
  (r.change k.change).pre (transfer k hx).symm

set_option backward.isDefEq.respectTransparency false in
lemma lamp_eq : lamp k hx r = (lampRep k hx r).change k.forget := by
  refine (bridge_sonar ..).unique_target (tight_trace ..) ?_
  unfold Viewer.Bridge Viewer.ray
  rw [RepBy.ray_change, RepBy.ray_change, ← Skip.assoc]
  have e := r.along_push k.change (transfer k hx)
  rw [show trace k hx ≫ₛ (lampRep k hx r).skip = _ from e.square, Skip.assoc]
  rw [Skip.assoc, repSkip_seq_id, repSkip_seq_id]
  rfl

lemma peer_lamp {f : x.sec ⟶ y.sec} {g : x.xs k ⟶ y.xs k} {a : p ⟶ q}
    (h : r.Rel s f a) (t : Tracks k hx hy f g) :
    (lamp k hx r).peer (lamp k hy s) g = k.raw.map (a.raw k.i) := by
  unfold lamp
  rw [peer_sonar_tracks _ _ _ _ _ t, Viewer.peer, RepBy.change_send, h.send]
  rfl

end BSD.P4.WX.Box

namespace BSD.P4.Bead.Scroll

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat WX.Box

variable {C : Context} (S : Scroll C) (k : S.W.Probe)
variable {P Q : Width}

abbrev path := TMap.ofHom (STw.path k.p)

lemma file_twist : k.tw S.W.dial (S.twist P) = S.path k (totalPole P) := k.tw_unary S.W.dial (S.pole P)

open RepBy Scan

abbrev smallEval := VP.evalOver (L := C.R.plot) (b := S.b)
  (S := fun i => C.R.palette {realAxis ((S.W.B i).k ())}) k.i

abbrev scopeObj (A : S.small) : RawOver (C.R.palette {k.sense.dir}) :=
  (S.smallEval k).obj A

abbrev scoop {A : S.small} (v : Vec A) : Vec (S.scopeObj k A) :=
  Vec.push (S.smallEval k) v

lemma sample_push {A : S.small} (v : Vec A) :
    Vec.push k.sense.breezeOver (S.scoop k v) =
      Vec.push k.change (Vec.push S.enlarge v) :=
  VP.sample_push_enlarge (T := fun i => C.R.live (S.W.B i).s)
    (U := (C.R.refine k.p).palettePlus k.n k.sense.B.s)
    k.i v (fun i => C.R.live_of_mem ((S.W.B i).mem ()))
    (C.R.reduce (k.p.val ^ k.n)) ((C.R.refine k.p).reduce_mem k.sense.B k.n)

lemma lampRep_match
    {x : S.W.Box} (hx : x.Solid) {A : S.small}
    (r : RepBy x.sec (S.enlarge.obj A)) {e} (he : k.tw S.W.dial x.d = e)
    (t : RepBy ((Γ (x.skin k)).obj e) (k.change.obj (S.enlarge.obj A)))
    (h : ∀ v : Vec A, (hx.test k).pt (fromSmall r.iso.inv v) =
       ⟨_, (Vec.push (Obj.toReps k.sense.breezeOver) (S.scoop k v)).ap
         t.iso.inv⟩) :
    lampRep k hx r ≍ t := by
  subst e
  apply heq_of_eq
  unfold lampRep
  apply transported_eq _ _ _ _ ((Vec.span_univ A).push S.enlarge)
  rintro _ ⟨v, _, rfl⟩
  have e := Pt.mk_eq_mk.mp (h v)
  rewrite [Obj.push_toReps, S.sample_push k] at e
  exact e

abbrev wireLamp (hp : nominal C ≤ P) :=
  lamp k (S.sheetSolid 1) (S.wireRep hp)

abbrev wireAt (P : Width) :
    RepBy ((Γ (k.sense.X 1)).obj (S.path k (totalPole P)))
      (k.change.obj (S.wireVP P)) :=
  ⟨(k.sense.breeze.app (totalPole P)).symm⟩

lemma wire_lampRep (hp : nominal C ≤ P) :
    lampRep k (S.sheetSolid 1) (S.wireRep hp) ≍ S.wireAt k P :=
  S.lampRep_match k (x := S.sheet 1 P) (S.sheetSolid 1)
    (S.wireRep hp) (S.file_twist k) (S.wireAt k P)
    (S.test_wire hp k)

namespace Run

variable {S} (n : S.Run)
variable {h : ℝ}

abbrev paneLamp (he : P infinity = h) :=
  lamp k (n.paneSolid 1) (n.paneRep he)

abbrev paneAt (he : P infinity = h) :
    RepBy ((Γ ((n.paneTray 1).skin k)).obj (S.path k (totalPole P)))
      (k.change.obj (n.paneVP h)) :=
  ⟨(k.sense.breeze.flashIso (n.filed he k)).symm⟩

lemma pane_lampRep (he : P infinity = h) :
    lampRep k (n.paneSolid 1) (n.paneRep he) ≍ n.paneAt k he :=
  S.lampRep_match k (x := n.paneBox 1 P) (n.paneSolid 1)
    (n.paneRep he) (S.file_twist k) (n.paneAt k he)
    (n.test_pane he k)

end Run
end BSD.P4.Bead.Scroll

namespace BSD.P2.RepBy

open _root_.CategoryTheory CategoryTheory P4 SharedCat
universe w
variable {P Q : Type*} [Category.{w} P] [Category.{w} Q] [Preadditive P] [Preadditive Q]
variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {X Y : Sh I T (Obj P)}
variable {x y : P}
variable {d e d' e' : T}

lemma peer_sat (F : P ⥤ Q) [F.Additive]
    {r : RepBy ((Γ X).obj d) x} {s : RepBy ((Γ Y).obj e) y}
    {r' : RepBy ((Γ X).obj d') x} {s' : RepBy ((Γ Y).obj e') y}
    (hd : d = d') (he : e = e') (hr : r ≍ r') (hs : s ≍ s')
    {c : T} {f : Sat X Y c} {a : x ⟶ y}
    {p : d' + c ≤ e'} (q : d + c ≤ e)
    (h : r'.Rel s' (f.Γ.app _ _ p) a) :
    Viewer.peer (r.change F) (s.change F) (f.Γ.app _ _ q) = F.map a := by
  subst d' e'
  rw [eq_of_heq hr, eq_of_heq hs, Viewer.peer, change_send, h.send]

end BSD.P2.RepBy

namespace BSD.P4.WX.Box

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C} (k : W.Probe)

abbrev tw (k : W.Probe) := k.tw W.dial

variable (x : W.Tray) (hx : x.Solid)

abbrev sensorπ : x.leaf.skin k ⟶ x.skin k :=
  QSlot.π _ _

lemma tracks_π (hl : x.leaf.Solid) (d) :
    Tracks k (x := x.leaf.box d) (y := x.box d) hl hx ((Γmap x.π).app d)
      ((Γmap (sensorπ k x)).app (tw k d)) :=
  (W.scan hx.valid).natRel_π hx.reg hx.regSense k d

lemma tracks_go {d e} (le : d ≤ e) :
    Tracks k (x := x.box d) (y := x.box e) hx hx ((Γ x.slot).go le)
      ((Γ (x.skin k)).go ((tw k).monotone le)) :=
  (hx.test k).naturality le

end BSD.P4.WX.Box

end OAI.NumberTheory.BirchSwinnertonDyer
