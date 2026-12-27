module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationSystems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Coda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slice

/-!
# Principal-section systems

The scalar principal sections form a venue, by the adelic short
exact sequence. We therefore get the station system also here.
(Arrows of stations for fixed global node only.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat Common

variable {C : P4.Context} {D E F : Sheet C} {S : Finset Nat.Primes}

namespace Sheet

/-- Local venue restricted to global stars and labels. -/
abbrev localVenue (D : Sheet C) (v : SPlace ℚ S) :=
  (D.venue (.laur v.val)).narrowTo (Node.toLaur S v.val)

abbrev localFlow (D : Sheet C) (v : SPlace ℚ S) :
    (D.venue (.glob S)).Flow (D.localVenue v) :=
  (flow (le_refl D) (Node.toLaur S v.val)).narrowTo le_rfl

abbrev localInc (d : D ≤ E) (v : SPlace ℚ S) :
    (D.localVenue v).Flow (E.localVenue v) :=
  (flow d le_rfl).narrowTo (Node.toLaur S v.val)

lemma principalSES (D : Sheet C) (a : Wheel C (.glob S)) (M) :
    RowSES (fun v => (D.localFlow v).push a M) (fun v => (D.quot a v).app M) := by
  let p := D.adelesParts a M
  have l : p.lift (fun v => (D.localFlow v).push a M) = D.diag a M :=
    p.π_ext fun v => (p.lift_π _ v).trans (D.diag_π a M v).symm
  have r : p.desc (fun v => (D.quot a v).app M) = D.quotient a M :=
    p.ι_ext fun v => p.ι_desc _ v
  refine .of p ?_
  rw [l, r]
  exact D.diagSES a M

abbrev coda (D : Sheet C) (S) : Venue.Coda (D.localFlow (S := S)) where
  V := D.Y
  add _ := inferInstanceAs (D.view _ _).Additive
  quot v a M := (D.quot a v).app M
  natural v a _ _ u := ((D.quot a v).naturality u).symm
  ses := D.principalSES
  res {a b} h M := (moveY (a := a) (b := b) (le_refl D) h).app M
  quot_res v {a b} h M := by
    change _ = ((D.venue _).res (a := Wheel.up a (Node.toLaur S v.val)) (b := Wheel.up b (Node.toLaur S v.val)) h M) ≫ _
    rw [venue_res]
    exact NatTrans.congr_app (quot_moveY (a := a) (b := b) le_rfl h v) M

abbrev venueY (D : Sheet C) (S) : Venue C.model.axes (Curr C) (.glob S) :=
  (D.coda S).venue

lemma venueY_plain (D : Sheet C) (S M) : (D.venueY S).plain M = D.systemY S M := rfl

abbrev actY (D : Sheet C) (a : Wheel C (.glob S)) {M N} (f : Paint → (M ⟶ N)) :
    (D.Y a).obj M ⟶ (D.Y a).obj N :=
  (D.venueY S).act a f

@[reassoc] lemma quot_actY (D : Sheet C) (a : Wheel C (.glob S))
    (v : SPlace ℚ S) {M N : FAb} {f : Paint → (M ⟶ N)}
    (h : (Node.glob S).Label a.val.face f) :
    (D.quot a v).app M ≫ D.actY a f =
      D.act (a.up (Node.toLaur S v.val)) f ≫ (D.quot a v).app N :=
  (D.coda S).quot_act v a h

abbrev quotFlow (D : Sheet C) (v : SPlace ℚ S) :
    (D.localVenue v).Flow (D.venueY S) :=
  (D.coda S).endFlow v

abbrev flowY (d : D ≤ E) (S) : (D.venueY S).Flow (E.venueY S) :=
  (D.coda S).toFlow (E.coda S) (localInc d)
    (fun a M => (moveY d (le_refl a.val)).app M)
    (fun v a M => NatTrans.congr_app (quot_moveY d (le_refl a.val) v) M)

lemma flowY_refl (D : Sheet C) (S) : flowY (le_refl D) S = .refl _ :=
  Venue.Flow.ext fun a M => NatTrans.congr_app (moveY_refl D a) M

lemma flowY_trans (d : D ≤ E) (e : E ≤ F) (S) :
    (flowY d S).trans (flowY e S) = flowY (d.trans e) S :=
  Venue.Flow.ext fun a M => NatTrans.congr_app
    (moveY_moveY d (le_refl a.val) e (le_refl a.val)) M

lemma quotFlow_inc (d : D ≤ E) (v : SPlace ℚ S) :
    (D.quotFlow v).trans (flowY d S) = (localInc d v).trans (E.quotFlow v) :=
  Venue.Flow.ext fun a M => NatTrans.congr_app (quot_moveY d (le_refl a.val) v) M

end Sheet

variable (X : Station (Node.glob S))

/-- Station systemY. -/
abbrev Station.systemY (D : Sheet C) : Wheel C (Node.glob S) ⥤ Curr C :=
  X.transport.system (D.venueY S)

abbrev Station.systemIncY (d : D ≤ E) : X.systemY D ⟶ X.systemY E :=
  X.transport.flow (Sheet.flowY d S)

lemma Station.systemIncY_refl (D : Sheet C) : X.systemIncY (le_refl D) = 𝟙 _ := by
  unfold systemIncY
  rw [Sheet.flowY_refl, Transport.flow_refl]

lemma Station.systemIncY_trans (d : D ≤ E) (e : E ≤ F) :
    X.systemIncY (d.trans e) = X.systemIncY d ≫ X.systemIncY e := by
  unfold systemIncY
  rw [← Transport.flow_trans, Sheet.flowY_trans]

variable {X} {Y : Station (Node.glob S)} {Z : Station (Node.glob S)}

namespace Route
variable (r : Route X Y)

/-- Arrow on principal systems. -/
abbrev systemMapY (D : Sheet C) :
    X.systemY D ⟶ Y.systemY D :=
  r.transport.systemMap (Sheet.flowY le_rfl S)

lemma refl_systemMapY (X : Station (Node.glob S)) (D : Sheet C) :
    (refl X).systemMapY D = 𝟙 (X.systemY D) :=
  X.systemIncY_refl D

lemma trans_systemMapY (s : Route Y Z) (D : Sheet C) :
    (r.trans s).systemMapY D =
      r.systemMapY D ≫ s.systemMapY D := by
  unfold systemMapY
  rw [← systemMap_trans, Sheet.flowY_trans]

@[reassoc]
lemma systemIncY (d : D ≤ E) :
    X.systemIncY d ≫ r.systemMapY E =
      r.systemMapY D ≫ Y.systemIncY d := by
  unfold Station.systemIncY systemMapY
  rw [Transport.Hom.flow_systemMap, Transport.Hom.systemMap_flow,
    Sheet.flowY_trans, Sheet.flowY_trans]

lemma systemMapY_ext (s : Route X Y)
    (h : ∀ (F : Finset ℝ) i, i ∈ F → ∀ x, r.turn F i i x = s.turn F i i x)
    (D : Sheet C) :
    r.systemMapY D = s.systemMapY D :=
  r.transport.systemMap_ext s.transport _ h

lemma systemMapY_matched {r s : Route X Y}
    (hr : r.Matched) (hs : s.Matched) (e : r.ab = s.ab)
    (D : Sheet C) :
    r.systemMapY D = s.systemMapY D :=
  r.systemMapY_ext s (fun _ _ hi _ => by rw [hr.turn hi, hs.turn hi, e]) D

end Route

section Full

variable (X) (hx : X.seat.full = true)

/-- Root change: restriction followed by the label-dependent transport. -/
lemma Station.systemY_map (D : Sheet C) (a b : Wheel C (Node.glob S)) (f : a ⟶ b) :
    ((X.force hx).systemY D).map f =
      (moveY (a := a) (b := b) (le_refl D) (leOfHom f)).app X.A ≫
      D.actY b ((Route.refl X).turn b.val.face a.val.root b.val.root) :=
  Station.map_force hx (D.venueY S) f

lemma Station.systemY_map_root (D : Sheet C) (a b : Wheel C (Node.glob S)) (f : a ⟶ b)
    (hr : a.val.root = b.val.root) :
    ((X.force hx).systemY D).map f =
      (moveY (a := a) (b := b) (le_refl D) (leOfHom f)).app X.A :=
  Station.map_fixed_force hx (D.venueY S) f hr

lemma Station.systemIncY_app (d : D ≤ E) (a : Wheel C (Node.glob S)) :
    ((X.force hx).systemIncY d).app a =
      (moveY d (le_refl a.val)).app X.A := by
  let U := X.force hx
  have := U.transport.π_flow (Sheet.flowY d S) a
  exact ((Category.id_comp _).symm.trans this).trans (Category.comp_id _)

end Full

section SameNode

variable (r : Route X Y) (hx : X.seat.full = true) (hy : Y.seat.full = true)

lemma Route.systemMapY_app (D : Sheet C) (a : Wheel C (Node.glob S)) :
    ((r.force hx hy).systemMapY D).app a =
      D.actY a (r.turn a.val.face a.val.root a.val.root) := by
  unfold systemMapY
  rw [Sheet.flowY_refl]
  exact (r.app_force hx hy (Venue.Flow.refl (D.venueY S)) a).trans (Category.id_comp _)

variable {r}

lemma Route.Matched.systemMapY_app (hr : r.Matched) (D : Sheet C) (a : Wheel C (Node.glob S)) :
    ((r.force hx hy).systemMapY D).app a = (D.Y a).map r.ab := by
  unfold Route.systemMapY
  rw [Sheet.flowY_refl]
  exact (hr.app_force hx hy (Venue.Flow.refl (D.venueY S)) a).trans (Category.id_comp _)

end SameNode

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat (Node.glob S) ι) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

/-- Functorial in coefficients. -/
abbrev systemY : FRep T ⥤ Wheel C (Node.glob S) ⥤ Curr C :=
  s.systemsAlong r _ (Sheet.flowY_refl D S)

lemma systemY_obj (M : FRep T) : (s.systemY D r).obj M = (s.station r M).systemY D := rfl

lemma systemY_map (f : M ⟶ N) :
    (s.systemY D r).map f = (s.coeff r f).systemMapY D := rfl

lemma systemY_map_app (hs : s.full = true) (f : M ⟶ N) (a : Wheel C (Node.glob S)) :
    (((s.force hs).systemY D r).map f).app a =
      (D.Y a).map ((FRep.forgetAb T).map f) :=
  (s.matched_coeff r f).systemMapY_app hs hs D a

instance : (s.systemY D r).Additive := s.additive_systemsAlong r _ _

lemma systemY_isSES {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.systemY D r).map f) ((s.systemY D r).map g) :=
  s.isSES_systemsAlong r _ _ f g fun a => D.view_isSES _ _ (Wheel.valid a) h

variable {D}

abbrev systemIncY (d : D ≤ E) : s.systemY D r ⟶ s.systemY E r where
  app M := (s.station r M).systemIncY d
  naturality _ _ f := ((s.coeff r f).systemIncY d).symm

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
