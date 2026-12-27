module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Force


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {D E F : Sheet C}
variable {n m k : Node}

namespace Sheet

abbrev venue (D : Sheet C) (n) : Venue C.model.axes (Curr C) n where
  V := D.V
  add a := inferInstanceAs (D.view _ _).Additive
  res h M := (D.systemV n M).map (homOfLE h)
  res_id a M := (D.systemV n M).map_id a
  res_comp h k M := ((D.systemV n M).map_comp (homOfLE h) (homOfLE k)).symm
  act a := D.act a
  act_const := D.act_const
  act_add := D.act_add
  act_comp := D.act_act
  act_ext := D.act_ext
  act_res h _ _ _ hf := by
    rw [systemV_map, systemV_map]
    exact act_move _ _ _ hf

lemma venue_res (D : Sheet C) {a b : Wheel C n} (h : a ≤ b) (M) :
    (D.venue n).res h M = (move (a := a) (b := b) (le_refl D) le_rfl h).app M :=
  D.systemV_map (homOfLE h) M

lemma venue_plain (D : Sheet C) (n M) : (D.venue n).plain M = D.systemV n M := rfl

abbrev flow (d : D ≤ E) (h : n ≤ m) : (D.venue n).Flow (E.venue m) where
  le := h
  push a M := (move (a := a) (b := Wheel.up a h) d h le_rfl).app M
  act_push _ _ _ _ hf := act_move _ _ _ hf
  res_push l M := by
    rw [venue_res, venue_res, ← NatTrans.comp_app, ← NatTrans.comp_app, move_move, move_move]

lemma flow_refl (D : Sheet C) (n) : flow (le_refl D) (le_refl n) = .refl _ :=
  Venue.Flow.ext fun a M => NatTrans.congr_app (move_refl D a) M

lemma flow_trans (d : D ≤ E) (h : n ≤ m) (e : E ≤ F) (i : m ≤ k) :
    (flow d h).trans (flow e i) = flow (d.trans e) (h.trans i) :=
  Venue.Flow.ext fun a M => NatTrans.congr_app (move_move
    (a := a) (b := Wheel.up a h) (c := Wheel.up a (h.trans i))
    d h le_rfl e i le_rfl) M

end Sheet

variable (X : Station n)

/-- Station system. -/
abbrev Station.system (D : Sheet C) : Wheel C n ⥤ Curr C :=
  X.transport.system (D.venue n)

abbrev Station.systemInc (d : D ≤ E) : X.system D ⟶ X.system E :=
  X.transport.flow (Sheet.flow d le_rfl)

lemma Station.systemInc_refl (D : Sheet C) : X.systemInc (le_refl D) = 𝟙 _ := by
  unfold systemInc
  rw [Sheet.flow_refl, Transport.flow_refl]

lemma Station.systemInc_trans (d : D ≤ E) (e : E ≤ F) :
    X.systemInc (d.trans e) = X.systemInc d ≫ X.systemInc e := by
  unfold systemInc
  rw [← Transport.flow_trans, Sheet.flow_trans]

variable {X} {Y : Station m} {Z : Station k}

namespace Route
variable (r : Route X Y)

/-- Arrow on systems (over stars in the smaller domain). -/
abbrev systemMap (D : Sheet C) :
    X.system D ⟶ (narrow r.change.le).obj (Y.system D) :=
  r.transport.systemMap (Sheet.flow le_rfl r.change.le)

lemma refl_systemMap (X : Station n) (D : Sheet C) :
    (refl X).systemMap D = 𝟙 (X.system D) :=
  X.systemInc_refl D

lemma trans_systemMap (s : Route Y Z) (D : Sheet C) :
    (r.trans s).systemMap D =
      r.systemMap D ≫ (narrow r.change.le).map (s.systemMap D) := by
  unfold systemMap
  rw [← systemMap_trans, Sheet.flow_trans]

@[reassoc]
lemma systemInc (d : D ≤ E) :
    X.systemInc d ≫ r.systemMap E =
      r.systemMap D ≫ (narrow r.change.le).map (Y.systemInc d) := by
  unfold Station.systemInc systemMap
  rw [Transport.Hom.flow_systemMap, Transport.Hom.systemMap_flow,
    Sheet.flow_trans, Sheet.flow_trans]

lemma systemMap_ext (s : Route X Y)
    (h : ∀ (F : Finset ℝ) i, i ∈ F → ∀ x, r.turn F i i x = s.turn F i i x)
    (D : Sheet C) :
    r.systemMap D = s.systemMap D :=
  r.transport.systemMap_ext s.transport _ h

lemma systemMap_matched {r s : Route X Y}
    (hr : r.Matched) (hs : s.Matched) (e : r.ab = s.ab)
    (D : Sheet C) :
    r.systemMap D = s.systemMap D :=
  r.systemMap_ext s (fun _ _ hi _ => by rw [hr.turn hi, hs.turn hi, e]) D

end Route

section Full

variable (X) (hx : X.seat.full = true)

/-- Root change: restriction followed by the label-dependent transport. -/
lemma Station.system_map (D : Sheet C) (a b : Wheel C n) (f : a ⟶ b) :
    ((X.force hx).system D).map f =
      (move (a := a) (b := b) (le_refl D) le_rfl (leOfHom f)).app X.A ≫
      D.act b ((Route.refl X).turn b.val.face a.val.root b.val.root) := by
  refine (Station.map_force hx _ f).trans ?_
  rw [Transport.arrow, Sheet.venue_res]

lemma Station.system_map_root (D : Sheet C) (a b : Wheel C n) (f : a ⟶ b)
    (hr : a.val.root = b.val.root) :
    ((X.force hx).system D).map f =
      (move (a := a) (b := b) (le_refl D) le_rfl (leOfHom f)).app X.A :=
  (Station.map_fixed_force hx _ _ hr).trans (Sheet.venue_res ..)

lemma Station.systemInc_app (d : D ≤ E) (a : Wheel C n) :
    ((X.force hx).systemInc d).app a =
      (move d (le_refl n) (le_refl a.val)).app X.A := by
  let U := X.force hx
  have := U.transport.π_flow (Sheet.flow d le_rfl) a
  exact ((Category.id_comp _).symm.trans this).trans (Category.comp_id _)

end Full

section FullRoute

variable (r : Route X Y) (hx : X.seat.full = true) (hy : Y.seat.full = true)

lemma Route.systemMap_app (D : Sheet C) (a : Wheel C n) :
    ((r.force hx hy).systemMap D).app a =
      (move (a := a) (b := a.up r.change.le) (le_refl D) r.change.le le_rfl).app X.A ≫
      D.act (a.up r.change.le) (r.turn a.val.face a.val.root a.val.root) :=
  r.app_force hx hy (Sheet.flow le_rfl r.change.le) a

variable {r}

lemma Route.Matched.systemMap_app (hr : r.Matched) (D : Sheet C) (a : Wheel C n) :
    ((r.force hx hy).systemMap D).app a =
      (move (a := a) (b := a.up r.change.le) (le_refl D) r.change.le le_rfl).app X.A ≫
      (D.V (a.up r.change.le)).map r.ab :=
  hr.app_force hx hy (Sheet.flow le_rfl r.change.le) a

lemma Route.Matched.systemMap_jump (hr : r.Matched) (D : Sheet C) (a : Wheel C n) :
    ((r.force hx hy).systemMap D).app a =
      Node.jump (D.wide a.val X.A) r.change.le ≫
      (D.V (a.up r.change.le)).map r.ab := by
  rw [hr.systemMap_app hx hy, move_up]; rfl

end FullRoute

section SameNode

variable {Y : Station n} (r : Route X Y) (hx : X.seat.full = true) (hy : Y.seat.full = true)

lemma Route.systemMap_same (D : Sheet C) (a : Wheel C n) :
    ((r.force hx hy).systemMap D).app a =
      D.act a (r.turn a.val.face a.val.root a.val.root) := by
  rw [systemMap_app]
  erw [move_refl D a, NatTrans.id_app, Category.id_comp]

variable {r}

lemma Route.Matched.systemMap_same (hr : r.Matched) (D : Sheet C) (a : Wheel C n) :
    ((r.force hx hy).systemMap D).app a = (D.V a).map r.ab := by
  rw [hr.systemMap_app hx hy]
  erw [move_refl D a, NatTrans.id_app, Category.id_comp]

end SameNode

/-- Exactness hypothesis on coefficients used throughout (underlying
ℤ-modules). -/
abbrev FRep.SES {T : Type} [Group T] [TopologicalSpace T]
    {L M N : FRep T} (f : L ⟶ M) (g : M ⟶ N) :=
  IsSES ((FRep.forgetAb T).map f).hom ((FRep.forgetAb T).map g).hom

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat n ι) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

/-- Functorial in coefficients. -/
abbrev system : FRep T ⥤ Wheel C n ⥤ Curr C :=
  s.systemsAlong r _ (Sheet.flow_refl D n)

lemma system_obj (M : FRep T) : (s.system D r).obj M = (s.station r M).system D := rfl

lemma system_map (f : M ⟶ N) :
    (s.system D r).map f = (s.coeff r f).systemMap D := rfl

lemma system_map_app (hs : s.full = true) (f : M ⟶ N) (a : Wheel C n) :
    (((s.force hs).system D r).map f).app a =
      (D.V a).map ((FRep.forgetAb T).map f) :=
  (s.matched_coeff r f).systemMap_same hs hs D a

instance : (s.system D r).Additive := s.additive_systemsAlong r _ _

lemma system_isSES {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.system D r).map f) ((s.system D r).map g) :=
  s.isSES_systemsAlong r _ _ f g fun a => D.view_isSES _ _ (Wheel.valid a) h

variable {D}

abbrev systemInc (d : D ≤ E) : s.system D r ⟶ s.system E r where
  app M := (s.station r M).systemInc d
  naturality _ _ f := ((s.coeff r f).systemInc d).symm

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
