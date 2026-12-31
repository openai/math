module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ground
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Channel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.GroundPush
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Applying wire flag calculus to a frame in arithmetic

In particular, in the genuine wire system in a hub, we compare
the operations with those on the pushed frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
open Elim Arith
open scoped Ac

variable {O : Arith} {I : Type} {c : Clock I}
  (F : Frame c O.B) (W : WireSys O.B) [W.Complete]

def near (X Y : PureWire c) (x : W.Silk (F X)) :=
  W.slide (F.mul X Y) (W.fstF (F Y) x)

def far (X Y : PureWire c) (y : W.Silk (F Y)) :=
  W.slide (F.mul X Y) (W.sndF (F X) y)

variable (k : Hub O)

abbrev stage : Frame c k.R.B := { F.push k.m.bundleT with
  obj := fun X => k.m.bundleT (F X) }
abbrev field : Frame c k.R.G := (F.stage k).generic

variable {X Y : PureWire c}

variable {F} in
theorem Ground.stage (h : F.Ground) : (F.stage k).Ground := h.push k.strong

theorem field_mul (X Y) :
    ((F.field k).mul X Y).hom = (k.F.mul (F X) (F Y)).hom ≫ₐ k.F.map (F.mul X Y).hom := by
  refine (k.R.gen.map_seq (k.m.bundleT.mul _ _).hom _).trans ?_
  exact congrArg₂ (· ≫ₐ ·) (Mor.aid_seq _).symm rfl

theorem field_left (X Y) (x : k.wire.Silk (F X)) :
    (F.field k).left X Y x = F.near k.wire X Y x := by
  refine Score2.ext (funext fun b => ?_)
  rw [left, carry_ge, field_mul, Mor.seq_push]
  rfl

theorem field_right (X Y) (y : k.wire.Silk (F Y)) :
    (F.field k).right X Y y = F.far k.wire X Y y := by
  refine Score2.ext (funext fun b => ?_)
  rw [right, carry_ge, field_mul, Mor.seq_push]
  exact congrArg (k.F.map _).push (k.F.wireSys_lcyl (F X) (y.ge b)).symm

theorem field_pack (X Y) (x : k.wire.Silk (F X)) (y : k.wire.Silk (F Y)) :
    (F.field k).pack X Y x y = F.near k.wire X Y x + F.far k.wire X Y y :=
  (pack_split ..).trans (congrArg₂ (· + ·) (field_left ..) (field_right ..))

private theorem faithful : k.F.Faithful :=
  fun _ _ _ _ e => k.m.faithfulC (k.R.faithful_gen e)

private theorem lift_iso {D : Ac} (p : AF O.B D) (hp : p.Faithful)
    (e : IsoA (p (F X)) (p (F Y))) (m : X.Matches Y)
    (a : X.Mat Y) (b : Y.Mat X)
    (ha : p.map (F.map X Y a) = e.hom) (hb : p.map (F.map Y X b) = e.inv) :
    ∃ i : F.Iso X Y, p.iso i.toIsoA = e := by
  refine ⟨{
    hom := F.map X Y a
    inv := F.map Y X b
    hom_inv := hp (by rw [p.map_seq, p.map_aid, ha, hb, e.hom_inv])
    inv_hom := hp (by rw [p.map_seq, p.map_aid, ha, hb, e.inv_hom])
    has_hom := has_map m _
    has_inv := has_map m.symm _
    }, IsoA.ext ha⟩

theorem field_lift (e : (F.field k).Iso X Y) :
    ∃ i : F.Iso X Y, k.F.iso i.toIsoA = e.toIsoA := by
  obtain ⟨a,ha⟩ := e.has_hom.exists_map
  obtain ⟨b,hb⟩ := e.has_inv.exists_map
  exact lift_iso F _ (faithful k) e.toIsoA e.matches' a b ha hb

variable {F}

theorem Ground.exists_iso (h : F.Ground) (m : X.Same Y) : Nonempty (F.Iso X Y) := by
  obtain ⟨e⟩ := h.valid.exists_iso m
  obtain ⟨a,ha⟩ := e.has_hom.exists_map
  obtain ⟨b,hb⟩ := e.has_inv.exists_map
  obtain ⟨i,_⟩ := lift_iso F _ O.faithful_gen e.toIsoA e.matches' a b ha hb
  exact ⟨i⟩

theorem has_field {f} (p : F.Has X Y f) :
    (F.field k).Has X Y (k.F.map f) := by
  rcases p with ⟨m,a,rfl⟩
  exact has_map (F := F.field k) m a

def Iso.atStage (e : F.Iso X Y) : (F.field k).Iso X Y :=
  ⟨k.F.iso e.toIsoA, has_field k e.has_hom, has_field k e.has_inv⟩

namespace Ground

variable {k} (h : F.Ground)
include h

theorem smooth (X : PureWire c) : Smooth (F X) := h.neutral X

theorem white_near {x : k.wire.Silk (F X)} (hx : k.White x) (Y : PureWire c) :
    k.White (F.near k.wire X Y x) :=
  fun t => (hx.fstF (h.smooth Y)).slide _ t

theorem white_far {y : k.wire.Silk (F Y)} (hy : k.White y) (X : PureWire c) :
    k.White (F.far k.wire X Y y) :=
  fun t => (hy.sndF (h.smooth X)).slide _ t

theorem white_pack {x : k.wire.Silk (F X)} {y : k.wire.Silk (F Y)}
    (hx : k.White x) (hy : k.White y) :
    k.White ((F.field k).pack X Y x y) := by
  rw [field_pack]
  exact (h.white_near hx Y).add (h.white_far hy X) (h.smooth _)

omit h in
theorem white_iso {x : k.wire.Silk (F X)}
    (hx : k.White x) (e : (F.field k).Iso X Y) :
    k.White (carry e.toIsoA x) := by
  obtain ⟨i,eq⟩ := F.field_lift k e
  rw [← eq]
  exact hx.slide i.toIsoA

variable {s : Screen O} {P : Bases s} (T : Channel s P k)

theorem near_link {x : s.W.Silk (F X)} {x' : k.wire.Silk (F X)} (hx : T.link x x')
    (Y : PureWire c) :
    T.link (F.near s.W X Y x) (F.near k.wire X Y x') :=
  T.slide _ (h.smooth _) (T.fstF (h.smooth Y) hx)

theorem far_link {y : s.W.Silk (F Y)} {y' : k.wire.Silk (F Y)} (hy : T.link y y')
    (X : PureWire c) :
    T.link (F.far s.W X Y y) (F.far k.wire X Y y') :=
  T.slide _ (h.smooth _) (T.sndF (h.smooth X) hy)

end Ground

theorem pushF_near {V : WireSys O.B} [V.Complete] (e : W.Emb V)
    (x : W.Silk (F X)) (Y) :
    e.pushF (F.near W X Y x) = F.near V X Y (e.pushF x) := by
  rw [near, near, e.pushF_slide, e.pushF_fstF]

theorem pushF_far {V : WireSys O.B} [V.Complete] (e : W.Emb V)
    (y : W.Silk (F Y)) (X) :
    e.pushF (F.far W X Y y) = F.far V X Y (e.pushF y) := by
  rw [far, far, e.pushF_slide, e.pushF_sndF]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
