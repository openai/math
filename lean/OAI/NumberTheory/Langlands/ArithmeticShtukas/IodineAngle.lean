module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Adders
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Afloat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Aroma

/-!
# Cameras for the annual pose

An `Atlas` pose will use an `Image` (reads inked letters).
Here we set up cameras and images. In EP we need the image
from actual actors too, for which we can use constant
families over the cabin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open LatticeModifications Place Display Yard Icarus Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N]
variable {p : Nat.Primes} {m : Actual B p} {t : Timbral m}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}

namespace Iodine

variable (v : t.Valid) (s : g.Shop) (x : Host l y)

theorem stillD (w : ℝ) :
    Still (t.costume s x) (t.medium v x.1.a x.2 w) where
  map := t.wire_ok v x.1.a x.2 w
  join := t.wire_mul_ok v x.1.a x.2 w
  one := t.wire_unit_ok v x.1.a x.2 w

abbrev cameraD {r T} (j : (t.costume s x).Jacket r T) (w : ℝ) :
    Camera (t.costume s x) r T where
  jacket := j
  pen := t.ink v s x w j
  still := stillD v s x w
  store := t.adder v s x w j

abbrev cameraA (h : m.Polished) {r T} (j : (m.costume h s).Jacket r T) :
    Camera (m.costume h s) r T where
  jacket := j
  pen := whiteInk j.coat
  still := ⟨fun _ => trivial, fun _ _ => ⟨trivial,trivial⟩, ⟨trivial,trivial⟩⟩
  store := letI := m.toPodium.minusQ; whiteAdder m.A.op j.coat

end Iodine

namespace Icarus.Atlas.Pass

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {e : Bool} {c : Cabin}

variable (w : Pass x e c)

abbrev assay : Sight w where
  canvas j := {
    H := (x.vial e w.arm j).heart (x.weight j)
    see := x.check e w.arm j
    port := x.vessel e w.arm j
  }
  into := x.assay e w.arm

abbrev imageD (j : J) :
    Image (x := x.actor c j) (x.weight j) (x.dye c j) (w.assay.canvas j) where
  σ := Depot.washD w.assay j
  film := x.aroma e w.arm j
  seat _ := .refl _
  wash p :=
    (x.assay_wash e w.arm j p).symm.trans (Mor.aid_push _).symm
  passive f := (Mor.seq_aid _).trans
    (((x.scent e w.arm j).map_test (x.weight j) f).trans (Mor.aid_seq _).symm)

end Icarus.Atlas.Pass

namespace Yard

abbrev Hull.fixed (q : Hull) (X : q.NA) : q.N :=
  (q.U.bconst q.pos).op X

namespace Boat

open Filter Coat

variable (q : Boat) (w : Height)

abbrev soak (X : q.NA) :
    Wash ((q.A.eye w).eval X) (q.ev w (q.fixed X)) where
  toFun p := q.ship w (q.fixed X) fun _ => p
  monotone _ _ h := (q.ferry w).mono _ (.of_forall fun _ => h)
  map_top := (q.ferry w).top _
  map_bot := (q.ferry w).bot _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply p :=
    (tendsto_nhds_unique ((q.ferry w).size (q.fixed X) fun _ => p)
      tendsto_const_nhds).trans (one_mul _).symm

abbrev rinse {X Y : q.NA} (f : q.A.B.Arr X Y) :=
  q.rise w (q.fixed X) (q.fixed Y) (fun _ => f)

abbrev poolFilm (d : Medium q.A.B.A) :
    Coat.Film (q.A.eye w) d (q.E.socket w).H where
  v X := q.ev w (q.fixed X)
  wash := q.soak w
  sp := q.rinse w
  follows {X Y a} _ p :=
    ((q.ferry w).push (q.fixed X) (q.fixed Y) (fun _ => (q.A.eye w).map a) (fun _ => p)).ge
  add {X Y a a'} _ _ :=
    ((q.seesA w (q.fixed X) (q.fixed Y) (fun _ => a)).add
      (q.seesA w _ _ fun _ => a')).eq
  seq {X Y Z a a'} _ _ :=
    ((q.seesA w (q.fixed X) (q.fixed Y) (fun _ => a)).seq
      (q.seesA w _ (q.fixed Z) fun _ => a')).eq
  id X := (q.seesA_id w (q.fixed X)).eq

end Boat
end Yard

namespace Timbral

omit [Blend] in
lemma keel_ship (m : Actual B p) (c : Cabin) (w : Height) {X}
    (q : (RX.shields m.toPodium w).pred X) :
    ((keel m c).hold w).ship ((RX.cabinEmb m c).op X) (fun _ => q) =
      RX.ghost m c w q := by
  let := cabin_minusQ m c
  let := m.toPodium.minusQ
  apply ((RX.cabinCloud m c).op.spread w ((RX.cabinEmb m c).op X)).injective
  refine Eq.trans ?_ ((RX.cabinCloud m c).spread_turnCut w (X := RX.cabinEmb m c X.unop)
    (c.V.bsub (fun _ => m.A) w _ (fun _ => RX.unwind m.toPodium w q))).symm
  refine (((keel m c).hold w).spread_ship (X := (RX.cabinEmb m c).op X) (fun _ => q)).trans ?_
  have eq : m.A.op.spread w (m.emb.op X) q = RX.unlace _ _ q := Cloud.spread_eq ..
  exact (congrArg (fun z =>
    (c.V.bsub (fun _ => m.A) w ((RX.cabinEmb m c) X.unop)
      (fun _ => Sb.unop z)).op) eq :)

end Timbral

namespace Icarus.Atlas

open Filter Timbral

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {e : Bool} {c : Cabin}

/-- EP pass. -/
structure Slip (x : Atlas F B U V) (e : Bool) (c : Cabin) where
  z (j : J) : (x.band j).Ends c.J
  green : ∀ᶠ i in U.f, x.green i e (fun j => .ep (z j))

namespace Slip

variable (s : Slip x e c) (j : J)

abbrev pass : Pass x e c := ⟨fun j => .ep (s.z j), s.green⟩

abbrev boat := x.t.boat x.valid (x.band j) c (s.z j)

/-- End image, for any ink; in particular the white ink of
`Iodine.cameraA`. No jacket needed. -/
abbrev imageA (d : ink ((x.finish e).actor j)) :
    Image (x := (x.finish e).actor j) (x.weight j) d (s.pass.assay.canvas j) where
  σ := (Depot.steamA s.pass.assay j).spec
  film := (s.boat j).poolFilm (x.weight j) d
  seat _ := .refl _
  wash p := ((keel_ship x.m c _ p).trans (x.assay_steam e j s.z p).symm).trans
    (Mor.aid_push _).symm
  passive f := (Mor.seq_aid _).trans
    ((((s.boat j).ferry (x.weight j)).raw _ _ ((RX.cabinEmb x.m c).op.map f)).symm.trans
      (Mor.aid_seq _).symm)

end Slip
end Icarus.Atlas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
