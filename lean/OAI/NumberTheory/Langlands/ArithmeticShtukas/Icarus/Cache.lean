module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hem
public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Adders
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hoist

/-!
# Cache of annual credentials

Low Era ABI throughout works over (x,k,n,T) and `z : Cache k n T`, extending the
Depot of annual seller data with garment conditions. No activation assumed at
the level of honor/tray recognition; only Era papers from Armor sleeves will be
needed there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply

lemma white_still {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {x : Costume E S} {r : S.Record} {T : Tray} (j : x.Jacket r T) :
    Still x (Yard.whiteInk j.coat).toMedium where
  map _ := trivial
  join _ _ := ⟨trivial,trivial⟩
  one := ⟨trivial,trivial⟩

namespace Atlas

open Place Display Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}

abbrev secondTray (x : Atlas F B U V) (T : I → Tray) (j : J) :=
  T (x.b.base j)

/-- D jackets will always be the canonical `Garbed.jacket`.
Endpoint jackets are likewise canonical. -/
structure Cache (k : x.Voyages) (n : x.Fleet) (T : I → Tray)
    extends Depot k n T where
  garbD (c j) : (x.actor c j).Garbed (n c j) (x.secondTray T j)
  caps_eq (c j) : caps c j = (garbD c j).jacket
  garbA (e j) : ((x.finish e).actor j).Garbed (x.pages e j) (x.secondTray T j)
  trayA (e j) : (x.pages e j).tray = x.secondTray T j
  helix (e) : (k e).Valid

namespace Cache
variable (z : Cache k n T)

abbrev original {i} (hi : z.good i) : Depot.Origin x i (T i) where
  jacket := (z.fuel i hi).coat
  pen := Yard.whiteInk _
  still := white_still _
  store := {
    sum := fun _ X => biproData X
    incl := fun _ _ _ => trivial
    proj := fun _ _ _ => trivial }

abbrev white {x : Atlas F B U V} {e : Bool} {j} {r : Tray}
    (h : ((x.finish e).actor j).Garbed (x.pages e j) r) :
    Camera ((x.finish e).actor j) (x.pages e j) r where
  jacket := h.jacket
  pen := Yard.whiteInk _
  still := white_still _
  store := letI := x.m.toPodium.minusQ; Yard.whiteAdder x.m.A.op _

abbrev morning (e j) := white (z.garbA e j)

abbrev rack (e) : CoatRack (x.finish e) (x.secondTray T) :=
  fun j => (z.morning e j).jacket

abbrev daylight {c : Cabin} {j} {r : Tray}
    (cap : (x.actor c j).Jacket (n c j) r) :
    Camera (x.actor c j) (n c j) r where
  jacket := cap
  pen := x.t.ink x.valid x.s (x.host c j) (x.weight j) cap
  still := z.still c j
  store := x.t.adder x.valid x.s (x.host c j) (x.weight j) cap

abbrev noon (c j) := z.daylight (z.caps c j)

include z

lemma garbedDA {c : Cabin} {j} {r : Tray} (h : r = x.secondTray T j) :
    (x.actor c j).Garbed (n c j) r ∧
    ∀ e, ((x.finish e).actor j).Garbed (x.pages e j) r := by
  subst r
  exact ⟨z.garbD _ _, fun _ => z.garbA _ _⟩

lemma raw (c) : (x.rise c).RawD x.s (n c) :=
  fun j => (z.garbedDA (z.tray c j)).1

end Cache

abbrev finalPages (x : Atlas F B U V) (c : Cabin) (e : Bool) : (x.rise c).Pages x.m :=
  fun w => x.pages e w.1

namespace Cache
variable (z : Cache k n T)

include z in
lemma ep (c e) : (x.rise c).RawEp x.s x.polished (n c) (x.finalPages c e) :=
  fun j _ => (z.garbedDA (c := c) (z.tray c j)).2 e

abbrev rawCam (c j) := z.daylight ((z.raw c).jD j)
abbrev rawEnd (c e j) := white ((z.garbedDA (c := c) (z.tray c j)).2 e)

/-- To show a property of both raw cameras, can work on the noon and morning ones.
Definitional: rawCam.dye exactly canonical JD/Paper/adder of Vase at bare season;
rawEnd.jacket exactly `(z.ep c e).jA j i` for every cabin year i and whiteAdder.
-/
lemma midday {c e j}
    (P : ∀ r, Camera (x.actor c j) (n c j) r →
      Camera ((x.finish e).actor j) (x.pages e j) r → Prop)
    (h : P _ (z.noon c j) (z.morning e j)) :
    P _ (z.rawCam c j) (z.rawEnd c e j) := by
  suffices ∀ r (eq : r = x.secondTray T j), P r
      (z.daylight (z.garbedDA (c := c) eq).1.jacket)
      (white ((z.garbedDA (c := c) eq).2 e)) from
    this _ (z.tray c j)
  rintro r rfl
  rw [← z.caps_eq]
  exact h

end Cache
end Atlas

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}

/-- Annual Mask and Sign lemmas normalized, needed at both new stations.
-/
structure OneSigns (a : Camera x r T)
    {g h : Grade} (n : ParcelNote x r T (pearl K g) (pearl K h))
    {l : Lapel K} (w : l.Wear x) : Prop where
  peg : Masks a.jacket a.ink (w.atOne g) (w.atOne g)
    (w.wrapOne n.first) (w.wrapOne n.firstLift)
  num : Masks a.jacket a.ink (w.atOne g) (w.atOne h)
    (w.wrapOne n.second) (w.wrapOne n.secondLift)
  knot {v : x.View} {c : Canvas K} {i : Image v a.ink c} {m} :
    a.Sign i n m →
    icon c (a.snap i (w.atOne g) _ (w.wrapOne n.firstLift))
      (a.snap i (w.atOne g) (w.atOne h) (w.wrapOne n.secondLift)) = m.knot l

end

class HemKit : Prop where
  one {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
      {x : Costume E S} {r : S.Record} {T : Tray}
      (a : Camera x r T)
      {g h : Grade} {n : ParcelNote x r T (pearl K g) (pearl K h)}
      (s : n.Sound a.jacket a.ink) {l : Lapel K} (w : l.Wear x) : OneSigns a n w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
