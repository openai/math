module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Stockade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Parcel

/-!
# Setting out

Horizontal comparison of docks. A specific carry in a given emitter;
tracking *it*, not just some choice of carry, is important for consumers
of the original formula on core seeds. Extend the carry to arbitrary
covers. `WakeLaw` is the seam asserting successful extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    (H : Flight z w b g)

variable {F : Face} {L : Layout S}

abbrev Flight.projector (F L) : Projector (z.lot F L) (w.lot F L) b :=
  ⟨H.helm.scope⟩

def Flight.Coast (r : S.Region) : Prop :=
  ∀ᶠ i in U.f, ∀ good, (H.helm.scope.foot i good).lens.Issues₂ r (fun _ => r)

structure Wake (A : Dock z F L) (B : Dock w F L) (η : Enh A.D B.D) where
  left : A.Open
  right : B.Open
  le : A.mode ≤ B.mode
  runs : ∃ r, A.scene.Runs A.mode B.price r (DMap.mk η)
  coast : H.Coast L.regionSeed
  admits : (H.projector F L).Admits
  carry : (admits.signal _).Carry ((A.screen.key A.mode).post η.h) (B.screen.key B.mode)

abbrev Dock.pier (A : Dock z F L) (B : Dock w F L) (η : Enh A.D B.D) : Hall.Pier :=
  ⟨_, _, η⟩

@[instance_reducible] def Bow.core (z : Bow x) (v : z.Y F L) (X : x.Bark) :
    (z.lot F L).core.V :=
  ⟨⟨v.w, v.width, X.1⟩, v.usage, v.has, X.2⟩

namespace Wake

variable {H} {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)

abbrev pier (_W : Wake H A B η) := A.pier B η

@[instance_reducible] def echo (v : z.Y F L) : w.Y F L :=
  let h := W.admits.grown (z.core v (Bark.unit x))
  ⟨v.w ∘ b.base, v.width, h.usage, h.width⟩

@[instance_reducible] def shove (v : z.Y F L) (T : x.Bark) :
    η.ob (A.cell v T.left) ≅ B.cell (W.echo v) (H.k.reach T).left :=
  W.carry.iso (z.core v T, 0)

def EnRoute (v : z.Y F L) {X X'} (c : Cover g X X')
    (i : η.ob (A.cell v X) ⟶ B.cell (W.echo v) X') : Prop :=
  ∀ (T : x.Bark) (f : x.Ws.arr T.left X), StoredHere L f →
    η.h.map (A.parcel v f) ≫ i =
      (W.shove v T).hom ≫ B.parcel (W.echo v) ((H.k.cover T).pass c f)

/-- Horizontal comparison at a cell. -/
def start (v : z.Y F L) {X X'} (c : Cover g X X') :
    η.ob (A.cell v X) ⟶ B.cell (W.echo v) X' :=
  Classical.epsilon (W.EnRoute v c)

@[instance_reducible] def bud (v : z.Y F L) (X : x.Spool) (X' : y.Spool)
    (p : Palm H.helm X.1 X'.1) :
    Bud H.helm (z.grain v X) (w.grain (W.echo v) X') :=
  repeated _ _ p rfl

/-- Issue an arrow across annual buds. -/
def Trades {X Y : x.Spool} {X' Y' : y.Spool}
    (p : Palm H.helm X.1 X'.1) (q : Palm H.helm Y.1 Y'.1)
    {v u : z.Y F L} (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩)
    (h : w.Arrow F L ⟨W.echo v, X'⟩ ⟨W.echo u, Y'⟩) : Prop :=
  (W.bud v X X' p).Trades (W.bud u Y Y' q) f.shoot h.shoot

structure Underway : Prop where
  iso (v) {X X'} (c : Cover g X X') : IsIso (W.start v c)
  core (v T) : W.start v (H.k.cover T) = (W.shove v T).hom
  passes {X X' Y Y'} (c : Cover g X X') (d : Cover g Y Y') {f : x.Ws.arr X Y} :
    StoredHere L f → StoredHere L (c.pass d f)
  parcel (v) {X X' Y Y'} (c : Cover g X X') (d : Cover g Y Y') {f : x.Ws.arr X Y} :
    StoredHere L f →
    η.h.map (A.parcel v f) ≫ W.start v d =
      W.start v c ≫ B.parcel (W.echo v) (c.pass d f)
  issues {X Y : x.Spool} {X' Y' : y.Spool}
    (p : Palm H.helm X.1 X'.1) (q : Palm H.helm Y.1 Y'.1)
    {v u : z.Y F L} (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) :
    ∃ h : w.Arrow F L ⟨W.echo v, X'⟩ ⟨W.echo u, Y'⟩, W.Trades p q f h
  trades {X X' Y Y'} {c : Cover g X X'} {d : Cover g Y Y'}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {v u : z.Y F L} {f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩}
    {h : w.Arrow F L ⟨W.echo v, X'⟩ ⟨W.echo u, Y'⟩} :
    H.Cert p c → H.Cert q d → W.Trades p q f h →
      η.h.map (A.send f) ≫ W.start u d = W.start v c ≫ B.send h

end Wake

/-- Horizontal start seam. -/
class WakeLaw : Prop where
  holds {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    [Db.Law] [S.Pulls] [U.CI] [V.CI]
    {x : Brine K S U} {y : Brine K S V}
    {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η) : W.Underway

namespace Wake
variable {H} {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)
    [WakeLaw] [Db.Law] [S.Pulls] [U.CI] [V.CI]
    {X Y : x.Spool} {X' Y' : y.Spool}

theorem underway : W.Underway := WakeLaw.holds _

theorem iso (v) (c : Cover g X X') : IsIso (W.start v c) := W.underway.iso v c

theorem core (v T) : W.start v (H.k.cover T) = (W.shove v T).hom := W.underway.core ..

include W in
theorem passes (c : Cover g X X') (d : Cover g Y Y') {f : x.Ws.arr X Y} :
    StoredHere L f → StoredHere L (c.pass d f) :=
  W.underway.passes c d

theorem parcel (v) (c : Cover g X X') (d : Cover g Y Y') {f : x.Ws.arr X Y} :
    StoredHere L f →
    η.h.map (A.parcel v f) ≫ W.start v d =
      W.start v c ≫ B.parcel (W.echo v) (c.pass d f) :=
  W.underway.parcel v c d

theorem issues
    (X' Y' : y.Spool) (p : Palm H.helm X.1 X'.1) (q : Palm H.helm Y.1 Y'.1)
    {v u : z.Y F L} (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) :
    ∃ h : w.Arrow F L ⟨W.echo v, X'⟩ ⟨W.echo u, Y'⟩, W.Trades p q f h :=
  W.underway.issues p q f

theorem trades {c : Cover g X X'} {d : Cover g Y Y'}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {v u : z.Y F L} {f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩}
    {h : w.Arrow F L ⟨W.echo v, X'⟩ ⟨W.echo u, Y'⟩} :
    H.Cert p c → H.Cert q d → W.Trades p q f h →
      η.h.map (A.send f) ≫ W.start u d = W.start v c ≫ B.send h :=
  W.underway.trades

end Wake
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
