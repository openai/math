module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Rose
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Root
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Drip
public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyLatch

/-!
# JD keeper mask for an appointed pair

A row at the header, and detector on every tester packet. Desired for
both sides of a year specialization: mask preservation.
The detector need not be related to that of the next tester. Instead we
ask it to read explicitly on every shot.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace



set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply PIT Emission Cache Cuisine Tide Stereo
open Podium Galley DG _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]


variable (a) (t : Twin)

abbrev jointDock := a.dock t.face (joint r)

abbrev JointTest :=
  (Stand.test (a.years (joint r)) a.U t.face a.recd).Packet

abbrev JointCell := a.bow.Cell t.face (joint r)

abbrev JointWord := a.bow.Y t.face (joint r)

abbrev mark : LotBatch a := (a.stamp t.fx).batch.mul (a.stamp t.fy).batch

variable {a t}

abbrev header (v : JointWord a t) : JointCell a t := ⟨v, tUnit _⟩

abbrev price (p : JointTest a t) (v : JointCell a t) : Qty :=
  v.y.width + p.val.tag.width

abbrev box (p : JointTest a t) (v : JointCell a t) : LotBatch a :=
  ((mark a t).mul (a.bow.grain v.y v.X).box).mul p.val.box

abbrev tape (p : JointTest a t) {v w : JointCell a t}
    (f : a.bow.Arrow _ _ v w) : Tape a.bow.M (box p v) (box p w) :=
  (f.shoot.tape.wl (mark a t)).wr p.val.box

abbrev cell (v : JointCell a t) : (jointDock a t).D.Obj :=
  (jointDock a t).cell v.y v.X

structure Sensor (p : JointTest a t) where
  lens : Enh (jointDock a t).D a.br.C
  spot (v : JointCell a t) : Brine.Spot (value (box p v)) (lens.ob (cell v))

structure Keeper (M : Type) (v : JointWord a t) where
  tgt : (jointDock a t).D.Obj
  cash : M → (cell (header v) ⟶ tgt)
  tap : M → (tgt ⟶ tgt)
  sensor (p : JointTest a t) : Sensor p

variable {v : JointWord a t}

abbrev Keeper.row (k : Keeper M v) : Row M (jointDock a t).D.Obj :=
  ⟨cell (header v), k.tgt, k.cash⟩

variable [Db.Law]

structure Sensor.Good {p : JointTest a t} (s : Sensor p) : Prop where
  bounded {z} : z ∈ (Lab.orthant t.face).tube →
    ((jointDock a t).price z).MapBounded a.br.metal.price s.lens.h
  clear (v : JointCell a t) : t.face.White (price p v) → (s.spot v).Clear
  arrow {v w : JointCell a t} (f : a.bow.Arrow _ _ v w) :
    t.face.White (price p v) → t.face.White (price p w) →
    (s.spot v).Seen (s.spot w) (s.lens.h.map ((jointDock a t).send f)) (tape p f).fire

structure Keeper.Pays (k : Keeper M v) (ρ : Jacquard a M) (Ω : M)
    (p : JointTest a t) : Prop where
  rich : Cache.Rich Ω a.br.metal (k.row.map (k.sensor p).lens.h)
  pays {R : Row M a.br.C.Obj} {B : LotBatch a} {A : a.br.C.Obj}
      {s : Brine.Spot (value B) A}
      {u : R.src ⟶ A} {b : LotBatch a} {f : Tape a.bow.M B b}
      (h : Latch a.bow.M b (box p (header v))) (g : A ⟶ _) :
    Rose ρ Ω (price p (header v)) R s u f →
    grades b = grades (box p (header v)) →
    weight a.bow.M b = weight a.bow.M (box p (header v)) →
    h.Inverts a.U →
    s.Seen ((k.sensor p).spot (header v)) g (f.seq h.hom).fire →
    R.Visa (k.row.map (k.sensor p).lens.h) (u ≫ g)

structure Keeper.Valid (k : Keeper M v) (σ : Strait t) (ρ : Jacquard a M) (Ω : M) :
    Prop where
  good (p : JointTest a t) : (k.sensor p).Good
  pays (p : JointTest a t) : σ.Wide (price p (header v)) → k.Pays ρ Ω p
  taps : Pelican.Taps Ω k.row k.tap

class KeeperLaw : Prop where
  issue {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [Db.Law]
      {S : Store} {r : S.Routes} [S.Pulls]
      {a o : Room K r} [a.U.CI] [o.U.CI] {M : Type} [GeneralizedBooleanAlgebra M]
      {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
      {s : ℕ → ℕ} {x y : Panel} {d : ℕ} {σ : Strait (x.twin y)}
      {ρ : Jacquard a M} {τ : Jacquard o M} {u : Arc e g}
      (W : u.Awake (x.twin y).face (joint r))
      (v : JointWord a (x.twin y)) (Ω : M) :
    e.Beside s d x y →
    Ticket e σ ρ τ →
    ∃ (k : Keeper M v) (l : Keeper (t := x.twin y) M (W.echo v)),
      k.Valid σ ρ Ω ∧ l.Valid σ τ Ω ∧
      (k.row.map (e.pass (x.twin y).face (joint r)).h).Visa l.row (W.start v (.unit g))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
