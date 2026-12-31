module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Festival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slope
public import OAI.NumberTheory.Langlands.Earnings

/-!
# Paired salary at each passage island

The two stops are at the same width and use the same dial.
Take a Chief at the island, agreeing with the given legend on
the visible face. His prices deliver the same bounty as each
salary photo by construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slope

open _root_.Filter LatticeModifications FieldSetup Supply Wall ArcRY Alps Cyc

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {g : Config F} {p : Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {k : Stage g.d.N} {y : k.Packet}
variable (l : g.setup.Scope p) (X : Spark g) (x : Passage p y U V)

open _root_.CategoryTheory DG
open scoped Ac
open Rush Place Emission Author AG Lab Venue Lander Mitten

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {G : Foundry B g.setup}
variable {m : Actual B p} {t : Timbral m} {s : G.Shop}
variable {H : Fleet B.rates p}
variable {l X x} {floor : ℕ} {r : Sash g l floor}
variable {w : m.Warranty s l H} {o : w.tape.Slot H} {v : t.Valid} {c : Census}


omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma tint {S : FieldSetup F} {l : S.Scope p} (r : Province l) {y : ℕ → S.QuakeShape}
    (T : Terrain l y) {f : Face} {k : ℕ} (s : f.slots = {k}) u :
    (r.legend y k).paint T f u = T.sched.paint f u := by
  change T.sched.paint f (f.focus k u) = _
  refine congrArg (T.sched.paint f) (funext fun i => ?_)
  have hi : i.val.1 ∈ f.slots := Finset.mem_image_of_mem _ i.property
  rw [s] at hi
  rw [Face.focus_apply, ite_eq_left (Finset.mem_singleton.mp hi)]

structure Permit (w : m.Warranty s l H) (v : t.Valid) (c : Census) (r : Sash g l floor)
    (o : w.tape.Slot H) : Prop where
  hires : r.Hired c
  serves : o.Serves (c.emblem l)
  market : Market w v (c.emblem l) (fun _ => g.slot l)
  fuse : Crown.Fuse
  good : ¬ p.val ∣ g.setup.n

variable {j : J}

def program (o : w.tape.Slot H) (h : 1 ≤ (point l X x j).W)
    (b : Chief t G (point l X x j) (r.legend X.slot)) :
    Show t w r.A (dial l X) (point l X x j) (r.legend X.slot) where
  chief := b
  note := tone o X.face h
  price := r.price X.face (coat l X)

namespace Permit
variable [Bunker.EstateAPI l.ground]
variable (u : Permit w v c r o)
variable (sh : X.Short) (val : x.Valid) (fine : x.Fine j)
include u sh fine

lemma mild : (point l X x j).Mild (c.emblem l) (r.legend X.slot) X.face :=
  Slope.mild u.fuse u.good u.hires.accepted sh fine

lemma active (e) : (r.desk ((point l X x j).T e) X.slot X.face).Active
    (c.emblem l) ((point l X x j).T e) X.slot :=
  u.hires.active (holds fine e) ((u.mild sh fine).fits e)

include val in
lemma season : ∃ h, ∃ b : Chief t G (point l X x j) (r.legend X.slot),
    (program o h b).Season v := by
  have span := (alpine (l := l) sh val).open'.span j fine
  have islet : Islet (point l X x j) X.face := (alpine (l := l) sh val).open'.islet fine
  have act := u.active sh fine false
  obtain ⟨b,a⟩ := u.market (point l X x j) (r.legend X.slot) (by simp) act.honest.mix
  refine ⟨span.wide,b,span,islet,fun _ hr => ?_,chimes o _ _⟩
  exact ⟨⟨hr.healthy,act.tiler hr.ok,tint r.P (point l X x j).v.base (slots X),
    fun e => tint r.P ((point l X x j).T e) (slots X)⟩, slots X,
    span.wide,islet,a (slots X) islet (u.mild sh fine)⟩

lemma issue (h : 1 ≤ (point l X x j).W) (e) :
    (r.photo (endcap o X.face h e) X.slot X.face).Issued (c.emblem l) := by
  have hold := holds (l := l) (X := X) (r := r) fine e
  exact u.hires.issue u.serves h (u.serves.evergreen.spots hold.nonempty
    (by rfl) ((u.mild sh fine).fits e)) hold

open WTProgram
variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]

include val
variable [DayLaw] [CastLaw] [CanvasLaw]

lemma festive (st : State r.A (dial l X) () (g.clock.totalDim / 2) 0)
    (z : g.HolderClass l) :
    Festive w v st z (r.honor z .direct o) (r.legend X.slot) (point l X x j) := by
  obtain ⟨h,b,g⟩ := u.season sh val fine
  have issued := u.issue sh fine h
  exact ⟨_,g,
    fun e => (issued e).age.prod.valid.bench .direct,
    fun e => (issued e).pays .direct,
    fun e => r.honor_fee z .direct o _ (slots X) _ h⟩

end Permit

open Custodian Mirror Teller
variable [BareLaw] [RefrainLaw] [OfficeLaw] [BookLaw] [DayLaw] [SealLaw] [DepositLaw]
variable [Price.InitialAPI] [Period.TillKit] [CastLaw] [CanvasLaw]
variable [CrossingLaw] [EchoLaw] [SundayKit]
variable [Bunker.EstateAPI l.ground]
variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
variable [WTBasicAPI (l.roster Unit)]

theorem Permit.gateway
    {d : t.DayRights s l (fun _ => g.slot l) H}
    {M : Model t d.mood.polished s l (fun _ => g.slot l)} {o}
    (u : Permit d.mood d.amber.valid c r o)
    (mt : mainTempo.Valid)
    (h : ∀ f : Face, (∃ j, f.slots = {j}) → Suite d M f)
    (z : g.HolderClass l) :
    Gateway g M (r.honor z .direct o) := by
  intro X sh I J U V k y x val
  have slope := alpine (l := l) sh val
  exact (h _ slope.unary).winter mt (ci val) slope <|
    val.fine.mono fun _ fine =>
      u.festive sh val fine
        (WTBasicAPI.state _ u.hires.ready _ (valid sh) ..) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slope
