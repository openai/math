module

public import OAI.NumberTheory.Langlands.MotionPolicy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore

/-!
# World syntax: physical installation

Low syntax independent of certification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] [HaveSun]

namespace Recording
open WireSys Cyc

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
variable {L : T.Lock} {d : Donor T.K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {V : TFun B.R.N (FB C)}
variable {s : Still T.D.sub.sys V} {f : Cantata d V}
variable {r : Recording L (V.seq (genT C)).wireSys d.p}

/-- A recording with the `Plays` formulae made definitional. -/
abbrev Plays.remaster (h : r.Plays s f) : Recording L (V.seq (genT C)).wireSys d.p where
  F := d.F
  pos := h.F ▸ r.pos
  still := s.comp L.unarySub.incl
  swing z := (f.view z).comp (window h.good)
  duo := r.duo
  sample k {X} x := by simpa only [h.F, h.still, h.swing] using r.sample k x
  quiet {X} x := by simpa only [h.still] using r.quiet x
  loud {X} x := by simpa only [h.swing] using r.loud x

end
end Recording

variable {g : Config F}
variable [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

/-- Extend an arithmetic installation by tower ingredients. -/
structure Athena (g : Config F) extends Atrium g.setup where
  T : Tower B
  [pic : HasPicard T.K]
  [strategy : LevelPolicy T.K]
  [laws : T.ProductLaws]

attribute [instance] Athena.pic Athena.strategy Athena.laws

namespace Athena

variable (W : Athena g)

/-- `bandstand W.T W.f g S` (with transparent `staff`). -/
abbrev pit (S : Finset Nat.Primes) : Pit g.setup (W.T.levelLock S) W.R :=
  { bandstand W.T W.f g S with staff := W.f.rep, ban := S }

variable (d : Donor W.T.K)

abbrev scope (h : d.p ∉ g.S₀) := g.scope W.P d h

abbrev geo := W.f.sky.fiber d.eval
abbrev choir := W.f.choir d.eval

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]

/-- Fields that don't depend on a Landing, expressed with abstract target
functor to make transport around its comparison isomorphism simple. -/
structure Welcome (cast : TFun W.B.R.N (FB C)) where
  mixer : Mixer d.p C
  still : Still W.T.D.sub.sys cast
  cantata : Cantata d cast
  raw (S : Finset Nat.Primes) (hs : d.p ∉ S) :
    Recording (W.T.levelLock S) (cast.seq (genT C)).wireSys d.p
  runs (S : Finset Nat.Primes) (hs : d.p ∉ S) :
    (raw S hs).Plays still cantata

namespace Welcome

variable {W d} {cast : TFun W.B.R.N (FB C)} (w : W.Welcome d cast)

variable (v : Vocal (W.f.rep.seq cast.core) (W.geo d))

abbrev mic (h : d.p ∉ g.S₀) (S : Finset Nat.Primes) (hs : d.p ∉ S) :
    (W.pit S).Mic where
  p := d.p
  scope := W.scope d h
  C := C
  g := cast
  tuner := W.f.tuner
  geo := W.geo d
  choir := W.choir d
  vocal := v
  r := (w.runs S hs).remaster

lemma plays (h : d.p ∉ g.S₀) (S : Finset Nat.Primes) (hs : d.p ∉ S) :
    (w.mic v h S hs).r.Plays w.still w.cantata where
  good := (w.runs S hs).good
  F := rfl
  still := rfl
  swing _ := rfl

end Welcome
end Athena

/-- World core: equipped with actual guests agreeing with the physical setup. -/
structure Pallas (g : Config F) extends Athena g where
  welcome (d : Donor T.K) (h : d.p ∉ g.S₀) :
    toAthena.Welcome d (venue d.p d.eval).cast

namespace Pallas

variable (W : Pallas g)

section
variable (d : Donor W.T.K)

/- The following may be defined even at bad primes. Keep the locality
proof argument for coinciding index convention with other fields. -/
abbrev act (_h : d.p ∉ g.S₀) := W.toAtrium.act d.p d.eval

/-- `(W.act d h).outpost` (with transparent projections). -/
abbrev o (_h : d.p ∉ g.S₀) := W.toAtrium.o d.p d.eval

abbrev singer (_h : d.p ∉ g.S₀) := W.toAtrium.singer d.p d.eval

variable (h : d.p ∉ g.S₀)

abbrev still := (W.welcome d h).still
abbrev cantata := (W.welcome d h).cantata
abbrev mixer := (W.welcome d h).mixer

abbrev mic := (W.welcome d h).mic (W.vocal d.p d.eval) h

lemma plays (S : Finset Nat.Primes) (hs : d.p ∉ S) :
    (W.mic d h S hs).r.Plays (W.still d h) (W.cantata d h) :=
  (W.welcome d h).plays (W.vocal d.p d.eval) h S hs

end

/-- Our chosen predicate of good outposts for the Camp. -/
inductive good : (o : Outpost W.bg) → g.setup.Scope o.p → Prop
| mk (d : Donor W.T.K) (h : d.p ∉ g.S₀) : good (W.o d h) (W.scope d h)

inductive Box (S : Finset Nat.Primes) : (W.pit S).Mic → Prop
| mk (d : Donor W.T.K) (h : d.p ∉ g.S₀) (hs : d.p ∉ S) : Box S (W.mic d h S hs)

def box (S : Finset Nat.Primes) : Set (W.pit S).Mic := W.Box S

lemma has (d : Donor W.T.K) (h : d.p ∉ g.S₀)
    (S : Finset Nat.Primes) (hs : d.p ∉ S) :
    W.mic d h S hs ∈ W.box S :=
  Box.mk d h hs

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
