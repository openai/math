module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.IntegralDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Retention
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Contest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace

variable {W : Coh} {G : Type} [MeasurableSpace G]

structure Root (W : Coh) (G : Type) [MeasurableSpace G] where
  A : W.C.Ob
  Z : Label (gen A * gen A).End G

structure Shore (o : Root W G) where
  B : W.C.Ob
  U : Label (gen o.A * gen B).End G

structure Duel (o : Root W G) where
  l : Shore o
  r : Shore o
  V : Label (gen l.B * gen r.B).End G

variable {o : Root W G}

def Root.initial (o : Root W G) : Duel o :=
  ⟨⟨o.A, o.Z⟩, ⟨o.A, o.Z⟩, o.Z⟩

/-- Invariant cut on an anchor. -/
structure Shore.Inv (s : Shore o) (x : W.G.Cut) : Prop where
  reg : W.Reg s.B x
  stable : s.U.Stable ((gen o.A).full * x)

variable [Group G]

structure Root.Valid (o : Root W G) : Prop where
  neutral : W.Neutral o.A
  pos : 0 < W.r o.A
  integral : o.Z.IntegralOn (o.A * o.A)
  cocycle : o.Z.IsCocycle

structure Shore.Valid (s : Shore o) : Prop where
  root : o.Valid
  bundle : W.Bundle s.B
  integral : s.U.IntegralOn (o.A * s.B)
  triangle : o.Z.Triangle s.U s.U

structure Duel.Valid (d : Duel o) : Prop where
  left : d.l.Valid
  right : d.r.Valid
  integral : d.V.IntegralOn (d.l.B * d.r.B)
  triangle : d.l.U.Triangle d.V d.r.U

lemma Root.Valid.initial (h : o.Valid) : o.initial.Valid :=
  have m : o.initial.l.Valid := ⟨h, h.neutral.bundle, h.integral, h.cocycle⟩
  ⟨m, m, h.integral, h.cocycle⟩

def Root.game (o : Root W G) : Contest G (Duel o) where
  Valid := Duel.Valid
  left d := W.slope d.l.B
  right d := W.slope d.r.B
  law d := ⟨d.V.law, inferInstance⟩
  part d E := cellLaw (d.l.B * d.r.B) ⊥ (d.V.cut E)

structure Duel.Base [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G] (d : Duel o) : Prop
    extends d.Valid where
  slopeL : W.slope d.l.B = 1
  slopeR : W.slope d.r.B = 1
  max : o.game.MaxLaw (o.game.prob d)

def Root.Solved (o : Root W G) : Prop :=
  ∃ U : Label (gen o.A).End G, U.IntegralOn o.A ∧ o.Z.Splits U

def Shore.pad (s : Shore o) (P : W.C.Ob) : Shore o :=
  ⟨P * s.B, (s.U.insertFactor (gen P)).rehost _⟩

def Duel.padLeft (d : Duel o) (P : W.C.Ob) : Duel o :=
  ⟨d.l.pad P, d.r, (d.V.tensorLeft (gen P)).rehost _⟩

def Duel.padRight (d : Duel o) (Q : W.C.Ob) : Duel o :=
  ⟨d.l, d.r.pad Q, (d.V.insertFactor (gen Q)).rehost _⟩

/-- Expand both shores, first right then left. -/
def Duel.pad (d : Duel o) (P Q : W.C.Ob) : Duel o :=
  (d.padRight Q).padLeft P

end OAI.NumberTheory.BSD.RADCOM.Split
