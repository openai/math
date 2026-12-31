module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EN.EraseDefs

/-!
# A probe with two shift registers

Positive heats on the catalyst, then the two shifts; negative heat
on noise. Finish by erasing all but the message register.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

/-- Register layout. -/
structure Loom (K : LabelKit) where
  A : Lab K -- catalyst
  N : Lab K -- noise
  M : Lab K -- message
  U : Lab K -- first shift
  V : Lab K -- second shift

namespace Loom

variable {K : LabelKit} (L : Loom K)

abbrev extra := L.U.prod L.V
abbrev msg := L.M.prod L.extra
abbrev reg := (L.A.prod L.N).prod L.msg

def a : Piece L.reg L.A := (.comp (.fst ..) (.fst ..))
def n : Piece L.reg L.N := (.comp (.snd ..) (.fst ..))
def m : Piece L.reg L.M := (.comp (.fst ..) (.snd ..))
def u : Piece L.reg L.U := (.comp (.fst ..) (.comp (.snd ..) (.snd ..)))
def v : Piece L.reg L.V := (.comp (.snd ..) (.comp (.snd ..) (.snd ..)))

variable {G : Geo K}

def finish (x : State G L.reg) : State G L.M :=
  erase (push L.m.coord x)

inductive Step where
  | cat | one | two | wash

def step : Step → ℝ → State G L.reg → State G L.reg
  | .cat, t, x => heat L.a x t
  | .one, t, x => heat L.u x t
  | .two, t, x => heat L.v x t
  | .wash, t, x => warm (heat L.n.compl x t) (-t)

def run : List Step → ℝ → State G L.reg → State G L.M
  | [], _, x => L.finish x
  | s :: ss, t, x => run ss t (L.step s t x)

abbrev all : List Step := [.cat, .one, .two, .wash]

/-- Full readout at duration `T`. -/
def read (T : ℝ) : State G L.reg → State G L.M := L.run all T

end Loom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
