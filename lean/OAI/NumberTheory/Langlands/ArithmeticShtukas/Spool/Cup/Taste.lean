module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Sip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Slosh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Feed

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open ArithmeticIntersections

variable {B : Base} {E : GField}
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

def Flows (c : Cup G) (m : PrimeMotion B.P G) (k : KernelSource B.R G) (E : GField) : Prop :=
  ∀ {w : ℝ} (_hw : c.poured.mass ≤ w) {f} (_sip : c.Sip w f) {b a} {i : Cell E},
    c.Solid m b a i →
    crosses (posts B) id k w c.poured f b a i (c.due a i)

theorem due_pos {G : Type} [TopologicalSpace G] (c : Cup G) (a) (i : Cell E) : 0 < c.due a i :=
  mul_pos (mul_pos a.scale_pos c.pos) (deltaPrime_positive _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
