module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Line
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt

/-!
# Receipt hypotheses at a horizontal lag leg
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {P : Nat.Primes}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Line

variable {D : Depot L} {G : GGov g L}
variable (r : Line s U V) (d : Donor K)
variable {Q : Service g.setup L P}
variable (h : Q.GHitch K G s) (a : Q.film.Tariff D)

abbrev T (l : g.setup.Scope P) (p : Spark g) (j : J) :=
  g.plainLag l (r.k j ∘ s.pack) p.colors

abbrev motion (j : J) :=
  d.frobs (r.k j)

abbrev move :=
  Q.gEnd h r.leg (r.motion d) r.W

abbrev charge (p : Spark g) (i : G.Pad U) :=
  a.collect p.face p.face (r.T Q.scope p) r.W (r.move d h) i

end Line

variable {D : Depot L} {G : GGov g L}
variable {Q : Service g.setup L P}
variable (d : Donor K) (h : Q.GHitch K G s) (a : Q.film.Tariff D)

structure Stove : Prop where
  receipt {I J : Type} {U : UFrame I} {V : UFrame J}
      {r : Line s U V} {c : I → Multiplier} {p : Spark g} {i : G.Pad U} :
    r.Realizes c → p.Short → G.GApt (p.ramp I) i →
    a.Receipt (G.coupon I) Q.dials g.dimensions p.face p.face (r.T Q.scope p) r.W
      (r.move d h) i 1
  agrees {I J : Type} {U : UFrame I} {V : UFrame J}
      {r : Line s U V} {c : I → Multiplier} {p : Spark g} {i : G.Pad U} :
    Q.Trial d h a → r.Realizes c → p.Short → G.GApt (p.ramp I) i →
    (Q.tips d h a).read c p i = r.charge d h a p i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
