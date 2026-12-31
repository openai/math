module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Stove

/-!
# Lag-pair comparison goal

It suffices to solve one payout comparison for each pair of
compatible horizontal trajectories, to get the horizontal step
criterion. Both lines realize the same multiplier.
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

variable {D : Depot L} {G : GGov g L}
variable {Q : Service g.setup L P}
variable (d : Donor K) (h : Q.GHitch K G s) (a : Q.film.Tariff D)

/-- Required equality for a lag pair. -/
def Mirrors : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    (t : Twin s U V) {p : Spark g} {i : G.Pad U},
    t.Good → p.Short → G.GApt (p.ramp I) i →
    (t.line false).charge d h a p i = (t.line true).charge d h a p i

variable {d h a}

theorem Mirrors.step (hM : Mirrors d h a) : Q.Step d h a := by
  intro I U c p i hp hi y e
  let b := Lags.pairSchedule U e
  let t : Twin s U _ := {
    y := y
    b := b
    k := fun | false => Lags.pairLeft e | true => Lags.pairRight e
    c := c }
  have ht : t.Good := {
    fresh := by
      intro w; cases w
      · exact Lags.pairSchedule_fresh_left U e
      · exact Lags.pairSchedule_fresh_right U e
    agree j := (e j.1).agree j.2
    farther i := fun _ h => (e i).farther h }
  exact hM t ht hp hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
