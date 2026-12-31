module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.TickProxy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Gust
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.WhirlRate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.WhirlPull

/-!
# Salary after acceleration and a gust
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Traffic

variable {u : Traffic R G s} {q : Fuel}
variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}
    {δ : g.d.Leg → ℝ} {c : LongPlan g K J}

variable {p : Spark g} {i : G.Pad U} {j : G.Pad V}
open _root_.CategoryTheory

namespace Express

variable [Theme.GrowLaw] (w : u.Express D q S)
    (hp : p.Short)
include w hp

variable [CableKit] [Price.InitialAPI] [Lab.BookLaw]
    (ci : U.CI) (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j)
    {a : Tips D G} (r : a.Resilient)
include ci hi hj r

lemma fast_spin {m : I → J → s.Packet → TimeGroup K} {z : I → s.Packet → TimeGroup K}
    (gust : g.Gust s U V m z)
    {x y} (f : u.Faster D p i j x y) (c : I → Multiplier) :
    Tendsto (fun n => (u.whirl D p j (m n)).pull (a.read (fun _ => c n) p j) (y n)) U.f
      (𝓝 ((u.whirl D p i z).pull (a.read c p i) x)) := by
  have dr := w.ticker_drum hp ci hj
  rw [← w.whirl_pull hp hi dr.apt (b := podium U V)
    (ticker_roll (location hp hi s).valid (location hp hj s).valid)
    gust.weave gust.flat gust.near r c]
  have e := w.whirl_rate
    (w.parade (f := (ticker U j.tempo).f) ci Function.bijective_id)
    dr gust.flat gust.row_weave hp r (c ∘ Sigma.fst) f
  exact e

end Express
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
