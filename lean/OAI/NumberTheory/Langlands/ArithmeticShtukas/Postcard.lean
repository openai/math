module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sortie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Prospect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit

/-!
# A postcard from flight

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

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i : G.Pad U} {j j' : R.Pad V}

variable {u : Traffic R G s} {b : U.Branch V} {C : Camp M v}

open Traffic

open scoped MotionKit
variable {Ξ : Galaxy g K} {o : Payroll D R Ξ} {m : H → Ξ.Table}

namespace Camp

structure Arrival (C : Camp M v) (R : RGov g K L) (S : Finset Nat.Primes)
    (b : U.Branch V) (t : Tempo V) (p : Spark g) (x : Lander g K s H) (j : R.Pad V)
    : Prop where
  secure : C.Secure
  banner : C.Banner R t p.slot (M.flag p x.lag) j
  touch : C.Touch R S b t p x x.lag j

def Postcard (C : Camp M v) (o : Payroll D R Ξ) (u : Traffic R G s) (S : Finset Nat.Primes)
    (b : U.Branch V) (t : Tempo V) (p : Spark g) (i : G.Pad U)
    (c : H → Multiplier) (m : H → Ξ.Table) (x : Lander g K s H)
    (z : (G.hub D p.face i).C.Obj) : Prop :=
  ∃ j, C.Arrival R S b t p x j ∧ o.Prospect M v c m t (M.flag p x.lag) j
    ((C.arc u D b p i x x.lag j).h.obj z)

lemma arrival [MotionKit] (w : R.Daytrip D q) (h : C.Secure)
    (hp : p.Short) (ci : X.CI) (ht : (M.beat t).Steady)
    (opens : C.OpenTo x.lag) (flight : g.Flight S s b (M.jet x) C.land) :
    ∃ j, C.Arrival R S b t p x j := by
  obtain ⟨j, hj⟩ := h.flag opens w ci hp ht
  exact ⟨j, h, hj, h.touch flight hj.toHere⟩

end Camp


namespace Traffic

structure Outing (u : Traffic R G s) (o : Payroll D R Ξ) (q : Fuel)
    (S : Finset Nat.Primes) : Prop where
  transit : u.Transit D q S
  day : R.Daytrip D q
  fair : o.Fair
  horizontal : o.Horizontal

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
