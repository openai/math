module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct

/-!
# End shifts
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

namespace Service

variable {g' : FieldSetup F} {p : Nat.Primes} (Q : Service g' L p)

abbrev tail (b : U.Branch V) : U.Branch (Rush.stage V) :=
  b.trans (.left _ _)

abbrev rEnd (r : Q.RHitch R) (b : U.Branch V) (w : J → ℝ) :
    Shift (R.years I) (tail b) (Q.film.finalYears w) :=
  r.shift _ (fun _ => ()) (w ∘ Sigma.fst)

abbrev gEnd (h : Q.GHitch K G s) (b : U.Branch V)
    (m : J → s.Packet → TimeGroup K) (w : J → ℝ) :
    Shift (G.years I) (tail b) (Q.film.finalYears w) :=
  h.shift _ (m ∘ Sigma.fst) (w ∘ Sigma.fst)

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
