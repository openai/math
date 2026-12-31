module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.ReceiptExpand

/-!
# Regular bill mobility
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

namespace Service

variable {P : Nat.Primes} {Q : Service g.setup L P} {a : Q.film.Tariff D}
variable {x : Ramp g.clock I} {A : Face}

variable {r : Q.RHitch R}
variable {b : U.Branch V} {v : LongVisit g K I} {c : County g K I} {δ : g.d.Leg → ℝ}

variable {y : ℕ → g.setup.QuakeShape}
variable {α : r.Guide} {μ : I → Multiplier} {T : I → Terrain Q.scope y}
    {R₀ R₁ : Face → ℝ} {i j : R.Pad U}

open Lab

namespace RShelf

variable (u : Q.RShelf α a c U μ x A T R₀)
variable [Theme.GrowLaw] [CableKit] [BookLaw] (l : D.Law)
include u l

lemma walk (hi : (R.rPatch c x).Apt A x.shape i)
    (hj : (R.rPatch c x).Apt A x.shape j)
    (t : i.tempo ≤ j.tempo) :
    (D.walk (R.years I) (R.rPatch c x) A x.shape i j).pull
      (Q.rClaim r a μ A x.shape T j) = Q.rClaim r a μ A x.shape T i :=
  u.counter.walk l hi hj t

variable [Price.InitialAPI] {z : Ramp g.clock I} {c' : County g K I}

lemma expand (shape : z.shape = A) (s : Q.RShelf α a c' U μ z A T R₁)
    (hi : (R.rPatch c x).Apt A x.shape i)
    (hi' : (R.rPatch c' z).Apt A z.shape i) :
    Q.rClaim r a μ A z.shape T i = Q.rClaim r a μ A x.shape T i := by
  subst A
  exact u.counter.full l u.uniform s.counter hi hi'

end RShelf
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
