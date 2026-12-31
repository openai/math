module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Stand

/-!
# Regular billing campaign syntax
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

variable (Q) in
abbrev RShelf (α : r.Guide) (a : Q.film.Tariff D) (c : County g K I)
    (U : UFrame I) (μ : I → Multiplier)
    (x : Ramp g.clock I) (A : Face) (T : I → Terrain Q.scope y)
    (rate : Face → ℝ) :=
  a.Stand α R.buttons Q.dials g.dimensions (R.rPatch c x) A x.shape (Draw.after U)
    (fun _ => ()) (T ∘ Sigma.fst) (Draw.width μ) rate

variable {α : r.Guide} {μ : I → Multiplier} {T : I → Terrain Q.scope y}
    {R₀ : Face → ℝ} {i j : R.Pad U}

lemma RShelf.ticket (u : Q.RShelf α a c U μ x A T R₀)
    (hi : (R.rPatch c x).Apt A x.shape i) :
    Q.RSlip α a μ A x.shape T i (R₀ A) :=
  u.slip hi

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
