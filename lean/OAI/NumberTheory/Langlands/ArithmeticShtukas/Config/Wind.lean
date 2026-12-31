module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander
public import OAI.NumberTheory.Langlands.UFrame.Branch

/-!
# Motion scope for the specialization prisms

The right motion at a target year is applied to all raw coefficients
of its source year. Colors need only be infinitesimally close to their
expected shift *after* the source year (`Weft`, namewise).

* Weave: generic to generic, motion compact.
* Flight: generic to long, motion the high turning motion of each visit
  up to a pre-offset (right action), up to infinitesimal pre-offset
  after the year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Config

variable (g) (S : Finset Nat.Primes) (s : Stage g.d.N) (b : U.Branch V)
    (h h' : J → s.Packet → TimeGroup K)

/-- Same wind up to infinitesimal pre-offset. -/
def WindNear : Prop :=
  ∀ᶠ i in U.f, Tendsto (fun j => h j * (h' j)⁻¹) (b.over i).f (𝓝 1)

/-- Color compatibility, namewise. -/
def Weft (x : I → g.clock.Color) (y : J → g.clock.Color) : Prop :=
  ∀ᶠ i in U.f, Tendsto (fun j => y j - g.clock.shift (g.lag s (h j)) (x i))
    (b.over i).f (𝓝 0)

/-- Wind for generic to generic specialization. -/
structure Weave (V : UFrame J) (h : J → s.Packet → TimeGroup K) : Prop where
  stabilizes : ∀ᶠ j in V.f, g.Stabilizes s (h j)
  lim : ∃ e, Tendsto h V.f (𝓝 e)

/-- Targeting a long-plan visit. -/
structure Buffets (x : Lander g K s J) : Prop where
  prime : x.d.p ∉ S
  ok : ∀ᶠ i in U.f, x.OK (b.over i)
  offset : ∃ e, ∀ᶠ i in U.f,
    Tendsto (fun j => h j * (x.motion j)⁻¹) (b.over i).f (𝓝 e)

/-- Wind for generic to long specialization.
Separate from `p.OK` and the color conditions. -/
structure Flight (p : LongPlan g K J) : Prop where
  stabilizes : ∀ᶠ j in V.f, g.Stabilizes s (h j)
  visits : ∀ v ∈ p.visits, ∃ x, x.visit = v ∧ g.Buffets S s b h x

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
