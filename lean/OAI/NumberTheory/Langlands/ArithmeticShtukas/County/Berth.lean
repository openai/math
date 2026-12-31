module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Fixes.Match

/-!
# Regular visit at port, lag chamber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {c : County g K I} {x : Ramp g.clock I} {v : LongVisit g K I}
    {δ : g.d.Leg → ℝ}

namespace County

structure Berth (c : County g K I) (U : UFrame I) (x : Ramp g.clock I)
    (v : LongVisit g K I) (δ : g.d.Leg → ℝ) : Prop where
  eligible : c.Eligible U x
  port : ∃ p : c.Port, p.d = v.d ∧ p.stop = v.stop
  restores : ∀ᶠ i in U.f, g.Fixes (v.d.frobs (v.k i))
  tendsto : Tendsto (c.r - v.lag) U.f (𝓝 δ)

structure LitBerth (c : County g K I) (U : UFrame I) (x : Ramp g.clock I)
    (v : LongVisit g K I) (δ : g.d.Leg → ℝ) : Prop
    extends c.Berth U x v δ where
  color : x.All (v.Color U)
  nonneg : ∀ᶠ i in U.f, 0 ≤ v.k i

lemma Berth.arrives (h : c.Berth U x v δ) {d : Donor K} {l : g.setup.Scope d.p}
    (θ : l.theta = g.frob d.F) (vd : v.d = d) (b : U.Branch V) :
    ∃ p : c.Port, Tendsto p.offset U.f (𝓝 δ) ∧
      p.Arrives d b x (fun j => g.plainLag l (v.k (b.base j))
        (g.clock.fold v.d.p (v.fold (b.base j)) ∘ x.colors (b.base j))) := by
  subst d
  obtain ⟨p, pd, ps⟩ := h.port
  have o : p.offset = c.r - v.lag := by
    unfold Port.offset
    rw [pd, ps]
    rfl
  refine ⟨p, by rw [o]; exact h.tendsto, h.eligible, pd, ?_⟩
  rw [ps]
  filter_upwards [b.tendsto.eventually h.restores] with j hj using
    Config.Fixes.bankMatches l θ hj _

end County
end OAI.NumberTheory.Langlands.ArithmeticShtukas
