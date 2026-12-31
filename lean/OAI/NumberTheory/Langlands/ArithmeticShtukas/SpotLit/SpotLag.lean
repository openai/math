module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpotLit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlightFactor

/-!
# Lamps after a long visit or any turn satisfying folded range
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Service

variable {x : Ramp g.clock I} {v : LongVisit g K I} {A : Face}

lemma SpotLit.lamp (h : SpotLit U A x) (hx : x.All (v.Color U))
    (k0 : ∀ᶠ i in U.f, 0 ≤ v.k i) :
    Lamp (g := g) v.d.p U A x.shape v.k (v.foldRamp x).colors where
  nonneg := k0
  lights := by
    have ex (a) (ha : a ∈ x.shape) :
        ∃ c, g.d.Range g.clock v.d.P c ∧
          Tendsto (fun i => (v.foldRamp x).colors i a) U.f (𝓝 c) :=
      hx a ha
    choose! X r t using ex
    have p : Paints U v.lag x X := t
    exact ⟨X, h.lights p _ r, near_lights t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
