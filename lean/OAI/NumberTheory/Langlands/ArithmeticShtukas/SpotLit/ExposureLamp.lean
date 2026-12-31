module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpotLit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Over

/-!
# Light en route
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

open Service Supply

variable {b : U.Branch V} {A : Face}

lemma SpotLit.lamp_g (p : SpotLit U A x) (he : e.Exposure S b k x y) :
    Lamp (g := g) e.d.p V A x.shape (fun j => k j ∘ s.pack) y.colors where
  lights := by
    have hx (a) (ha : a ∈ x.shape) :
        ∃ c, Tendsto ((e.hues x).col a) U.f (𝓝 c) ∧ g.d.Range g.clock e.d.P c :=
      he.eligible.all _ ha
    choose! X t r using hx
    have paints : Paints U (fun i => -(g.lag s (e.pre i))) x X := fun a ha => by
      simp only [neg_neg]
      exact t _ ha
    exact ⟨_, p.lights paints _ r, near_lights (fun a ha =>
      Over.tendsto_fiber b (he.redo.cols a ha) (t a ha))⟩
  nonneg := b.eventually_iff.mpr (he.escapes.mono fun _ h =>
    h.eventually_nonneg.mono fun _ hk _ => hk _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
