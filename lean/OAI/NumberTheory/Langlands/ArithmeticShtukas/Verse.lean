module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Settled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Berths
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.MatchesRange

/-!
# Absolute coupon visit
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

variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}


variable {p : AbsPlan g K} {k : g.d.High → ℤ} {d : Donor K}

namespace AbsPlan.Shows

lemma mem (s : p.Shows d k) : Visit.high d k ∈ p.visits := by
  rcases s.visit with ⟨rfl, rfl⟩ | h
  · exact AbsPlan.visit_mem
  · exact visits_mem h

lemma lit (s : p.Shows d k)
    {x : Ramp g.clock I} {Y : Col → g.clock.Color} (hx : (County.absolute p).Eligible U x)
    (view : ∀ i a, a ∈ x.shape → g.clock.fold d.p (g.d.highFold k) (x.colors i a) = Y a)
    (range : ∀ a ∈ x.shape, g.d.Range g.clock d.P (Y a)) :
    (County.absolute p).LitBerth U x (.constant d k) (p.vista.r - g.d.highLag d.p k) := by
  refine .of_abs hx s.mem s.nonneg s.restores fun a ha => ⟨Y a, range a ha, ?_⟩
  exact tendsto_const_nhds.congr (fun i => (view i a ha).symm)

end AbsPlan.Shows

lemma Gov.Salaried.eligible {x : Palette g.clock mainU} {n i}
    (h : R.Salaried p n x i) : (County.absolute p).Eligible mainU x.toRamp :=
  ⟨District.Pal.eligible (i := n) h.pal, h.ok⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
