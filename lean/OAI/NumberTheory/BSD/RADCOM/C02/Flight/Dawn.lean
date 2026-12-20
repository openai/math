module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drops
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fast

/-!
# Thermal transport to Dusk

Each finite-place sample supports a Dusk day.
Prices on Flight contraction ledgers converge, including when
using normalized prices compatible by landing and taking
trims as innermost limit.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.RankCircuits Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Flight

/-- Close by contracting rows (trace for a one-input Flight). -/
abbrev trace {S K α : Type} [Field K] [Finite α]
    (x : Flight S (α → K)) : Flight S K :=
  x.map (Aero.readAll α)

end Flight

namespace TPM
open Dusk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Deck E}
  {K : Type} [Field K] [NumberField K] {B : Board D K} {u : Ultrafilter ℕ+}
  {v : FinPlace K}

namespace Sample
variable (s : Sample B u (.fin v))

lemma fast : Fast s.rep.u where
  toGood := s.good
  width A _ := ⟨_, s.width_rate A⟩

abbrev day : Day D.S v.1 := s.fast.day

lemma tendsto_day {X : Type*} {l : Filter X} (f : Tick D.S v.1 → X) :
    Tendsto (fun p => f p.2.state) s.f.toFilter l ↔ Tendsto (fun i => f i.pf) s.day.f l :=
  show Tendsto f s.rep.f l ↔ Tendsto f (s.day.f.map State.pf) l from
  (s.fast.day_map.symm ▸ Iff.rfl)

variable {α : Type} [Finite α]

lemma tendsto_ledger (x : ℕ+ → Flight D.S.Site (α → Cp v.1)) :
    Tendsto (fun p => (x p.1).trace.device.price p.2.airPrice) s.f.toFilter
      (𝓝 (cost s.day (Flight.ledger D.S x))) := by
  apply (s.tendsto_day (fun i =>
    (x ⟨i.t,i.pos⟩).trace.device.price ((self v.1).price i))).mpr
  refine (cost_spec ..).congr (fun i => ?_)
  rw [Aero.cost_mint]
  rfl

open OAI.NumberTheory.HeckeWeil.T ScoreSector

/-- Normalized trimmed quote tends to physical Day cost after
multiplying by the price unit. -/
lemma tendsto_quote {d : ℝ} {hd : 0 < d}
    (P : ∀ p : B.Packet (.fin v), Price Site (ticketTariff v p.1 hd))
    (h : ∀ p, Panel.Landing p.2 (P p))
    (x : ℕ+ → Flight Plane (α → Cp v.1))
    (ι : Plane →ₗᵢ[ℝ] FloorSpace E) :
    ∀ A ∈ 𝓝 (cost s.day (Flight.drops D d ι 0 x)),
      ∀ᶠ p in s.f.toFilter, ∀ᶠ k in atTop,
        embedBot ((x p.1).trace.quote (P p) k) * ↑d ∈ A := by
  rw [Flight.drops_zero]
  intro A hA
  filter_upwards [(s.tendsto_ledger _).eventually (eventually_mem_nhds_iff.mpr hA)] with p hp
  exact (h p).lands ι ι.isometry (x p.1).trace hp

end Sample
end TPM
end OAI.NumberTheory.BSD.RADCOM
