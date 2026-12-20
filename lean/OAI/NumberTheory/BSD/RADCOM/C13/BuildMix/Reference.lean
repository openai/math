module
public import OAI.NumberTheory.BSD.RADCOM.C12.Aligned
public import OAI.NumberTheory.BSD.RADCOM.C13.Reference
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Seed
import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Realize
import OAI.NumberTheory.BSD.RADCOM.Mix.Joint

/-!
# Mix from aligned spectrum

Choose a realization on each lane, build a mixed system and prove
its properties. In particular on pure auxiliary frames we stay in
the spectrum, giving calibration and mixing renewal.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open C12

variable {T : Tower} {V D : Coh} {a : ℕ} {P : GoodSet} {G : QGroup}
    [T.Laws] [T.Levels] [T.Bridge] [V.Here] [D.Coords]
    {i : V.Map D} {old : PhaseRF V P G → Prop} {new : PhaseRF D P G → Prop}
    {Y : Tests T D.C}

/-- Construct the horizontal system for translation. -/
public theorem exists_from_spectrum
    [SeedService] [Construction] [Coh.HorizontalAPI] [EnergyService] [TransferAPI]
    (sat : D.IsoSat D.place) (S : Spectrum T D a) [S.Laws]
    (cal : S.Calibrated Y) (al : S.Aligned i old new) :
    ∃ M : Mix T D a, M.Core ∧ M.Energy ∧ M.Transfer ∧ M.Copies ∧
      M.Calibrated Y ∧ M.Aligned i old new := by
  obtain ⟨A, seed, copies, shows⟩ := SeedService.exists_seed S
  obtain ⟨M, core, lanes⟩ := Construction.extend A seed
  have r : M.Realizes S :=
    realizes_of_lanes fun l => (lanes l).symm ▸ shows l
  have en := M.energy_of_aux r.auxEnergy
  refine ⟨M, core, en, TransferAPI.transfer M sat, ⟨(funext lanes).symm ▸ copies⟩,
    { gram := r.gram cal
      neutral := fun hm => (r hm).neutral
      rank := fun hm => (r hm).rank }, ?_⟩
  intro j x hx
  obtain ⟨o,h⟩ := al.axis j hx
  refine ⟨o, h.valid, ?_⟩
  intro b hm l hl he k hne
  have sub : {μ l k} ⊆ (M.pen b).supp := by
    rw [M.supp_aux hm, Finset.singleton_subset_iff, Frame.μ_mem_aux]
    exact hl
  exact h.mixes k ((r hm).slice sub) rfl (by rw [row_μ, he]) hne

end OAI.NumberTheory.BSD.RADCOM.Mix
