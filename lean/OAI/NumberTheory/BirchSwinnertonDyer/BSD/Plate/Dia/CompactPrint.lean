module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHS.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BlueprintProof

/-!
# Computing the mixed Hodge structure by holomorphic logarithmic forms
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Dia

variable (D : Dia (SNC ℂ))

theorem compactMH_eq : D.compactMH = D.compactPrint.ink := by
  rw [compactMH, MHS.album_eq, MHS.blueprint.prop]

theorem compactPrint_vivid : D.compactPrint.Vivid := by
  exact D.vivid_impl

/-- The holomorphic log form filtration has strict differential and
prints the Hodge filtration on cohomology. -/
theorem holLog_tracks (p) :
    ((HolLog.F p).eval D).Tracks (D.compactMH.F p) D.holLogPer := by
  rw [D.compactMH_eq]
  exact D.compactPrint_vivid.tracks p

theorem holLog_adapted (p) : ((HolLog.F p).eval D).Adapted :=
  (D.holLog_tracks p).adapted

theorem holLogPer_mem_F (p x) :
    D.holLogPer x ∈ D.compactMH.F p ↔ x ∈ (HolLog.F p).ev D :=
  (D.holLog_tracks p).mem x

theorem holLogPer_mem_W (n x) :
    D.holLogPer x ∈ D.compactMH.W n ↔ x ∈ HolLog.W.ev D n := by
  rw [D.compactMH_eq]
  exact D.compactPrint.route_W D.holLogPer_bijective.injective n x

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
