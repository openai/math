module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamLip
import OAI.NumberTheory.Langlands.BlochKato.TP.LocallyConstant

/-!
# Compact seams give gentle profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]

theorem Seam.profile_gentle (p : Seam G) (hp : 0 ≤ p) (hb : ∃ T, p.InBox T) :
    Gentle (p.profile hp hb) := by
  obtain ⟨K,fac⟩ := p.exists_level
  exact Gentle.of_open K.toOpenSubgroup fac (fun g => (p.smooth g).of_le (by simp))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
