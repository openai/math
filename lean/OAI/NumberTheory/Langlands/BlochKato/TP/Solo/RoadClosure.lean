module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Road
public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Provisions.MarchProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.ProvisionsClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.FestivalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Closure
import OAI.NumberTheory.Langlands.BlochKato.UpperRat.UpperClosure
import OAI.NumberTheory.Langlands.GeoProof

/-!
Reconstruction site, including availability for all simple inputs.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open scoped ED.Standard Period.Canonical LocalWD.Canonical

public theorem road : Road := by
  obtain ⟨c, p, B, v, T, w, r, edges, prov⟩ := provisioned
  exact ⟨c, p, B, v, T, w, r, edges, prov.march UpperRat.proved.ratWith (Crown.festival _)
    Mikado.exhibitionAPI⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
