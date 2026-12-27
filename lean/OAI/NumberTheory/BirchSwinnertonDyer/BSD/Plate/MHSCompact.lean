module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BlueprintProof

/-!
# Mixed Hodge structure for diagrams with compactifications
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


/-
On a diagram D of smooth varieties with SNC compactifications over ℂ,
`D.compactMH` is our mixed Hodge structure data on the complex Betti
cohomology. We construct it via holomorphic logarithmic de Rham. To
keep the interface manageable, here we just expose functoriality
and basic properties. See also:

* [CompactPrint](Dia/CompactPrint.lean): computation via holomorphic logarithmic forms
* [LogTracks](LogTracks.lean): computation via smooth-logarithmic forms
* [Diagram](Mixed.lean): descent to diagrams without compactifications
-/

namespace MHS

noncomputable def album : Album := by
  exact blueprint.val

theorem rules : album.Rules := by
  exact Dia.rules_impl

end MHS

namespace Dia

variable (D E : Dia (SNC ℂ))

@[expose] def compactMH : ((D.inside.pt (.id ℂ)).B ℂ).MH := MHS.album D

abbrev compactMHS := D.compactMH.hodge

theorem compactMH_good : D.compactMH.Good :=
  MHS.rules.good D

theorem compactMH_real :
    D.compactMH.Into D.compactMH.swap ((D.inside.pt (.id ℂ)).extB (starRingEnd ℂ)) :=
  MHS.rules.real D

variable {D E} in
theorem Hom.compactMH_pull {k} (u : D.Hom E k) :
    E.compactMH.Into D.compactMH ((u.inside.pt (.id ℂ)).B ℂ) :=
  MHS.rules.pull u

theorem compactMH_product :
    D.compactMH.Product E.compactMH (D.tensor E).compactMH
      (D.inside.ptCup E.inside (.id ℂ) ℂ) :=
  MHS.rules.product D E

theorem compactMH_f_top : D.compactMH.F 0 = ⊤ :=
  MHS.rules.f_top D

theorem compactMH_g_top : D.compactMH.G 0 = ⊤ :=
  MHS.rules.g_top D

theorem compactMH_bounds (K : SNC ℂ) : (of K).compactMH.Bounds :=
  MHS.rules.bounds K

theorem compactMH_projBound (K : SNC ℂ) (h : K.U.Proj) :
    (of K).compactMH.ProjBound :=
  MHS.rules.projBound K h

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
