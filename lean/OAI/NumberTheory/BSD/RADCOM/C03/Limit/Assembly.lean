module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeReplacement
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.RawProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TiltProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BundleProof
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Component

/-! Limit construction service. -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {V : Coh}

abbrev Ultra.core (L : Ultra U W V) [V.Strict] [V.Metric] [V.G.FreeShape] : V.Core where
  free := inferInstance
  toTiltCompat := L.tiltCompat

namespace Limit

variable [FreeUl U] [V.Core]
variable (hFraction : Ultra.FractionTheory.{u})
variable (hCut : Ultra.CutTheory.{u})
variable (hArrow : Ultra.ArrowTheory.{u})
variable (hPlace : Ultra.PlaceTheory.{u})
variable (hForm : Ultra.FormTheory.{u})
include hFraction hCut hArrow hPlace hForm

theorem complete (L : Ultra U W V) : Complete L := by
  have := L.bundleLaws
  have := hFraction L
  have := hCut L
  have := hArrow L
  have := hPlace L
  have := hForm L
  exact { formComplete := this, torComplete := V.torComplete }

omit [UPTheory] in
public theorem theory [Envelope.Available] [FreeReplacement] [ChartTheory] :
    Theory.{u} where
  complete := complete hFraction hCut hArrow hPlace hForm
  exists_over U _ W _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ := by
    obtain ⟨O, _, _, P, h⟩ := Ultra.over g
    exact ⟨O, Ultra.core {g := g, Pass := P, passLaw := h}, P, h⟩
  exists_limit U _ W _ := by
    obtain ⟨V, _, _, _, ⟨L⟩⟩ := Ultra.exists_ultra U W
    have := L.core
    exact ⟨V, this, ⟨{complete hFraction hCut hArrow hPlace hForm L with toUltra := L}⟩⟩

end Limit
end OAI.NumberTheory.BSD.RADCOM.Coh
