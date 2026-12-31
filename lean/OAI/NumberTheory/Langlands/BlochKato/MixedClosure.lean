module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.MixedAPI
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Numerics
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.ArithmeticGeometry.Langlands.FiltrationClosure
import OAI.NumberTheory.Langlands.BlochKato.VanishingClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.NumberTheory.Langlands.GeoProof
import OAI.NumberTheory.Langlands.WD.FssBasic

/-!
Final closure, via numerical mixed reduction.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  geoAPI weightPurity nonnegativeVanishing weightFiltrationTheory
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.weightMonodromy WD.pureTheory

private theorem wd_fss : Mixed.Fss :=
  Mixed.fss (fun h ss v => _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.coreResult.fss _ h ss v _)

/-- Semisimplicity of the Weil representation (`mx:weil`). -/
public theorem Mixed.mx_weil
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) (v : FinPlace F) :
    (X.wd v).r.Semisimple := by
  have := wd_fss
  exact (Mixed.Fss.wd h v).semisimple

public theorem mixedDefect : MixedDefect := by
  have := wd_fss
  have := AnalyticOrders.proved
  exact ⟨fun h ι T => Mixed.defect h ι T⟩

end OAI.NumberTheory.Langlands.BlochKato
