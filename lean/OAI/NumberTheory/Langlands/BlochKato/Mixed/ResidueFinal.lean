module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Numerics
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.BlochKato.MixedClosure
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.VanishingClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.NumberTheory.Langlands.GeoProof
import OAI.NumberTheory.Langlands.WD.FssBasic

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  geoAPI weightPurity nonnegativeVanishing AnalyticOrders.proved

private theorem fssDone : Fss :=
  ⟨fun h v => (WD.fss_iff_semisimple _).mpr (mx_weil h v)⟩

attribute [local instance] fssDone

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal F)}

public theorem mx_residue (h : X.Geometric) (T : Finset (FinPlace F)) :
    Nonempty ((v : FinPlace F) → QpBar p ≃ₗ[QpBar p] UnitLine p v) ∧
    ∀ e, ResidueSES X T e :=
  ⟨⟨fun v => (coords v).some⟩, fun e => ses h T e⟩

variable (ι : QpBar p ≃+* ℂ)

public theorem mx_increments (h : Y.Geometric) {i : X.Hom Y} {q : Y.Hom Z}
    (seq : FRep.ShortExact i q) : Increments i q ι :=
  increments seq h

public theorem mx_reflection (h : X.Geometric) :
    Δ ι X = Δ ι X.dagger ∧
    X.dagger.ordL ι ∅ - X.ordL ι ∅ = (X.posHT : ℤ) - X.dPlus :=
  ⟨duality h, reflection h ι⟩

public theorem mx_nonnegative (h : X.Geometric) (w : X.weightSet ι ⊆ Set.Ici 0) :
    Δ ι X = 0 :=
  high h (h.of_weightSet_subset w)

end OAI.NumberTheory.Langlands.BlochKato.Mixed
