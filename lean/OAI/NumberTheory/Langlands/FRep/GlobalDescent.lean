module

public import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia

/-!
# Global geometricity and finite base change
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Filter

section

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  {k : Type} [Field k] {X : FRep k (AbsGal F)}
  (f : ClosureHom F L)
  {v : FinPlace F} {w : FinPlace L}

lemma OpenKer.finitelyRamified (h : X.OpenKer) : X.FinitelyRamified :=
  FinPlace.eventually_inertia ⟨X.ρ.ker,h⟩

lemma eventually_unramifiedAt_galRes_iff :
    ∀ᶠ v : FinPlace F in cofinite, ∀ w : FinPlace L, w.restrict f.base = v →
      ((X.galRes f).UnramifiedAt w ↔ X.UnramifiedAt v) := by
  filter_upwards [FinPlace.eventually_map_inertia f.base] with v hv
  intro w hw
  exact (X.loc_galRes f hw).unramified_iff.trans
    (unramified_galRes_iff_of_map _ (hv w hw _ (FinPlace.mapBar_isometry _ hw).continuous))

lemma finitelyRamified_galRes_iff :
    (X.galRes f).FinitelyRamified ↔ X.FinitelyRamified := by
  refine ⟨fun h => ?_, fun h => h.galRes f⟩
  choose w hw using FinPlace.restrict_surjective f.base
  have ht : Tendsto w cofinite cofinite :=
    Function.Injective.tendsto_cofinite (Function.LeftInverse.injective hw)
  filter_upwards [eventually_unramifiedAt_galRes_iff (X := X) f, ht.eventually h] with v e hv
  exact (e _ (hw v)).mp hv

end

variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {L : Type} [Field L] [NumberField L]
  {X : FRep (QpBar p) (AbsGal F)} (f : ClosureHom F L)


lemma OpenKer.geometric (h : X.OpenKer) : X.Geometric :=
  ⟨h.isContinuous,h.finitelyRamified,fun v => (h.loc v).localGeometric⟩

lemma geometric_galRes_iff :
    (X.galRes f).Geometric ↔ X.Geometric := by
  refine ⟨fun h => ⟨(isContinuous_galRes_iff f).mp h.isContinuous,
    (finitelyRamified_galRes_iff f).mp h.finitelyRamified, fun v => ?_⟩, fun h => h.galRes f⟩
  obtain ⟨w,hw⟩ := FinPlace.restrict_surjective f.base v
  exact (localGeometric_loc_galRes_iff f hw).mp (h.loc w)

end OAI.NumberTheory.Langlands.FRep
