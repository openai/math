module

public import OAI.NumberTheory.Langlands.FRep.LocRes
public import OAI.NumberTheory.Langlands.FRep.LocalRes
public import OAI.NumberTheory.Langlands.FRep.GlobalBasic
public import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen

/-!
# Global restriction and ramification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Filter

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  {k : Type} [Field k] {X : FRep k (AbsGal F)}
  (f : ClosureHom F L)
  {v : FinPlace F} {w : FinPlace L}

lemma isContinuous_galRes_iff [TopologicalSpace k] :
    (X.galRes f).IsContinuous ↔ X.IsContinuous :=
  ⟨IsContinuous.of_comp _ (f.isOpenEmbedding_galMap f.finite).isOpenMap,
   fun h => h.galRes f⟩

lemma UnramifiedAt.galRes (h : X.UnramifiedAt v) (hw : w.restrict f.base = v) :
    (X.galRes f).UnramifiedAt w :=
  (X.loc_galRes f hw).unramified_iff.mpr
    (Unramified.galRes h _ (FinPlace.mapBar_isometry _ hw))

lemma FinitelyRamified.galRes (h : X.FinitelyRamified) : (X.galRes f).FinitelyRamified := by
  have ht : Tendsto (fun w : FinPlace L => w.restrict f.base) cofinite cofinite :=
    .cofinite_of_finite_preimage_singleton (FinPlace.finite_fiber f.base)
  filter_upwards [ht.eventually h] with w hw
  exact hw.galRes f rfl

lemma Good.galRes {p : ℕ} [Fact p.Prime] {Y : FRep (QpBar p) (AbsGal F)}
    (h : Y.Good v) (hw : w.restrict f.base = v) :
    (Y.galRes f).Good w :=
  ⟨by rw [← FinPlace.p_restrict w f.base, hw]; exact h.1, h.2.galRes f hw⟩

end OAI.NumberTheory.Langlands.FRep
