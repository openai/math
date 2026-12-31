module

public import OAI.NumberTheory.Langlands.AG.QC.MatPerfect
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.PerfModuleSmooth

/-!
# Resolution criterion on smooth schemes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space
open scoped TensorProduct

variable {k : Type}

namespace QC

section
variable [CommRing k] {X Y : Space k} {M : QC X}

lemma MatPerfect.pull_flat (h : M.MatPerfect) {f : Y ⟶ X} (hf : Flat f) :
    ((pull f).obj M).MatPerfect := by
  intro A x hx
  exact h (f.app x) (ofPoint_comp x f ▸ hx.comp hf)

lemma perfModule_local {A : CommAlgCat.{0} k} (x : X A)
    {s : Set A} (hs : Ideal.span s = ⊤)
    (h : ∀ a ∈ s, PerfModule (AwayAlg a) (M.obj (X.map (toAway a) x))) :
    PerfModule A (M.obj x) := by
  refine .of_span hs fun a => ?_
  let e : AwayAlg a.val ⊗[A] M.obj x ≃ₗ[AwayAlg a.val]
      M.obj (X.map (toAway a.val) x) :=
    IsBC.fromTensor (M.isBC (toAway a.val) (x := x) rfl)
  obtain ⟨_,h⟩ := h _ a.prop
  exact ⟨_,h.congr e.symm⟩

lemma MatPerfect.of_chart [IsScheme X] (h : ∀ ⦃A⦄ (x : X A), IsChart x →
    PerfModule A (M.obj x)) : M.MatPerfect := by
  intro A x hx
  obtain ⟨s,hs,w⟩ := (zar_factors_chart x).exists_away
  refine perfModule_local x hs fun a ha => ?_
  obtain ⟨B,y,hy,ψ,e⟩ := w a ha
  apply (h y hy).baseChange _ (M.isBC ψ e)
  exact hx.chart ((isChart_id A).away a) hy e

lemma MatPerfect.of_chart_over [IsScheme X] [IsScheme Y] (f : X ⟶ Y)
    (h : ∀ ⦃A B⦄ (x : X A) (y : Y B) (φ : B ⟶ A),
      IsChart x → IsChart y → Y.map φ y = f.app x → PerfModule A (M.obj x)) :
    M.MatPerfect := by
  apply of_chart
  intro A x hx
  obtain ⟨s,hs,w⟩ := (zar_factors_chart (f.app x)).exists_away
  refine perfModule_local x hs fun a ha => ?_
  obtain ⟨B,y,hy,ψ,e⟩ := w a ha
  exact h _ y ψ (hx.away a) hy (e.trans (f.naturality _ _).symm)

end

variable [Field k] {X : Space k} [IsScheme X]

lemma IsFinite.matPerfect {M : QC X} (h : M.IsFinite) (hs : Smooth (toPt X)) : M.MatPerfect := by
  apply MatPerfect.of_chart
  intro A x hx
  have hm : Smooth (toPt X ≫ (ptIso k).hom) :=
    hs.comp ((OpenImm.of_isIso _).locally _)
  have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp (hm.onCharts x hx)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (M.obj x) := h x
  have := Module.finitePresentation_of_finite A (M.obj x)
  exact RegCoh.of_smooth k _

end QC

end OAI.NumberTheory.Langlands.AG
