module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Box.BoxGlue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Closed call relation for gluing at positive prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Topology Filter MeasureTheory

structure HasCalls (inside : Set ℝ) (M d : ℝ) (h : ℝ → ℝ → ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  ae : ∀ᵐ x ∂μ, x ∈ Icc 0 M
  call : ∀ t ∈ inside, ∀ s ∈ inside, h t s = d * ∫ x, max (t-s-x) 0 ∂μ

def Glued (inside : Set ℝ) (M d : ℝ) (l r joint : ℝ → ℝ → ℝ) : Prop :=
  ∃ μ ν, HasCalls inside M d l μ ∧ HasCalls inside M d r ν ∧
    ∀ t ∈ inside, ∀ s ∈ inside, joint t s =
      d * ∫ x, ∫ y, max (t-s-(x-y)) 0 ∂ν ∂μ

namespace Glued

variable {inside : Set ℝ} {M d : ℝ} {l r j : ℝ → ℝ → ℝ}

theorem empty (hm : 0 ≤ M) (he : ¬ inside.Nonempty) :
    Glued inside M d l r j := by
  have hc (l) : HasCalls inside M d l (Measure.dirac 0) := {
    prob := inferInstance
    ae := by simp [hm]
    call _ hx := (he ⟨_,hx⟩).elim }
  exact ⟨_,_,hc _,hc _,fun _ hx => (he ⟨_,hx⟩).elim⟩

theorem scale (c : ℝ) {L R J : ℝ → ℝ → ℝ} (h : Glued inside M d l r j)
    (hl : ∀ t s, L t s = c * l t s) (hr : ∀ t s, R t s = c * r t s)
    (hj : ∀ t s, J t s = c * j t s) :
    Glued inside M (c*d) L R J := by
  obtain ⟨μ,ν,a,b,h⟩ := h
  exact ⟨μ,ν,⟨a.prob,a.ae,fun t ht s hs => by rw [hl,a.call _ ht _ hs,mul_assoc]⟩,
    ⟨b.prob,b.ae,fun t ht s hs => by rw [hr,b.call _ ht _ hs,mul_assoc]⟩,
    fun t ht s hs => by rw [hj,h _ ht _ hs,mul_assoc]⟩

private abbrev Laws (M : ℝ) := ProbabilityMeasure (Icc 0 M)

private def out (p : Laws M) : Measure ℝ :=
  Measure.map Subtype.val (p : Measure (Icc 0 M))

private theorem lift {μ} (h : HasCalls inside M d l μ) : ∃ p : Laws M, out p = μ := by
  have := h.prob
  let ν := μ.comap (Subtype.val : (Icc 0 M) → ℝ)
  have he : ν.map Subtype.val = μ := by
    dsimp [ν]
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
      Subtype.range_val, Measure.restrict_eq_self_of_ae_mem h.ae]
  have hp : IsProbabilityMeasure ν := ⟨by
    change ν (Subtype.val ⁻¹' univ) = 1
    rw [← Measure.map_apply_of_aemeasurable
      (measurable_subtype_coe.aemeasurable (μ := ν)) MeasurableSet.univ, he, measure_univ]⟩
  exact ⟨⟨ν,hp⟩,he⟩

variable {α : Type*} {F : Filter α}

private theorem single {p : α → Laws M} {p₀ : Laws M}
    (hp : Tendsto p F (𝓝 p₀)) (a : ℝ) :
    Tendsto (fun i => ∫ x, max (a-x) 0 ∂(out (p i))) F
      (𝓝 (∫ x, max (a-x) 0 ∂(out p₀))) := by
  have em := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := 0) (b := M))
  simp_rw [out, em.integral_map]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk (fun x => max (a-x.val) 0)))

private theorem both {p q : α → Laws M} {p₀ q₀ : Laws M}
    (hp : Tendsto p F (𝓝 p₀)) (hq : Tendsto q F (𝓝 q₀)) (a : ℝ) :
    Tendsto (fun i => ∫ x, ∫ y, max (a-(x-y)) 0 ∂(out (q i)) ∂(out (p i))) F
      (𝓝 (∫ x, ∫ y, max (a-(x-y)) 0 ∂(out q₀) ∂(out p₀))) := by
  have em := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := 0) (b := M))
  let f : C((Icc 0 M) × (Icc 0 M),ℝ) := ⟨fun z => max (a-(z.1.val-z.2.val)) 0,by fun_prop⟩
  have eq (p q : Laws M) :
      (∫ x, ∫ y, max (a-(x-y)) 0 ∂(out q) ∂(out p)) =
        ∫ z, f z ∂(p.prod q : Measure _) := by
    simp_rw [out, em.integral_map]
    exact (integral_prod f (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm
  simp_rw [eq]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((ProbabilityMeasure.continuous_prod.tendsto _).comp (hp.prodMk_nhds hq))
    (BoundedContinuousFunction.mkOfCompact f)

theorem limit [F.NeBot] {c : α → ℝ} {L R J : α → ℝ → ℝ → ℝ}
    (h : ∀ᶠ i in F, Glued inside M (c i) (L i) (R i) (J i))
    (hc : Tendsto c F (𝓝 d))
    (hl : ∀ t s, Tendsto (L · t s) F (𝓝 (l t s)))
    (hr : ∀ t s, Tendsto (R · t s) F (𝓝 (r t s)))
    (hj : ∀ t s, Tendsto (J · t s) F (𝓝 (j t s))) :
    Glued inside M d l r j := by
  have : Nonempty (Laws M) := by
    obtain ⟨_,_,_,ha,-⟩ := h.exists
    exact ⟨(lift ha).choose⟩
  have hh : ∀ i, ∃ p q : Laws M, Glued inside M (c i) (L i) (R i) (J i) →
      HasCalls inside M (c i) (L i) (out p) ∧ HasCalls inside M (c i) (R i) (out q) ∧
      ∀ t ∈ inside, ∀ s ∈ inside, J i t s =
        c i * ∫ x, ∫ y, max (t-s-(x-y)) 0 ∂(out q) ∂(out p) := by
    intro i
    by_cases g : Glued inside M (c i) (L i) (R i) (J i)
    · obtain ⟨μ,ν,a,b,k⟩ := g
      obtain ⟨p,rfl⟩ := lift a
      obtain ⟨q,rfl⟩ := lift b
      exact ⟨p,q,fun _ => ⟨a,b,k⟩⟩
    · exact ⟨this.some,this.some,fun h => (g h).elim⟩
  choose p q hh using hh
  let U := Ultrafilter.of F
  have sub : (U : Filter α) ≤ F := Ultrafilter.of_le F
  let P := (U.map p).lim
  let Q := (U.map q).lim
  have hp : Tendsto p U (𝓝 P) := (U.map p).le_nhds_lim
  have hq : Tendsto q U (𝓝 Q) := (U.map q).le_nhds_lim
  have pr (m : Laws M) : IsProbabilityMeasure (out m) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have ae (m : Laws M) : ∀ᵐ x ∂(out m), x ∈ Icc 0 M :=
    (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
      (.of_forall fun x => x.property)
  refine ⟨out P,out Q,⟨pr P,ae P,?_⟩,⟨pr Q,ae Q,?_⟩,?_⟩
  · exact fun t u s v => tendsto_nhds_unique_of_eventuallyEq ((hl t s).mono_left sub)
      ((hc.mono_left sub).mul (single hp _))
      ((h.filter_mono sub).mono fun i hi => (hh i hi).1.call t u s v)
  · exact fun t u s v => tendsto_nhds_unique_of_eventuallyEq ((hr t s).mono_left sub)
      ((hc.mono_left sub).mul (single hq _))
      ((h.filter_mono sub).mono fun i hi => (hh i hi).2.1.call t u s v)
  · exact fun t u s v => tendsto_nhds_unique_of_eventuallyEq ((hj t s).mono_left sub)
      ((hc.mono_left sub).mul (both hp hq _))
      ((h.filter_mono sub).mono fun i hi => (hh i hi).2.2 t u s v)

end Glued
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
