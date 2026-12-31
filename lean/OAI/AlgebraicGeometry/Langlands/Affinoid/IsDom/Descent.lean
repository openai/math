module

import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import OAI.AlgebraicGeometry.Langlands.Berk.ChartStudy
public import OAI.AlgebraicGeometry.Langlands.Berk.RatDense
public import OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom.DomainTopology

/-! # Descent of analytic and harmonic germs -/

@[expose] public section

noncomputable section
open Set Filter Topology OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  [Affinoid K B]

variable [IsAlgClosed K] {U : Set (Berk A)} {f : A →ₐ[K] B}
  (h : IsDom U f) {y : Berk B}

include h

theorem rev_pt_exists (y : Berk B) :
    ∃ l : (A →ₐ[K] K) → (B →ₐ[K] K), ∀ z, pt z ∈ U → (l z).comp f = z := by
  classical
  have : Nontrivial B := ⟨0,1,by intro e; simpa using congrArg (fun b => y b) e⟩
  obtain ⟨b⟩ := nonempty_pt (A := B) K
  exact ⟨fun z => if hz : pt z ∈ U then (h.surj_pt hz).choose else b,
    fun z hz => by simp only [dite_eq_left hz]; exact (h.surj_pt hz).choose_spec⟩

omit [IsAlgClosed K] in
theorem tendsto_rev {l : (A →ₐ[K] K) → (B →ₐ[K] K)}
    (hl : ∀ z, pt z ∈ U → (l z).comp f = z)
    (hy : U ∈ 𝓝 (Berk.map f y)) : Tendsto l ((Berk.map f y).cn K) (y.cn K) := by
  apply tendsto_comap_iff.mpr
  apply h.isClosedEmbedding.isEmbedding.tendsto_nhds_iff.mpr
  refine (tendsto_pt_cn K _).congr' ?_
  filter_upwards [tendsto_pt_cn K _ hy] with z hz
  simp only [Function.comp_apply, map_pt, hl z hz]

private theorem harm_back (hd : RatDense f) (hy : U ∈ 𝓝 (Berk.map f y))
    {u : (A →ₐ[K] K) → ℝ} (hu : HarmAt y (fun z => u (z.comp f))) : HarmAt (Berk.map f y) u := by
  obtain ⟨l,hl⟩ := h.rev_pt_exists y
  have ht := h.tendsto_rev hl hy
  have desc {v : (B →ₐ[K] K) → ℝ} (hv : HarmAt y v) : HarmAt (Berk.map f y) (v ∘ l) := by
    induction hv with
    | const r => exact .const r
    | add _ _ i j => exact i.add j
    | const_mul _ c i => exact i.const_mul c
    | congr _ e i => exact i.congr (e.comp_tendsto ht)
    | log b hb =>
      obtain ⟨a,d,ha,hd,hlog⟩ := hd.log hb
      refine ((HarmAt.log a ha).sub (.log d hd)).congr ?_
      filter_upwards [tendsto_pt_cn K _ hy, ht ((tendsto_pt_cn K _) hlog)] with z hz he
      refine .trans ?_ he.symm
      conv_lhs => rw [← hl z hz]
      rfl
  apply (desc hu).congr
  filter_upwards [tendsto_pt_cn K _ hy] with z hz
  simp [hl z hz]

private theorem reg_back (hd : RatDense f) (hy : U ∈ 𝓝 (Berk.map f y))
    {u : (A →ₐ[K] K) → K} (hu : RegAt y (fun z => u (z.comp f))) : RegAt (Berk.map f y) u := by
  obtain ⟨l,hl⟩ := h.rev_pt_exists y
  have ht := h.tendsto_rev hl hy
  refine (Study.ApproxAt.transport hu ht (tendsto_pt_cn K _ hy) ?_ ?_).congr ?_
  · rintro _ ⟨b,rfl⟩ ε hε
    obtain ⟨b',⟨a,d,hd,he⟩,hb⟩ := Metric.mem_closure_iff.mp (hd b) ε hε
    refine ⟨fun z => l z b', ⟨0,fun z => z a,⟨_,rfl⟩,fun z => z d,⟨_,rfl⟩,?_
      ⟩, fun z _ => ?_⟩
    · let inv := Ring.inverse (f d)
      refine ⟨(‖inv‖+1)⁻¹,by positivity,fun z hz => ?_⟩
      have e := congrArg (l z) (Ring.mul_inverse_cancel _ hd)
      rw [map_mul,map_one] at e
      have ha (a) : l z (f a) = z a := DFunLike.congr_fun (hl z hz) a
      simp only [← ha,pow_zero,pow_one]
      refine ⟨by rw [he,map_mul],?_⟩
      rw [← one_div, div_le_iff₀ (by positivity)]
      nth_rw 1 [← norm_one (α := K), ← e, norm_mul]
      gcongr
      exact ((pt (l z)).le_norm inv).trans (by simp)
    · rw [dist_eq_norm] at *
      simpa using ((pt (l z)).le_norm (b-b')).trans hb.le
  · rintro _ ⟨b,rfl⟩
    exact ⟨‖b‖,fun z _ => (pt (l z)).le_norm b⟩
  · filter_upwards [tendsto_pt_cn K _ hy] with z hz
    simp [hl z hz]

theorem harm_iff (hy : U ∈ 𝓝 (Berk.map f y))
    {u : (A →ₐ[K] K) → ℝ} :
    HarmAt (Berk.map f y) u ↔ HarmAt y (fun z => u (z.comp f)) := by
  refine ⟨HarmAt.comp f,fun hu => ?_⟩
  obtain ⟨s,t,hs,hst⟩ := exists_laurent K hy
  obtain ⟨C,j,hj⟩ := isRegion_laurent K s t
  obtain ⟨g,rfl⟩ := h.exists_lift j fun z => hst (hj.mem z)
  have hn := laurent_mem_nhds _ _ hs
  obtain ⟨z,hz⟩ := hj.surj (mem_of_mem_nhds hn)
  rw [← hz] at hn ⊢
  rw [map_comp] at hz
  cases h.injective hz
  exact harm_back hj (RatDense.of_laurent hj) hn (hu.comp g)

theorem reg_iff (hy : U ∈ 𝓝 (Berk.map f y))
    {u : (A →ₐ[K] K) → K} :
    RegAt (Berk.map f y) u ↔ RegAt y (fun z => u (z.comp f)) := by
  refine ⟨RegAt.comp f,fun hu => ?_⟩
  obtain ⟨s,t,hs,hst⟩ := exists_laurent K hy
  obtain ⟨C,j,hj⟩ := isRegion_laurent K s t
  obtain ⟨g,rfl⟩ := h.exists_lift j fun z => hst (hj.mem z)
  have hn := laurent_mem_nhds _ _ hs
  obtain ⟨z,hz⟩ := hj.surj (mem_of_mem_nhds hn)
  rw [← hz] at hn ⊢
  rw [map_comp] at hz
  cases h.injective hz
  exact reg_back hj (RatDense.of_laurent hj) hn (hu.comp g)

end OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom
