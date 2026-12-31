module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test
import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {ι : Type} [Fintype ι] {X : Test ι}

lemma interior_iff_posDef :
    X ∈ interior (tests ι) ↔ ∀ b, (sym X b).PosDef := by
  classical
  constructor
  · intro h b
    have hm : Tendsto (fun t : ℝ => X - t • (1 : Test ι)) (𝓝[>] 0) (𝓝 X) := by
      simpa using (tendsto_const_nhds (x:=X)).sub
        ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).smul
          (tendsto_const_nhds (x:=(1 : Test ι))))
    obtain ⟨t,ht,ht'⟩ := ((hm.eventually (mem_interior_iff_mem_nhds.mp h)).and
      self_mem_nhdsWithin).exists
    have h1 := (show X - t • (1:Test ι) ∈ tests ι from ht) b
    simp only [map_sub,map_smul,sym_one,Pi.sub_apply,Pi.smul_apply,Pi.one_apply] at h1
    have h2 := PosDef.add_posSemidef (PosDef.one.smul (show 0 < t from ht')) h1
    rwa [add_sub_cancel] at h2
  intro h
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ Y in 𝓝 X, ∀ b, (sym Y b).PosSemidef
  rw [eventually_all]
  intro b
  have hop : IsOpen {p : Test ι × (ι → ℝ) | 0 < p.2 ⬝ᵥ (sym p.1 b *ᵥ p.2)} := by
    apply isOpen_lt continuous_const
    have := (sym (ι:=ι)).continuous_of_finiteDimensional
    fun_prop

  obtain ⟨U,V,hU,-,hx,hv,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x:=X))
    (isCompact_sphere (0 : ι → ℝ) 1) hop (by
      rintro ⟨Y,x⟩ ⟨(hy : Y=X),hx⟩
      subst Y
      suffices x ≠ 0 by simpa using (h b).dotProduct_mulVec_pos this
      intro he; subst x; simp at hx)
  filter_upwards [hU.mem_nhds (hx rfl)] with Y hY
  apply PosDef.posSemidef
  apply PosDef.of_dotProduct_mulVec_pos (hermitian_sym _ _)
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 := by simp [norm_smul,hn.ne']
  have hp := hUV (a:=(Y,_)) ⟨hY,hv hs⟩
  simp only [mem_ofPred_eq,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hp
  rw [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (by positivity)) (by positivity)

lemma one_interior [DecidableEq ι] : (1 : Test ι) ∈ interior (tests ι) := by
  simp [interior_iff_posDef,PosDef.one]

lemma tests_cone (ι : Type) [Fintype ι] : Cone (tests ι) where
  add h h' b := by simpa using (h b).add (h' b)
  smul h h' b := by simpa using (h' b).smul h
  thick := by classical exact ⟨1, one_interior⟩

lemma isClosed_tests (ι : Type) [Fintype ι] : IsClosed (tests ι) := by
  have he : tests ι = ⋂ b, ⋂ x, {X | 0 ≤ x ⬝ᵥ (sym X b *ᵥ x)} := by
    ext; simp only [tests,mem_ofPred_eq,mem_iInter,posSemidef_iff_dotProduct_mulVec,
      hermitian_sym,true_and,star_trivial]
  rw [he]
  refine isClosed_iInter fun b => isClosed_iInter fun x => isClosed_le continuous_const ?_
  have := (sym (ι:=ι)).continuous_of_finiteDimensional
  fun_prop

lemma psd_decompose {M : Matrix ι ι ℝ} (h : M.PosSemidef) :
    ∃ v : ι → ι → ℝ, M = ∑ i, vecMulVec (v i) (v i) := by
  classical
  let d := h.1.eigenvalues
  let U : Matrix ι ι ℝ := h.1.eigenvectorUnitary
  refine ⟨fun k i => √(d k) * U i k, ?_⟩
  have he : M = U * Matrix.diagonal d * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,Function.comp_def,U,d]
      using h.1.spectral_theorem
  apply he.trans
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,transpose_apply,vecMulVec_apply]
  linear_combination -(U i k * U j k) *
    Real.sq_sqrt (show 0 ≤ d k from h.eigenvalues_nonneg k)

lemma exists_sum_probe (h : X ∈ tests ι) :
    ∃ v : Fin 2 → ι → ι → ℝ, sym X = ∑ b, ∑ i, probe b (v b i) := by
  choose v hv using fun b => psd_decompose (h b)
  refine ⟨v, ?_⟩
  funext b
  simp [hv,probe_apply]

/-- Positive induction for symmetric tests. -/
lemma tests_induction {p : Test ι → Prop} (h : X ∈ tests ι)
    (hadd : ∀ A B, p A → p B → p (A+B))
    (hp : ∀ b x, p (probe b x)) : p (sym X) := by
  classical
  have hsum {α : Type} (s : Finset α) (f : α → Test ι) (hf : ∀ i, p (f i)) :
      p (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hp 0 0
    | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact hadd _ _ (hf _) ih
  obtain ⟨v,hv⟩ := exists_sum_probe h
  rw [hv]
  exact hsum _ _ fun b => hsum _ _ fun i => hp _ _

lemma Cone.exists_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    (h : Cone K) (x : V) : ∃ a ∈ K, ∃ b ∈ K, x = a-b := by
  obtain ⟨y,hy⟩ := h.thick
  have ht : Tendsto (fun t : ℝ => t • x + y) (𝓝[>] 0) (𝓝 y) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).smul (tendsto_const_nhds (x:=x))).add
        (tendsto_const_nhds (x:=y))
  obtain ⟨t,h1,(h2 : 0 < t)⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hy)).and
    self_mem_nhdsWithin).exists
  change t • x + y ∈ K at h1
  exact ⟨_, h.smul (inv_nonneg.mpr h2.le) h1, _,
    h.smul (inv_nonneg.mpr h2.le) (interior_subset hy),
    by rw [←smul_sub,add_sub_cancel_right,inv_smul_smul₀ h2.ne']⟩

lemma test_induction {p : Test ι → Prop} (X : Test ι)
    (hsub : ∀ A B, p A → p B → p (A-B))
    (hp : ∀ b x, p (probe b x)) : p (sym X) := by
  have h0 : p 0 := by simpa using hp 0 0
  have ha : ∀ A B, p A → p B → p (A+B) :=
    fun A B h g => by simpa using hsub _ _ h (hsub _ _ h0 g)
  obtain ⟨_,h,_,g,rfl⟩ := (tests_cone ι).exists_sub X
  rw [map_sub]
  exact hsub _ _ (tests_induction h ha hp) (tests_induction g ha hp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
