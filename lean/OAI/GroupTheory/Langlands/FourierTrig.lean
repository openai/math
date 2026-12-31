module

public import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.PeterWeylDual

/-!
# Reconstruction of trigonometric polynomials
-/

public section

open MeasureTheory
open scoped ComplexConjugate OAI.Analysis.Langlands.Frobenius

namespace OAI.GroupTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Induction on trig polynomials by single modes and addition. -/
lemma trig_induction {p : C(G, ℂ) → Prop}
    (poly : ∀ (X : UDual G) (A), p (X.poly A)) (zero : p 0)
    (add : ∀ f g, f ∈ trig G → g ∈ trig G → p f → p g → p (f + g))
    {f : C(G, ℂ)} (hf : f ∈ trig G) : p f := by
  suffices ∀ c : ℂ, p (c • f) from one_smul ℂ f ▸ this 1
  rw [trig_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨X, i, j, rfl⟩ := h
    intro c
    rw [X.coeff_eq_poly, ← X.poly_smul]
    exact poly _ _
  | zero =>
    simpa
  | add f g hf hg ih jh =>
    intro c
    refine (congrArg p (smul_add c f g)).mpr ?_
    rw [← trig_eq_span] at hf hg
    exact add _ _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hg) (ih _) (jh _)
  | smul c f _ ih =>
    intro d
    rw [← mul_smul]
    exact ih _

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma finite_fourier_support {f : C(G, ℂ)} (hf : f ∈ trig G) :
    {X : UDual G | X.fourier f ≠ 0}.Finite := by
  refine trig_induction (p := fun f => {X : UDual G | X.fourier f ≠ 0}.Finite) ?_ ?_ ?_ hf
  · intro X A
    exact (Set.finite_singleton X).subset fun Y h =>
      not_ne_iff.mp fun hne => h (Y.fourier_poly_ne hne A)
  · simp
  · intro f g _ _ hf hg
    refine (hf.union hg).subset ?_
    intro X h
    contrapose! h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    change ¬ X.fourier (f + g : C(G, ℂ)) ≠ 0
    rw [← X.fourierCLM_apply, map_add, X.fourierCLM_apply, X.fourierCLM_apply, h.1, h.2]
    simp

variable [T2Space G]

omit [T2Space G] in
private lemma cont_integral :
    Continuous (fun f : C(G, ℂ) => ∫ g, f g ∂haarProb G) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul (fun f h => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm_sub, dist_eq_norm_sub,
    ← integral_sub (integrable_haarProb_continuous f.continuous)
      (integrable_haarProb_continuous h.continuous)]
  simpa using (norm_integral_le_of_norm_le_const (μ := haarProb G)
    (f := fun g => f g - h g) (ae_of_all _ (f - h).norm_coe_le_norm))

lemma eq_zero_of_fourier_eq_zero {f : C(G, ℂ)} (hf : ∀ X : UDual G, X.fourier f = 0) :
    f = 0 := by
  have h : (∫ g, conj (f g) * f g ∂haarProb G) = 0 := by
    let L (a : C(G, ℂ)) := ∫ g, conj (a g) * f g ∂haarProb G
    have hL : Continuous L :=
      cont_integral.comp (continuous_id.star.mul (continuous_const (y := f)))
    refine closure_minimal (t := {a | L a = 0}) ?_ (isClosed_eq hL continuous_const)
      (dense_trig G f)
    intro a ha
    refine trig_induction (p := fun a => L a = 0) ?_ ?_ ?_ ha
    · intro X A
      unfold L
      rw [X.integral_conj_poly_mul A (integrable_haarProb_continuous f.continuous), hf]
      simp
    · simp [L]
    · intro a b _ _ ha hb
      unfold L at ha hb ⊢
      simp only [ContinuousMap.add_apply, map_add, add_mul]
      rw [integral_add, ha, hb, add_zero]
      all_goals exact integrable_haarProb_continuous (by fun_prop)
  have hz : (∫ g, ‖f g‖ ^ 2 ∂haarProb G) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_zero, ← h]
    apply integral_congr_ae
    filter_upwards with g
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  ext g
  change f g = 0
  by_contra hne
  exact ((f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := g)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))).ne' hz

lemma ext_of_fourier {f g : C(G, ℂ)} (h : ∀ X : UDual G, X.fourier f = X.fourier g) :
    f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_fourier_eq_zero
  intro X
  rw [← X.fourierCLM_apply, map_sub, X.fourierCLM_apply, X.fourierCLM_apply, h, sub_self]

lemma sum_proj_eq_of_fourier {f : C(G, ℂ)} {s : Finset (UDual G)}
    (h : ∀ X : UDual G, X ∉ s → X.fourier f = 0) :
    ∑ X ∈ s, X.proj f = f := by
  refine ext_of_fourier fun X => ?_
  by_cases hX : X ∈ s
  · exact X.fourier_sum_proj_of_mem hX _
  · rw [X.fourier_sum_proj_of_notMem hX, h X hX]

lemma mem_trig_iff_finite_fourier_support {f : C(G, ℂ)} :
    f ∈ trig G ↔ {X : UDual G | X.fourier f ≠ 0}.Finite := by
  refine ⟨finite_fourier_support, fun h => ?_⟩
  have e := sum_proj_eq_of_fourier (f := f) (s := h.toFinset)
    (fun X hX => not_ne_iff.mp (mt h.mem_toFinset.mpr hX))
  rw [← e]
  exact Submodule.sum_mem _ (fun X _ => X.proj_mem_trig _)

lemma hasSum_proj {f : C(G, ℂ)} (hf : f ∈ trig G) :
    HasSum (fun X : UDual G => X.proj f) f := by
  have h := finite_fourier_support hf
  have h0 : ∀ X : UDual G, X ∉ h.toFinset → X.fourier f = 0 :=
    fun _ hX => not_ne_iff.mp (mt h.mem_toFinset.mpr hX)
  conv => arg 2; rw [← sum_proj_eq_of_fourier h0]
  exact hasSum_sum_of_ne_finset_zero (fun X hX => X.proj_eq_zero.mpr (h0 X hX))

end OAI.GroupTheory.Langlands
