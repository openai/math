module

public import OAI.LieTheory.Langlands.SubTor.Chamber.Character
import OAI.NumberTheory.Langlands.PeterWeylDual

/-!
# Every dominant weight occurs
-/

@[expose] public noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open MeasureTheory.Langlands NumberTheory.Langlands

open AddMonoidAlgebra Classical Function _root_.MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)


variable [IsCompactLie G] [ConnectedSpace G]

section Dense

variable [TorusTheory.For G]

lemma extend_class_function (hT : T.IsMax) (F : C(T.S, ℂ))
    (hF : ∀ w t, F (T.onS w t) = F t) :
    ∃ f : C(G, ℂ), (∀ g x, f (g * x * g⁻¹) = f x) ∧ ∀ t : T.S, f t.val = F t := by
  let q : C(G × T.S, G) := ⟨fun p ↦ p.1 * p.2.val * p.1⁻¹, by fun_prop⟩
  have hq : Topology.IsQuotientMap q := by
    refine q.continuous.isClosedMap.isQuotientMap q.continuous fun x ↦ ?_
    obtain ⟨t, ht⟩ := hT.exists_isConj x
    obtain ⟨g, hg⟩ := isConj_iff.mp ht.symm
    exact ⟨(g, t), hg⟩
  let F' : C(G × T.S, ℂ) := ⟨fun p ↦ F p.2, by fun_prop⟩
  have hc (p : G × T.S) : IsConj p.2.val (q p) := isConj_iff.mpr ⟨p.1, rfl⟩
  have hh : FactorsThrough F' q := by
    intro p p' he
    obtain ⟨w, hw⟩ := (hT.isConj_iff _ _).mp
      ((hc p).trans (by rw [he]; exact (hc p').symm))
    exact (hF w p.2).symm.trans (congrArg F hw)
  let f := hq.lift F' hh
  have hf (g : G) (t : T.S) : f (g * t.val * g⁻¹) = F t :=
    DFunLike.congr_fun (hq.lift_comp F' hh) (g, t)
  refine ⟨f, ?_, fun t ↦ by simpa using hf 1 t⟩
  intro g x
  obtain ⟨⟨a, t⟩, rfl⟩ := hq.surjective x
  simpa [q, mul_assoc] using (hf (g * a) t).trans (hf a t).symm

private def resChar (T : SubTor G) (σ : UDual G) : C(T.S, ℂ) :=
  ⟨fun t ↦ σ.char t.val, σ.urep.continuous_char.comp continuous_subtype_val⟩

private lemma vanishes (hT : T.IsMax) (F : C(T.S, ℂ)) (hF : ∀ w t, F (T.onS w t) = F t)
    (L : C(T.S, ℂ) →L[ℂ] ℂ) (h : ∀ σ, L (resChar T σ) = 0) : L F = 0 := by
  obtain ⟨f, hf, he⟩ := extend_class_function hT F hF
  refine (isClosed_eq L.continuous continuous_const).closure_subset ?_
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨s, c, hc⟩ := approx_char f hf hε
  refine ⟨∑ σ ∈ s, c σ • resChar T σ, ?_, (ContinuousMap.dist_lt_iff hε).mpr fun t ↦ ?_⟩
  · simp [h]
  · simp only [dist_eq_norm, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ← he]
    exact hc t.val

end Dense

private def integralMap {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    C(α, ℂ) →L[ℂ] ℂ := by
  have hint (f : C(α, ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(α, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ t, f t ∂μ
      map_add' := fun f g ↦ integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ integral_const_mul c f }
  refine L.mkContinuous 1 (fun f ↦ ?_)
  change ‖∫ t, f t ∂μ‖ ≤ _
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

omit [ConnectedSpace G] in
private lemma exists_coeff_functional [TorusTheory.For G] {m : T.h} (hm : m ∈ T.X) :
    ∃ L : C(T.S, ℂ) →L[ℂ] ℂ, ∀ (F : C(T.S, ℂ)) (p : ℤ[T.h]),
      C.DenFourier p (fun t ↦ C.delta t * F t) → L F = p.coeff (m + C.rho) := by
  borelize G
  let n := m + C.rho
  let d : C(T.S, ℂ) := ⟨_, C.continuous_delta⟩
  let g : C(T.S, ℂ) := ⟨fun t ↦ conj (T.char (n - C.rho) t), by fun_prop⟩
  exact ⟨(integralMap (haarProb T.S)).comp
    (((ContinuousLinearMap.mul ℂ _).flip g).comp (ContinuousLinearMap.mul ℂ _ d)),
    fun _ _ h ↦ h.integral_char (m := n) (by simpa [n])⟩

variable [RootTheory.{u}]

lemma realizes_highest (hT : T.IsMax) {m : T.h} (hm : m ∈ T.X) (hd : C.Dominant m) :
    ∃ σ : UDual G, C.highest σ = m := by
  let := Fintype.ofFinite T.W
  by_contra! hno
  obtain ⟨L, hL⟩ := C.exists_coeff_functional hm
  have h (σ : UDual G) : L (resChar T σ) = 0 := by
    rw [hL _ _ (C.denFourier_denChar σ.val),
      C.coeff_denChar_dominant hT σ (hd.add (C.strict_rho hT).dominant),
      ite_eq_right (hno σ), Int.cast_zero]
  -- Test on a Weyl orbit sum.
  let F : C(T.S, ℂ) := ⟨fun t ↦ ∑ w : T.W, T.char (w.val m) t, by fun_prop⟩
  have hF (w : T.W) (t : T.S) : F (T.onS w t) = F t := by
    refine (Equiv.sum_comp (Equiv.mulLeft w)
      (fun w' ↦ T.char (w'.val m) (T.onS w t))).symm.trans ?_
    exact Finset.sum_congr rfl fun w' _ ↦ T.char_onS w (T.w_mem_X w' hm) t
  let p : ℤ[T.h] := ∑ w : T.W, single (w.val m) 1
  have hc (n : T.h) : p.coeff n = (Finset.univ.filter fun w : T.W ↦ w.val m = n).card := by
    simp [p, Finsupp.single_apply]
  have hs (n : T.h) : p.coeff n ≠ 0 ↔ ∃ w : T.W, w.val m = n := by
    rw [hc, Int.natCast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    simp [Finset.Nonempty]
  have hX (n : T.h) (hn : p.coeff n ≠ 0) : n ∈ T.X := by
    obtain ⟨w, rfl⟩ := (hs n).mp hn
    exact T.w_mem_X w hm
  have hmax (n : T.h) (hn : p.coeff n ≠ 0) (hle : C.RootLE m n) : m = n := by
    obtain ⟨w, rfl⟩ := (hs n).mp hn
    exact hle.antisymm (C.rootLE_w hT hd hm w)
  have he (z : T.h) : T.eval z p = F (T.exp z) := by
    unfold p
    rw [map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [eval_single, T.char_exp (T.w_mem_X w hm), Int.cast_one, one_mul]
  have hh := vanishes hT F hF L h
  rw [hL F _ (C.denFourier_denominator_mul hX he),
    C.coeff_denominator_mul_of_maximal p m hmax, Int.cast_eq_zero] at hh
  exact (hs m).mpr ⟨1, rfl⟩ hh

end OAI.LieTheory.Langlands.SubTor.Chamber
