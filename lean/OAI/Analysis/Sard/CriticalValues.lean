module

public import OAI.Analysis.Sard.Slicing

/-! The Morse–Sard theorem for smooth maps between finite-dimensional real normed spaces. -/

namespace OAI

@[expose] public section
open Set Function Filter Module MeasureTheory Measure ContinuousLinearMap
open scoped ContDiff Topology
noncomputable section
namespace Analysis.Sard
universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (μ : Measure F) [IsAddHaarMeasure μ]
lemma measure_criticalValues_positive_rank (f : E → F) (U : Set E) (o : IsOpen U)
    (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (L : Type u) (G : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
       [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G],
      finrank ℝ L < finrank ℝ E → SardProperty L G) : μ (f '' (criticalPoints f U ∩ {x| fderiv ℝ f x ≠ 0})) = 0 := by
 apply measure_image_eq_zero_of_local
 rintro x ⟨⟨p, k⟩, l⟩
 obtain ⟨q, v⟩ : ∃ q, fderiv ℝ f x q ≠ 0 := by by_contra! m; exact l (DFunLike.ext _ _ m)
 obtain ⟨A, T⟩ := SeparatingDual.exists_eq_one (R := ℝ) v
 let φ := A ∘ f
 have j : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ φ y := mem_of_superset (o.mem_nhds p) (fun y r=> A.contDiff.contDiffAt.comp y (s y r))
 have V : fderiv ℝ φ x ≠ 0 := by
    intro L
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    exact T ▸ DFunLike.congr_fun ((A.hasFDerivAt.comp x ((s _ p).differentiableAt (by simp)).hasFDerivAt).fderiv.symm.trans L) q
 obtain ⟨b⟩ := exists_submersionChart j V
 let K := Kernel (fderiv ℝ φ x)
 let G := Kernel (A : F →L[ℝ] ℝ)
 obtain ⟨e, r⟩ := exists_equiv_prod_kernel A (fun l => (show False from by rw [l] at T; exact zero_ne_one T))

 let : MeasurableSpace (Kernel (A:F→L[ℝ]ℝ)) := borel _
 let : BorelSpace (Kernel (A:F→L[ℝ]ℝ)) := ⟨rfl⟩
 let m := b.chart
 let g : ℝ×K → ℝ×G := e ∘ f ∘ m.symm
 have Q := m.map_source b.mem_source
 have t : Tendsto m.symm (𝓝 (m x)) (𝓝 x) := by
   simpa [ContinuousAt, m.left_inv b.mem_source] using m.continuousAt_symm Q
 have α : ∀ᶠ v in 𝓝 (m x), v∈m.target ∧ m.symm v ∈ U ∧ ContDiffAt ℝ ∞ m.symm v :=
      Filter.Eventually.and (m.open_target.mem_nhds Q) ((t.eventually (o.eventually_mem p)).and b.smooth_inverse_near)
 obtain ⟨W, z, Z, d⟩ := mem_nhds_iff.mp α
 have B (v) (k : v ∈ W) : ContDiffAt ℝ ∞ g v := e.contDiff.contDiffAt.comp v ((s _ (z k).2.1).comp v (z k).2.2)
 let ν := Measure.map e μ
 have R : ν (g '' criticalPoints g W) = 0 := by
   apply measure_criticalValues_of_preserves_fst (H K (Kernel (A:F→L[ℝ]ℝ)) (finrank_kernel_lt V)) g W Z B
   intro x k
   change (e (f (m.symm x))).1 = x.1
   rw [r _]; change φ (m.symm x) = _
   rw [← b.fst_eq (m.symm x), show b.chart (m.symm x) = x from m.right_inv (z k).1]
 let Y := m.source ∩ m ⁻¹' W
 have j : Y ∈ 𝓝 x := inter_mem (m.open_source.mem_nhds b.mem_source) ((m.continuousAt b.mem_source) (Z.mem_nhds d))
 refine ⟨Y, j,?_⟩
 change Measure.map (e.toHomeomorph.toMeasurableEquiv) μ _ = _ at R
 rw [MeasurableEquiv.map_apply] at R
 refine measure_mono_null ?_ R
 rintro _ ⟨y, ⟨⟨t, w⟩, ⟨⟨a, k⟩, q⟩⟩, rfl⟩
 refine ⟨m y, ⟨w,?_⟩,?_⟩
 · intro K; apply k
   have μ' : ContDiffAt ℝ ∞ (⇑(m.symm)) (m y) := (z w).2.2
   rintro u
   obtain ⟨l, L⟩ := K (e u)
   have A := (z w).2.1
   have P : HasFDerivAt g _ (m y) := e.toContinuousLinearMap.hasFDerivAt.comp (m y) (((s _ A).differentiableAt (by simp)).hasFDerivAt.comp (m y) (μ'.differentiableAt (by simp)).hasFDerivAt)
   rw [P.fderiv] at L; simp only [ContinuousLinearMap.comp_apply] at L
   rw [m.left_inv t] at L
   exact ⟨_, e.injective L⟩
 · dsimp[g]; rw[m.left_inv t]

nonrec theorem sard_property : SardProperty E F := by
 let n := finrank ℝ E
 suffices H : ∀ n, ∀ (L : Type u) (G : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G], finrank ℝ L = n → SardProperty L G from H _ E F rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro L G _ _ _ _ _ _ _ _ r f U o h
   cases subsingleton_or_nontrivial G
   · intro μ m
     have : criticalPoints f U =∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x v => v.2 (fun y => ⟨x-x, Subsingleton.elim _ _⟩))
     simp[this]
   intro μ inst
   have A := measure_image_rank_zero μ o h (fun K _ _ _ l => ih _ (l.trans_le (le_of_eq r)) K G rfl)
   have B := measure_criticalValues_positive_rank μ f U o h (fun K T _ _ _ _ _ _ _ _ l => ih _ (l.trans_le (le_of_eq r)) K T rfl)
   refine measure_mono_null ?_ (measure_union_null A B)
   rintro _ ⟨x, m, rfl⟩
   by_cases v : fderiv ℝ f x = 0
   exact Or.inl ⟨x, ⟨m.1, v⟩, rfl⟩
   exact Or.inr ⟨x, ⟨m, v⟩, rfl⟩
/-- Morse-Sard, **arbitrary** finite dimensions, no measurability of the bad set assumed
(f may be specified only on open chart). Parametric transversality generality back-end. -/
theorem measure_criticalValues (f : E → F) (S : Set E) (o : IsOpen S)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
      μ (f '' (S ∩ {x| ¬ Surjective (fderiv ℝ f x)})) = 0 := sard_property _ S o k μ
end Analysis.Sard

end

end

end OAI
