module

public import OAI.Analysis.Sard.SubmersionChart
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! The rank-zero case of Sard's theorem by stratification by order of vanishing. -/

namespace OAI

@[expose] public section
open Set Function Filter Module MeasureTheory Measure
open scoped ContDiff Topology
noncomputable section
namespace Analysis.Sard
universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (μ : Measure F) [IsAddHaarMeasure μ]
abbrev criticalPoints (f : E → F) (U : Set E) := U ∩ {x| ¬Surjective (fderiv ℝ f x)}
def SardProperty (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] : Prop :=
    ∀ (f : E → F) (U : Set E), IsOpen U → (∀ x ∈ U, ContDiffAt ℝ ∞ f x) → ∀ (μ : Measure F) [IsAddHaarMeasure μ], μ (f '' criticalPoints f U) = 0
include μ in
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F]
    [μ.IsAddHaarMeasure] in
lemma measure_image_eq_zero_of_local {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] (f : A → F) (S : Set A)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, μ (f '' (U ∩ S)) = 0) : μ (f '' S) = 0 := by
  choose U p m using fun x : S => h x x.2
  obtain ⟨K, c, r⟩ := countable_cover_nhds (fun x : S => show Subtype.val ⁻¹' (U x) ∈ 𝓝 x from
      continuous_subtype_val.continuousAt (p x))
  have := c.to_subtype
  refine measure_mono_null (t := ⋃ x : K, f '' (U x.1 ∩ S)) ?_ (measure_iUnion_null fun x => m x.1)
  rintro _ ⟨x, g, rfl⟩
  obtain ⟨i, h, k⟩ := mem_iUnion₂.mp (show (⟨x, g⟩ : S) ∈ ⋃ x ∈ K, Subtype.val ⁻¹' U x from r ▸ trivial)
  exact mem_iUnion.mpr ⟨⟨i, h⟩, x, ⟨k, g⟩, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma exists_regular_component (f : E → F) {m x}
    (c : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ f y) (p : iteratedFDeriv ℝ (m+1) f x ≠ 0) :
    ∃ φ : E→ℝ, (∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ φ y) ∧ fderiv ℝ φ x≠0 ∧ ∀ s, iteratedFDeriv ℝ m f s=0 → φ s=0 := by
 have d := fderiv_iteratedFDeriv (n := m) (f := f) (𝕜 := ℝ)
 let g := iteratedFDeriv ℝ m f
 have u : fderiv ℝ g x ≠ 0 := by
   unfold g
   rw [d, Function.comp_apply]
   intro k; exact p ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).map_eq_zero_iff.mp k)
 obtain ⟨q, v⟩ : ∃ v, fderiv ℝ g x v ≠ 0 := by
   by_contra! m; exact u (DFunLike.ext _ _ m)
 obtain ⟨Q, p⟩ := SeparatingDual.exists_eq_one (R := ℝ) v
 have C : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y := by
   apply c.mono
   intro y C; apply C.iteratedFDeriv_right
   change (↑(⊤: ℕ∞) : WithTop ℕ∞)+ ↑(m : ℕ∞) ≤ _; rw [← WithTop.coe_add]; exact_mod_cast (le_top)
 refine ⟨Q ∘ g, C.mono (fun x y => ?_),?_,?_⟩
 · exact Q.contDiff.contDiffAt.comp _ y
 · intro j
   have h := Q.hasFDerivAt.comp x ((C.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
   have h : Q (fderiv ℝ g x q) = 0 := by
     exact DFunLike.congr_fun (h.fderiv.symm.trans j) q
   exact one_ne_zero (p.symm.trans h)
 intro s q; change Q (iteratedFDeriv ℝ m f s) = _; rw [q, map_zero]

set_option backward.isDefEq.respectTransparency false in
lemma measure_image_flat_stratum [Nontrivial F] {U : Set E} (o : IsOpen U) (f : E → F)
    (c : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G], finrank ℝ G < finrank ℝ E → SardProperty G F) (n : ℕ) : μ (f '' (U ∩ (flatPoints f n \ flatPoints f (n+1)))) = 0 := by
 classical
 apply measure_image_eq_zero_of_local
 rintro x ⟨p, h, nv⟩
 dsimp [flatPoints] at h nv
 have N : iteratedFDeriv ℝ (n+1+1) f x ≠ 0 := by
   intro v; apply nv; intro i w; rcases w.eq_or_lt with rfl | l
   exact v
   exact h _ (by omega)
 have R := (o.mem_nhds p)
 have S : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := mem_of_superset R fun _ h=> c _ h
 obtain ⟨φ, k, j, l⟩ := exists_regular_component f S N
 obtain ⟨B⟩ := exists_submersionChart k j
 let G := Kernel (fderiv ℝ φ x)
 let e := B.chart
 let g := fun y : G => e.symm ((0 : ℝ), y)
 have T (v : E) (r : v ∈ flatPoints f n) : (e v).1 = 0 := (B.fst_eq v).trans (l v (r n le_rfl))
 have i : x ∈ e.source := B.mem_source
 let u := (e x).2
 let m : ((0 : ℝ), u) = e x := Prod.ext (T x (show x ∈ flatPoints f n from h)).symm rfl
 have w : g u = x := by change e.symm ((0 : ℝ), u) = x; rw[m]; exact e.left_inv i
 have cont : ContinuousAt (fun y : G => ((0 : ℝ), y)) u := continuousAt_const.prodMk continuousAt_id
 have t : Tendsto g (𝓝 u) (𝓝 x) := by
   have D : ContinuousAt g u := ((e.continuousAt_symm (show ((0 : ℝ), u) ∈ e.target from m.symm ▸ e.map_source i)).comp cont)
   exact ((congrArg (fun y : E => Tendsto g (𝓝 u) (𝓝 y)) w).mp D)
 have smooth : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ g y ∧ g y ∈ U := by
   filter_upwards [cont.eventually (show ∀ᶠ w in 𝓝 ((0:ℝ),u),ContDiffAt ℝ ∞ e.symm w from m.symm ▸ B.smooth_inverse_near),t.eventually (o.eventually_mem p)] with y q r using ⟨q.comp y (contDiffAt_const.prodMk contDiffAt_id),r⟩
 obtain ⟨V, a, V', u'⟩ := mem_nhds_iff.mp smooth
 let W := f ∘ g
 have Vh := H G (finrank_kernel_lt j) W V V' (fun z k => ((c _ (a k).2).comp _ (a k).1)) μ
 refine ⟨e.source ∩ (fun y : E => (e y).2) ⁻¹' V, inter_mem (e.open_source.mem_nhds i) ((e.continuousAt i).snd (V'.mem_nhds u')), measure_mono_null ?_ Vh⟩
 rintro _ ⟨z, ⟨⟨t, k⟩, r⟩, rfl⟩
 have S : g (e z).2 = z := by
   unfold g
   rw [show ((0 : ℝ), (e z).2) = e z from Prod.ext (T z r.2.1).symm rfl, e.left_inv t]
 refine ⟨(e z).2, ⟨k,?_⟩, congrArg f S⟩
 intro L
 have d : fderiv ℝ f z = 0 := norm_eq_zero.mp (show _ from (norm_iteratedFDeriv_one f).symm.trans (norm_eq_zero.mpr (r.2.1 0 (by omega))))
 have w : fderiv ℝ W (e z).2 = 0 := by
   rw [show W = f ∘ g from rfl, fderiv_comp _ ((c _ (a k).2).differentiableAt (by simp)) ((a k).1.differentiableAt (by simp))]
   rw [S, d]; simp
 obtain ⟨y, h⟩ := _root_.exists_ne (0 : F)
 obtain ⟨u, v⟩ := L y; rw [w] at v; exact h v.symm

lemma measure_image_rank_zero [Nontrivial F] {f : E → F} {U : Set E} (o : IsOpen U)
    (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (H : ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G], finrank ℝ G < finrank ℝ E → SardProperty G F) : μ (f '' (U ∩ {x|fderiv ℝ f x = 0})) = 0 := by
 suffices V : ∀ n ≤ finrank ℝ E+1, μ (f '' (U ∩ flatPoints f n)) = 0 by
    apply measure_mono_null _ (V 0 (Nat.zero_le _)); apply image_mono
    rintro x ⟨i, p⟩
    refine ⟨i, fun j k => ?_⟩
    rcases Nat.eq_zero_of_le_zero k with rfl
    apply norm_eq_zero.mp
    exact (norm_iteratedFDeriv_one _).trans (norm_eq_zero.mpr p)
 suffices M : ∀ n, μ (f '' (U ∩ flatPoints f (n+1))) = 0 → μ (f '' (U ∩ flatPoints f n)) = 0 by
   intro k h
   refine Nat.decreasingInduction' (P := fun i => μ (f '' (U ∩ flatPoints f i)) = 0) ?_ h ?_
   · intros; apply M; assumption
   exact measure_image_flatPoints o s μ
 intro n m
 apply measure_mono_null _ (measure_union_null (measure_image_flat_stratum μ o f s H n) m)
 rintro _ ⟨x, ⟨u, c⟩, rfl⟩
 by_cases y : x ∈ flatPoints f (n+1)
 exact Or.inr ⟨x, ⟨u, y⟩, rfl⟩
 exact Or.inl ⟨x, ⟨u, c, y⟩, rfl⟩
end Analysis.Sard

end

end

end OAI
