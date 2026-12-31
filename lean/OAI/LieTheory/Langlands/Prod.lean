module

public import OAI.LieTheory.Langlands.Local
public import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth plots for products, embeddings and quotients
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable [IsMatrixLie G] [IsMatrixLie H] {x : E}

lemma PlotAt.fst {p : E → G × H} (hp : PlotAt n p x) :
    PlotAt n (fun y => (p y).1) x :=
  hp.map (ContinuousMonoidHom.fst G H)

lemma PlotAt.snd {p : E → G × H} (hp : PlotAt n p x) :
    PlotAt n (fun y => (p y).2) x :=
  hp.map (ContinuousMonoidHom.snd G H)

lemma PlotAt.prodMk {p : E → G} {q : E → H} (hp : PlotAt n p x) (hq : PlotAt n q x) :
    PlotAt n (fun y => (p y, q y)) x := by
  refine ((hp.map (ContinuousMonoidHom.inl G H)).mul
    (hq.map (ContinuousMonoidHom.inr G H))).congr_of_eventuallyEq ?_
  filter_upwards with y
  change _ = (p y * 1, 1 * q y)
  rw [mul_one, one_mul]

lemma plotAt_pi {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, IsMatrixLie (K i)]
    {p : E → ∀ i, K i} :
    PlotAt n p x ↔ ∀ i, PlotAt n (fun y => p y i) x := by
  refine ⟨fun h i => h.map ⟨Pi.evalMonoidHom K i, continuous_apply i⟩, ?_⟩
  intro h
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, PlotAt n (fun y i => if i ∈ s then p y i else 1) x by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact plotAt_const _
  | @insert i s hi ih =>
    let f : K i →ₜ* ∀ j, K j := {
      toFun := Pi.mulSingle i
      map_one' := Pi.mulSingle_one _
      map_mul' := Pi.mulSingle_mul _
      continuous_toFun := continuous_mulSingle _
    }
    refine (((h i).map f).mul ih).congr_of_eventuallyEq ?_
    filter_upwards with y
    ext j
    change _ = Pi.mulSingle i (p y i) j * _
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

/-! ### Embeddings -/

lemma plotAt_comp_embedding_iff (φ : G →ₜ* H) (hφ : IsEmbedding φ) {p : E → G} :
    PlotAt n (fun y => φ (p y)) x ↔ PlotAt n p x := by
  refine ⟨fun h => ?_, fun h => h.map φ⟩
  have hc : ContinuousAt p x := hφ.isInducing.tendsto_nhds_iff.mpr h.1
  refine ⟨hc, ?_⟩
  have ht : Tendsto (fun y => (p x)⁻¹ * p y) (𝓝 x) (𝓝 1) := by
    simpa only [ContinuousAt, inv_mul_cancel] using hc.const_mul (p x)⁻¹
  obtain ⟨L, hL⟩ := (LieAlg.map φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LieAlg.map_injective φ hφ.injective))
  refine (L.toContinuousLinearMap.contDiff.contDiffAt.comp x h.2).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually (eventually_log_map φ)] with y hy
  rw [Function.comp_apply, ← map_inv, ← map_mul, hy]
  exact (DFunLike.congr_fun hL _).symm

lemma plotAt_subgroup {S : Subgroup G} [IsMatrixLie S] {p : E → S} :
    PlotAt n p x ↔ PlotAt n (fun y => (p y : G)) x :=
  (plotAt_comp_embedding_iff ⟨S.subtype, continuous_subtype_val⟩
    IsEmbedding.subtypeVal).symm

/-- Testing smoothness after restriction to an open subgroup. -/
lemma isCAt_subgroup {S : Subgroup G} [IsMatrixLie S]
    {g : S} (hS : (S : Set G) ∈ 𝓝 (g : G)) {f : G → E} :
    IsCAt n (fun x : S => f x) g ↔ IsCAt n f (g : G) := by
  classical
  refine ⟨fun h => ?_, fun h =>
    h.comp_hom (φ := ⟨S.subtype, continuous_subtype_val⟩)⟩
  let p (X : LieAlg G) : S :=
    if hx : (g : G) * exp X ∈ S then ⟨_, hx⟩ else g
  have he : (fun X => (p X : G)) =ᶠ[𝓝 0] fun X => (g : G) * exp X := by
    filter_upwards [tendsto_coord _ hS] with X hX
    change (g : G) * exp X ∈ S at hX
    unfold p; rw [dite_eq_left hX]
  have hp : PlotAt n p 0 := plotAt_subgroup.mpr
    ((plotAt_coord ..).congr_of_eventuallyEq he)
  have hp0 : p 0 = g := Subtype.ext (by simpa using he.eq_of_nhds)
  rw [← hp0] at h
  refine (h.comp_plotAt hp).congr_of_eventuallyEq ?_
  filter_upwards [he] with X hX using congrArg f hX.symm

/-! ### Descent -/

lemma isCAt_comp_surjective_iff (φ : G →ₜ* H) (hφ : Function.Surjective φ)
    {g : G} {f : H → E} :
    IsCAt n (fun x => f (φ x)) g ↔ IsCAt n f (φ g) := by
  refine ⟨fun h => ?_, fun h => h.comp_hom⟩
  obtain ⟨L, hL⟩ := (LieAlg.map φ).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LieAlg.map_surjective φ hφ))
  have hp : PlotAt n (fun X => g * exp (L X)) 0 :=
    (plotAt_coord g _).comp (L.toContinuousLinearMap.contDiff.contDiffAt)
  refine (IsCAt.comp_plotAt (f := fun x => f (φ x)) (by simpa) hp).congr_of_eventuallyEq ?_
  filter_upwards with X
  have : LieAlg.map φ (L X) = X := DFunLike.congr_fun hL X
  rw [map_mul, ← exp_map, this]

lemma isC_comp_surjective_iff (φ : G →ₜ* H) (hφ : Function.Surjective φ)
    {f : H → E} :
    IsC n (fun x => f (φ x)) ↔ IsC n f := by
  simp_rw [isC_iff_isCAt, isCAt_comp_surjective_iff φ hφ]
  exact hφ.forall.symm

/-! ### Real line -/
attribute [local instance 100] LieRing.ofAssociativeRing

lemma isC_toAdd : IsC n (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := by
  intro t
  simp only [exp_real, toAdd_mul, toAdd_ofAdd]
  exact contDiff_const.add
    equivReal.toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff

lemma plotAt_ofAdd (t : ℝ) : PlotAt n Multiplicative.ofAdd t := by
  have h : ContDiff ℝ n (fun s => equivReal.symm s) :=
    equivReal.symm.toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff
  refine (plotAt_exp.comp (h.contDiffAt (x := t))).congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [exp_real, equivReal.apply_symm_apply]

lemma plotAt_real {p : E → Multiplicative ℝ} :
    PlotAt n p x ↔ ContDiffAt ℝ n (fun y => (p y).toAdd) x :=
  ⟨isC_toAdd.comp_plotAt, fun h => (plotAt_ofAdd _).comp h⟩

lemma isC_real {f : Multiplicative ℝ → E} :
    IsC n f ↔ ContDiff ℝ n (fun x => f (.ofAdd x)) :=
  ⟨fun h => contDiff_iff_contDiffAt.mpr fun _ => h.comp_plotAt (plotAt_ofAdd _),
    fun h => isC_toAdd.postcomp h⟩

end OAI.LieTheory.Langlands
