module

public import OAI.Analysis.Nonarchimedean.Tensor.Seminorm
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tensor rank

* `rank`: tensor rank (minimal number of pure tensors).
* `zero_of_norm_zero`: ultrametric projective tensor seminorm separates points
  over a complete field.
* `exists_limit_of_bounded_rank` proves completeness for tensors of rank at most
  `r` when both spaces are Banach.

For completeness, after reducing to spaces of countable type, we exploit availability
of enough continuous linear forms to find a persistent pivot. Schur complements then
drop the rank, letting us reconstruct a limit inductively.
-/

public section

noncomputable section
open scoped TensorProduct
open Module OAI.Analysis.Nonarchimedean.NormedSpace

namespace OAI.Analysis.Nonarchimedean.Tensor

section Algebraic

variable {K X Y ι : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def sliceLeft (f : X →ₗ[K] K) : X ⊗[K] Y →ₗ[K] Y :=
  (TensorProduct.lid K Y).toLinearMap ∘ₗ f.rTensor _

def sliceRight (g : Y →ₗ[K] K) : X ⊗[K] Y →ₗ[K] X :=
  (TensorProduct.rid K X).toLinearMap ∘ₗ g.lTensor _

theorem sliceLeft_tmul (f : X →ₗ[K] K) (x : X) (y : Y) : sliceLeft f (x ⊗ₜ[K] y) = f x • y := by
  simp [sliceLeft]

theorem sliceRight_tmul (g : Y →ₗ[K] K) (x : X) (y : Y) : sliceRight g (x ⊗ₜ[K] y) = g y • x := by
  simp [sliceRight]

theorem slice_swap (f : X →ₗ[K] K) (g : Y →ₗ[K] K) (z : X ⊗[K] Y) :
    g (sliceLeft f z) = f (sliceRight g z) := by
  induction z with
  | tmul => simp [sliceLeft_tmul, sliceRight_tmul, mul_comm]
  | add _ _ h h' => simp only [map_add, h, h']

theorem ext_sliceRight {z z' : X ⊗[K] Y} (h : ∀ g, sliceRight g z = sliceRight g z') : z = z' := by
  classical
  let b := Module.Free.chooseBasis K Y
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h _

def leftSupport (z : X ⊗[K] Y) : Submodule K X :=
  Submodule.span K (Set.range fun g => sliceRight g z)

theorem slice_mem (g : Y →ₗ[K] K) (z : X ⊗[K] Y) : sliceRight g z ∈ leftSupport z :=
  Submodule.subset_span ⟨g, rfl⟩

theorem leftSupport_le {z : X ⊗[K] Y} {S : Submodule K X}
    (h : ∀ g, sliceRight g z ∈ S) : leftSupport z ≤ S :=
  Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact h g)

variable (K) in
theorem leftSupport_le_span [Fintype ι] (x : ι → X) (y : ι → Y) :
    leftSupport (∑ i, x i ⊗ₜ[K] y i) ≤ Submodule.span K (Set.range x) := by
  refine leftSupport_le fun g => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [sliceRight_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

instance leftSupport_finite (z : X ⊗[K] Y) : Module.Finite K (leftSupport z) := by
  obtain ⟨_, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have := Module.Finite.span_of_finite K (Set.finite_range x)
  exact Submodule.finiteDimensional_of_le (leftSupport_le_span K x y)

/-- The dimension of the span of the right slices of a tensor. This is the minimum
number of pure tensors needed to express it by `rank_le_card` and `exists_sum_tmul_rank`. -/
@[expose] def rank (z : X ⊗[K] Y) : ℕ := finrank K (leftSupport z)

variable (K) in
theorem rank_le_card [Fintype ι] (x : ι → X) (y : ι → Y) :
    rank (∑ i, x i ⊗ₜ[K] y i) ≤ Fintype.card ι := by
  have := Module.Finite.span_of_finite K (Set.finite_range x)
  exact (Submodule.finrank_mono (leftSupport_le_span K x y)).trans (finrank_range_le_card x)

theorem eq_basis_sum (z : X ⊗[K] Y) [Fintype ι] (b : Basis ι K (leftSupport z)) (f : ι → X →ₗ[K] K)
    (hf : ∀ i x, f i x.val = b.coord i x) :
    z = ∑ i, (b i : X) ⊗ₜ[K] sliceLeft (f i) z := by
  refine ext_sliceRight fun g => ?_
  let a : leftSupport z := ⟨_, slice_mem g z⟩
  simp only [map_sum, sliceRight_tmul, slice_swap]
  change a.val = ∑ i, f i a.val • (b i).val
  simp_rw [hf]
  simpa only [Basis.coord_apply, Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg (leftSupport z).subtype (b.sum_repr a).symm

theorem exists_basis_sum (z : X ⊗[K] Y) [Fintype ι] (b : Basis ι K (leftSupport z)) :
    ∃ y : ι → Y, z = ∑ i, (b i : X) ⊗ₜ[K] y i := by
  choose f hf using fun i => (b.coord i).exists_extend
  exact ⟨_, eq_basis_sum z b f (fun i x => LinearMap.congr_fun (hf i) x)⟩

theorem exists_sum_tmul_rank (z : X ⊗[K] Y) :
    ∃ (x : Fin (rank z) → X) (y : Fin (rank z) → Y), z = ∑ i, x i ⊗ₜ[K] y i :=
  ⟨_, exists_basis_sum z (Module.finBasis ..)⟩

theorem rank_zero : rank (0 : X ⊗[K] Y) = 0 := by
  simpa using rank_le_card K (0 : Fin 0 → X) (0 : Fin 0 → Y)

theorem zero_of_rank_zero {z : X ⊗[K] Y} (h : rank z = 0) : z = 0 := by
  obtain ⟨x, y, h'⟩ := h ▸ exists_sum_tmul_rank z
  simpa using h'

theorem rank_map_le {X' Y' : Type*}
    [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']
    (f : X →ₗ[K] X') (g : Y →ₗ[K] Y') (z : X ⊗[K] Y) :
    rank (TensorProduct.map f g z) ≤ rank z := by
  obtain ⟨x, y, h⟩ := exists_sum_tmul_rank z
  conv_lhs => rw [h, map_sum]; simp only [TensorProduct.map_tmul]
  simpa only [Fintype.card_fin] using rank_le_card K (fun i => f (x i)) (fun i => g (y i))

theorem rank_add_tmul_le (z : X ⊗[K] Y) (u : X) (v : Y) :
    rank (z + u ⊗ₜ[K] v) ≤ rank z + 1 := by
  obtain ⟨x, y, h⟩ := exists_sum_tmul_rank z
  conv_lhs => rw [add_comm, h]
  simpa [Fin.sum_univ_succ] using rank_le_card K
    (Fin.cons u x : Fin _ → X) (Fin.cons v y : Fin _ → Y)

/-- Rank drops on taking a Schur complement. -/
theorem rank_schurComplement_lt (z : X ⊗[K] Y) (f : X →ₗ[K] K) (g : Y →ₗ[K] K) (ha : g (sliceLeft f z) ≠ 0) :
    rank (z - sliceRight g z ⊗ₜ[K] ((g (sliceLeft f z))⁻¹ • sliceLeft f z)) < rank z := by
  apply Submodule.finrank_lt_finrank_of_lt
  rw [slice_swap] at ha ⊢
  let a := sliceRight g z
  let w := z - a ⊗ₜ[K] ((f a)⁻¹ • sliceLeft f z)
  change leftSupport w < leftSupport z
  have hz : sliceLeft f w = 0 := by
    rw [show w = _ - _ from rfl, map_sub, sliceLeft_tmul, smul_inv_smul₀ ha, sub_self]
  have hk : leftSupport w ≤ LinearMap.ker f := leftSupport_le fun g' => by
    rw [LinearMap.mem_ker, ← slice_swap, hz, map_zero]
  refine lt_of_le_not_ge (leftSupport_le fun g' => ?_) (fun he => ha (hk (he (slice_mem g z))))
  rw [show w = _ - _ from rfl, map_sub, sliceRight_tmul]
  exact Submodule.sub_mem _ (slice_mem _ _) (Submodule.smul_mem _ _ (slice_mem _ _))

end Algebraic

open Filter Topology

variable {K X Y : Type*} [NormedField K]
  [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y]

variable (K) in
theorem tendsto_tmul {α : Type*} {l : Filter α} {x : α → X} {y : α → Y} {u : X} {v : Y}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) :
    Tendsto (fun a => x a ⊗ₜ[K] y a) l (𝓝 (u ⊗ₜ[K] v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun a => ‖x a - u‖ * ‖y a‖ + ‖u‖ * ‖y a - v‖) l (𝓝 0) := by
    simpa using ((hx.sub_const u).norm.mul hy.norm).add
      (tendsto_const_nhds (x := ‖u‖) |>.mul (hy.sub_const v).norm)
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h
  refine (dist_triangle _ (u ⊗ₜ[K] y a) _).trans ?_
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]
  exact add_le_add (norm_tmul_le ..) (norm_tmul_le ..)

theorem norm_sliceLeft [IsUltrametricDist Y] (f : X →ₗ[K] K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c * ‖x‖) (z : X ⊗[K] Y) : ‖sliceLeft f z‖ ≤ c * ‖z‖ :=
  norm_bound_of_tmul _ hc (by
    intro x y
    rw [sliceLeft_tmul, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)) z

theorem norm_sliceRight [IsUltrametricDist X] (g : Y →ₗ[K] K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ‖g y‖ ≤ c * ‖y‖) (z : X ⊗[K] Y) : ‖sliceRight g z‖ ≤ c * ‖z‖ :=
  norm_bound_of_tmul _ hc (by
    intro x y
    rw [sliceRight_tmul, norm_smul, mul_comm ‖x‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)) z

variable (K X) in
private def HasCountableType : Prop :=
  ∃ s : Set X, s.Countable ∧ Dense (Submodule.span K s : Set X)

section Countable

variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist X]

private theorem decomp_bounded (hX : HasCountableType K X) (z : X ⊗[K] Y) :
    ∃ (x : Fin (rank z) → X) (f : Fin (rank z) → X →ₗ[K] K),
      z = ∑ i, x i ⊗ₜ[K] sliceLeft (f i) z ∧
      ∀ i, ∃ c, 0 ≤ c ∧ (∀ u, ‖f i u‖ ≤ c * ‖u‖) ∧ ‖x i‖ * c = 4 := by
  have two : (1 : ℝ) < 2 := by norm_num
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K (leftSupport z) two
  have pos (i) : 0 < ‖b i‖ := norm_pos_iff.mpr (b.ne_zero i)
  obtain ⟨s, hs, hd⟩ := hX
  have hcoord (i) (u : leftSupport z) : ‖b.coord i u‖ ≤ (2 / ‖b i‖) * ‖u‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pos i), Basis.coord_apply]
    exact hb.bound_repr u i
  choose f hf hc using fun i => exists_extension_of_countable_span _ (by positivity) (hcoord i) hs
    (hd.mono (SetLike.coe_subset_coe.mpr le_sup_right)) two
  refine ⟨_, f, eq_basis_sum z b f hf, fun i => ⟨_, by positivity, hc i, ?_⟩⟩
  change ‖b i‖ * _ = 4
  rw [← mul_div_assoc, mul_div_cancel₀ _ (pos i).ne']
  norm_num

variable [IsUltrametricDist Y]

private theorem zero_of_countableType (hX : HasCountableType K X) (z : X ⊗[K] Y) (hz : ‖z‖ = 0) : z = 0 := by
  obtain ⟨x, f, h, hf⟩ := decomp_bounded hX z
  refine h.trans (Finset.sum_eq_zero fun i _ => ?_)
  obtain ⟨c, hc, hi, -⟩ := hf i
  have hi' := norm_sliceLeft _ hc hi z
  rw [hz, mul_zero, norm_le_zero_iff] at hi'
  rw [hi', TensorProduct.tmul_zero]

private theorem persistent [CompleteSpace Y] (hX : HasCountableType K X) (z : ℕ → X ⊗[K] Y)
    (hz : CauchySeq z) (hne : ¬ Tendsto z atTop (𝓝 0)) :
    ∃ (f : X →ₗ[K] K) (c : ℝ), 0 ≤ c ∧ (∀ u, ‖f u‖ ≤ c * ‖u‖) ∧
      ∃ y ≠ 0, Tendsto (fun n => sliceLeft f (z n)) atTop (𝓝 y) := by
  by_contra! h
  apply hne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz (ε / 5) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  obtain ⟨x, f, he, hf⟩ := decomp_bounded hX (z n)
  rw [he]
  refine lt_of_le_of_lt ?_ (show 4 * (ε / 5) < ε by linarith)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
  · positivity
  intro i _
  obtain ⟨c, hc, hi, hc'⟩ := hf i
  rw [← hc', mul_assoc]
  refine (norm_tmul_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((AddMonoidHomClass.lipschitz_of_bound
    _ _ (norm_sliceLeft _ hc hi)).uniformContinuous.comp_cauchySeq hz)
  have hy0 : y = 0 := Classical.byContradiction fun hne => h _ _ hc hi y hne hy
  rw [← dist_zero_right, ← hy0]
  apply le_of_tendsto (tendsto_const_nhds.dist hy)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [Function.comp_apply, dist_eq_norm_sub, ← map_sub]
  refine (norm_sliceLeft _ hc hi _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← dist_eq_norm_sub]
  exact (hN n hn m hm).le

private theorem separates (hX : HasCountableType K X) (x : X) (hne : x ≠ 0) :
    ∃ (f : X →ₗ[K] K) (c : ℝ), 0 ≤ c ∧ (∀ u, ‖f u‖ ≤ c * ‖u‖) ∧ f x ≠ 0 := by
  by_contra! h
  obtain ⟨_, f, he, hf⟩ := decomp_bounded hX (x ⊗ₜ[K] (1 : K))
  have zero : x ⊗ₜ[K] (1 : K) = 0 := he.trans (Finset.sum_eq_zero fun i _ => by
    obtain ⟨c, hc, hi, -⟩ := hf i
    rw [sliceLeft_tmul, h _ _ hc hi, zero_smul, TensorProduct.tmul_zero])
  apply hne
  simpa using congrArg (TensorProduct.rid K X) zero

private theorem limit_of_countableType [CompleteSpace X] [CompleteSpace Y]
    (hX : HasCountableType K X) (hY : HasCountableType K Y)
    (z : ℕ → X ⊗[K] Y) (hz : CauchySeq z) (r : ℕ) (hr : ∀ᶠ n in atTop, rank (z n) ≤ r) :
    ∃ w, rank w ≤ r ∧ Tendsto z atTop (𝓝 w) := by
  induction r generalizing z with
  | zero =>
    refine ⟨0, rank_zero.le, tendsto_const_nhds.congr' ?_⟩
    exact hr.mono fun n hn => (zero_of_rank_zero (Nat.eq_zero_of_le_zero hn)).symm
  | succ r ih =>
    by_cases hne : Tendsto z atTop (𝓝 0)
    · exact ⟨_, by simp [rank_zero], hne⟩
    obtain ⟨f, -, -, -, y, hy0, hy⟩ := persistent hX z hz hne
    obtain ⟨g, c, hc, hg, hgy⟩ := separates hY y hy0
    have ha : Tendsto (fun n => g (sliceLeft f (z n))) atTop (𝓝 (g y)) :=
      ((AddMonoidHomClass.lipschitz_of_bound _ _ hg).continuous.tendsto y).comp hy
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((AddMonoidHomClass.lipschitz_of_bound _ _
      (norm_sliceRight _ hc hg)).uniformContinuous.comp_cauchySeq hz)
    let p (n) := sliceRight g (z n) ⊗ₜ[K] ((g (sliceLeft f (z n)))⁻¹ • sliceLeft f (z n))
    have hp : Tendsto p atTop (𝓝 (x ⊗ₜ[K] ((g y)⁻¹ • y))) :=
      tendsto_tmul K hx ((ha.inv₀ hgy).smul hy)
    have hz' : CauchySeq (fun n => z n - p n) :=
      uniformContinuous_sub.comp_cauchySeq (hz.prodMk hp.cauchySeq)
    obtain ⟨w, hw, ht⟩ := ih _ hz' (by
      filter_upwards [hr, ha.eventually_ne hgy] with n hrn hn
      exact Nat.lt_succ_iff.mp ((rank_schurComplement_lt _ _ _ hn).trans_le hrn))
    refine ⟨w + x ⊗ₜ[K] ((g y)⁻¹ • y), (rank_add_tmul_le ..).trans (Nat.succ_le_succ hw), ?_⟩
    simpa using ht.add hp

end Countable

variable (K) in
private theorem exists_submodule_countableType {ι : Type*} [Countable ι] (x : ι → X) :
    ∃ S : Submodule K X, IsClosed (S : Set X) ∧ HasCountableType K S ∧ ∀ i, x i ∈ S := by
  let V := Submodule.span K (Set.range x)
  let S := V.topologicalClosure
  have hx (i) : x i ∈ S := V.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
  let x' : ι → S := fun i => ⟨_, hx i⟩
  refine ⟨S, V.isClosed_topologicalClosure, ⟨_, Set.countable_range x', ?_⟩, hx⟩
  refine IsInducing.subtypeVal.dense_iff.mpr fun y => ?_
  change y.val ∈ closure (Submodule.map S.subtype (Submodule.span K (Set.range x')) : Set X)
  rw [Submodule.map_span, ← Set.range_comp]
  exact y.property

private theorem reduce_to_countableType (z : ℕ → X ⊗[K] Y) :
    ∃ (S : Submodule K X) (T : Submodule K Y), IsClosed (S : Set X) ∧ IsClosed (T : Set Y) ∧
      HasCountableType K S ∧ HasCountableType K T ∧ ∃ z' : ℕ → S ⊗[K] T,
        TensorProduct.map S.subtype T.subtype ∘ z' = z ∧
        ∀ n, rank (z' n) ≤ rank (z n) := by
  choose x y he using fun n => exists_sum_tmul_rank (z n)
  obtain ⟨S, hS, hS', hx⟩ := exists_submodule_countableType K (Sigma.uncurry x)
  obtain ⟨T, hT, hT', hy⟩ := exists_submodule_countableType K (Sigma.uncurry y)
  let x' (n) (i) : S := ⟨x n i, hx ⟨n, i⟩⟩
  let y' (n) (i) : T := ⟨y n i, hy ⟨n, i⟩⟩
  refine ⟨_, _, hS, hT, hS', hT', fun n => ∑ i, x' n i ⊗ₜ[K] y' n i, ?_, fun n => ?_⟩
  · funext n
    simp only [Function.comp_apply, map_sum, TensorProduct.map_tmul]
    exact (he n).symm
  · simpa only [Fintype.card_fin] using rank_le_card K (x' n) (y' n)

variable [IsUltrametricDist X] [IsUltrametricDist Y]

theorem isometry_subtype (S : Submodule K X) (T : Submodule K Y) :
    Isometry (TensorProduct.map S.subtype T.subtype) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_map _ _ Subtype.val_injective Subtype.val_injective
    (fun _ => rfl) (fun _ => rfl))

variable [IsUltrametricDist K] [CompleteSpace K]

/-- The ultrametric tensor seminorm separates over a complete base. -/
theorem zero_of_norm_zero (z : X ⊗[K] Y) (hz : ‖z‖ = 0) : z = 0 := by
  obtain ⟨S, T, -, -, hS, -, z', he, -⟩ := reduce_to_countableType (fun _ => z)
  have h : TensorProduct.map S.subtype T.subtype (z' 0) = z := congrFun he 0
  have h' : ‖z' 0‖ = 0 := by
    rwa [← (isometry_subtype S T).norm_map_of_map_zero (map_zero _), h]
  rw [← h, zero_of_countableType hS _ h', map_zero]

/-- Completeness for tensors of bounded rank. -/
theorem exists_limit_of_bounded_rank [CompleteSpace X] [CompleteSpace Y] (z : ℕ → X ⊗[K] Y)
    (hz : CauchySeq z) (r : ℕ) (hr : ∀ᶠ n in atTop, rank (z n) ≤ r) :
    ∃ w, rank w ≤ r ∧ Tendsto z atTop (𝓝 w) := by
  obtain ⟨S, T, hS, hT, hS', hT', z', rfl, he⟩ := reduce_to_countableType z
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have : CompleteSpace T := hT.isComplete.completeSpace_coe
  have hi := isometry_subtype S T
  have hz' : CauchySeq z' := by
    rw [CauchySeq, ← hi.isUniformInducing.cauchy_map_iff, map_map]
    exact hz
  obtain ⟨w, hw, ht⟩ := limit_of_countableType hS' hT' _ hz' r (hr.mono (fun n => (he n).trans))
  exact ⟨_, (rank_map_le ..).trans hw, (hi.continuous.tendsto w).comp ht⟩

end OAI.Analysis.Nonarchimedean.Tensor
