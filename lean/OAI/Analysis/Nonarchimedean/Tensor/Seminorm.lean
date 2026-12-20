module

public import OAI.Analysis.Nonarchimedean.Basic
public import OAI.Analysis.Nonarchimedean.NormedSpace.HahnBanach
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The ultrametric projective tensor seminorm
Opening scope `OAI.Analysis.Nonarchimedean.Tensor` gives `M ⊗[R] N` the ultrametric projective
seminorm. It is the infimum over all finite decompositions into pure tensors
of the largest product of the norms of the two factors.

* `norm_tmul_le` and `induction_lt` together characterize the seminorm.
* `exists_sum_tmul_of_norm_lt` gives decompositions realizing any strict upper
  bound for the projective seminorm.
* `norm_bound_of_tmul`: sufficient criterion for a map out of the tensor product to be
  bounded, in terms of bounds on pure tensors.
* Instances: besides `SeminormedAddCommGroup` and `IsUltrametricDist`, we get
  `SeminormedCommRing` on tensors of commutative algebras, and instances for action
  bounds inherited from the left factor.
-/

public section

noncomputable section
open scoped TensorProduct
open IsUltrametricDist

namespace OAI.Analysis.Nonarchimedean.Tensor

variable {R M N : Type*} [CommRing R]
  [SeminormedAddCommGroup M] [SeminormedAddCommGroup N] [Module R M] [Module R N]

-- The auxiliary predicate says a decomposition exists at a given bound.
private inductive HasBoundedDecomposition (r : ℝ) : M ⊗[R] N → Prop where
  | pure (m : M) (n : N) : ‖m‖ * ‖n‖ ≤ r → HasBoundedDecomposition r (m ⊗ₜ[R] n)
  | add {x y} : HasBoundedDecomposition r x → HasBoundedDecomposition r y → HasBoundedDecomposition r (x + y)

private theorem HasBoundedDecomposition.mono {r s : ℝ} {x : M ⊗[R] N}
    (h : HasBoundedDecomposition r x) (le : r ≤ s) :
    HasBoundedDecomposition s x := by
  induction h with
  | pure m n h => exact .pure m n (h.trans le)
  | add _ _ hx hy => exact .add hx hy

private theorem HasBoundedDecomposition.neg {r : ℝ} {x : M ⊗[R] N}
    (h : HasBoundedDecomposition r x) : HasBoundedDecomposition r (-x) := by
  induction h with
  | pure m n h =>
    rw [← TensorProduct.neg_tmul]
    exact .pure _ _ (by simpa)
  | add _ _ hx hy =>
    rw [neg_add]
    exact .add hx hy

private theorem hasBoundedDecomposition_zero : HasBoundedDecomposition 0 (0 : M ⊗[R] N) := by
  simpa using HasBoundedDecomposition.pure (R := R) (r := 0) (0 : M) (0 : N) (by simp)

private theorem exists_bounded_decomposition (x : M ⊗[R] N) : {r | HasBoundedDecomposition r x}.Nonempty := by
  change ∃ r, HasBoundedDecomposition r x
  induction x with
  | tmul m n => exact ⟨_, .pure m n le_rfl⟩
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨max r s, .add (hr.mono (le_max_left ..)) (hs.mono (le_max_right ..))⟩

private theorem HasBoundedDecomposition.nonneg {r : ℝ} {x : M ⊗[R] N}
    (h : HasBoundedDecomposition r x) : 0 ≤ r := by
  induction h with
  | pure m n h => exact (mul_nonneg (norm_nonneg m) (norm_nonneg n)).trans h
  | add _ _ h _ => exact h

private def projectiveSeminorm (x : M ⊗[R] N) : ℝ := sInf {r | HasBoundedDecomposition r x}

private theorem HasBoundedDecomposition.bound {r : ℝ} {x : M ⊗[R] N} (h : HasBoundedDecomposition r x) :
    projectiveSeminorm x ≤ r :=
  csInf_le ⟨0, fun _ h => HasBoundedDecomposition.nonneg h⟩ h

private theorem hasBoundedDecomposition_of_lt {r : ℝ} {x : M ⊗[R] N}
    (h : projectiveSeminorm x < r) : HasBoundedDecomposition r x := by
  obtain ⟨_, hs, lt⟩ := exists_lt_of_csInf_lt (exists_bounded_decomposition x) h
  exact HasBoundedDecomposition.mono hs lt.le

private theorem projectiveSeminorm_neg_le (x : M ⊗[R] N) : projectiveSeminorm (-x) ≤ projectiveSeminorm x :=
  le_csInf (exists_bounded_decomposition x) fun _ h => (HasBoundedDecomposition.neg h).bound

/-- The ultrametric projective tensor seminorm. -/
def seminorm : NonarchAddGroupSeminorm (M ⊗[R] N) where
  toFun := projectiveSeminorm
  map_zero' := hasBoundedDecomposition_zero.bound.antisymm
    (le_csInf (exists_bounded_decomposition _) fun _ h => HasBoundedDecomposition.nonneg h)
  neg' x := (projectiveSeminorm_neg_le x).antisymm (by simpa using projectiveSeminorm_neg_le (-x))
  add_le_max' x y := le_of_forall_gt_imp_ge_of_dense <| by
    intro r hr
    obtain ⟨hx, hy⟩ := max_lt_iff.mp hr
    exact ((hasBoundedDecomposition_of_lt hx).add (hasBoundedDecomposition_of_lt hy)).bound

scoped instance : SeminormedAddCommGroup (M ⊗[R] N) :=
  AddGroupSeminorm.toSeminormedAddCommGroup {
    toFun := seminorm
    map_zero' := map_zero _
    add_le' := map_add_le_add seminorm
    neg' := seminorm.neg' }

scoped instance : IsUltrametricDist (M ⊗[R] N) :=
  isUltrametricDist_of_forall_norm_add_le_max_norm seminorm.add_le_max'

variable (R) in
theorem norm_tmul_le (m : M) (n : N) :
    ‖m ⊗ₜ[R] n‖ ≤ ‖m‖ * ‖n‖ :=
  (HasBoundedDecomposition.pure m n le_rfl).bound

/-- Induction on tensors of norm less than `r`, via small pure tensors and sums. -/
@[elab_as_elim]
theorem induction_lt {r : ℝ} {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N) (hz : ‖z‖ < r)
    (tmul : ∀ m n, ‖m‖ * ‖n‖ < r → motive (m ⊗ₜ[R] n))
    (add : ∀ x y, ‖x‖ < r → ‖y‖ < r → motive x → motive y → motive (x + y)) :
    motive z := by
  obtain ⟨s, h, lt⟩ := exists_lt_of_csInf_lt (exists_bounded_decomposition z) hz
  clear hz
  change HasBoundedDecomposition s z at h
  induction h with
  | pure m n h => exact tmul m n (h.trans_lt lt)
  | add hx hy ix iy => exact add _ _ (hx.bound.trans_lt lt) (hy.bound.trans_lt lt) ix iy

open Filter Topology

/-- A uniform seminorm bound on pure tensors extends to the whole tensor product. -/
theorem bound_of_tmul (g : M ⊗[R] N → ℝ) (add : ∀ x y, g (x + y) ≤ max (g x) (g y))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ m n, g (m ⊗ₜ[R] n) ≤ C * (‖m‖ * ‖n‖))
    (z : M ⊗[R] N) :
    g z ≤ C * ‖z‖ := by
  have lim : Tendsto (C * ·) (𝓝[>] ‖z‖) (𝓝 (C * ‖z‖)) :=
    (continuous_const.mul continuous_id').continuousWithinAt
  apply ge_of_tendsto lim
  apply eventually_nhdsWithin_of_forall
  intro r hr
  change ‖z‖ < r at hr
  change g z ≤ C * r
  refine induction_lt z hr ?_ ?_
  · exact fun m n lt => (h m n).trans (mul_le_mul_of_nonneg_left lt.le hC)
  · exact fun x y _ _ hx hy => (add x y).trans (max_le hx hy)

section

variable {P : Type*} [SeminormedAddCommGroup P] [IsUltrametricDist P]
  {F : Type*} [FunLike F (M ⊗[R] N) P] [AddMonoidHomClass F (M ⊗[R] N) P]

theorem norm_bound_of_tmul (f : F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m n, ‖f (m ⊗ₜ[R] n)‖ ≤ C * (‖m‖ * ‖n‖)) (z : M ⊗[R] N) :
    ‖f z‖ ≤ C * ‖z‖ :=
  bound_of_tmul (fun x => ‖f x‖) (fun x y => by rw [map_add]; apply norm_add_le_max) hC h z

theorem norm_le_of_tmul (f : F) (h : ∀ m n, ‖f (m ⊗ₜ[R] n)‖ ≤ ‖m‖ * ‖n‖) (z : M ⊗[R] N) :
    ‖f z‖ ≤ ‖z‖ := by
  simpa only [one_mul] using norm_bound_of_tmul f zero_le_one
    (fun m n => by simpa only [one_mul] using h m n) z

end

theorem exists_sum_tmul_of_norm_lt (z : M ⊗[R] N) {r : ℝ} (hz : ‖z‖ < r) :
    ∃ (k : ℕ) (m : Fin k → M) (n : Fin k → N),
      z = ∑ i, m i ⊗ₜ[R] n i ∧ ∀ i, ‖m i‖ * ‖n i‖ < r := by
  refine induction_lt z hz ?_ ?_
  · exact fun m n h => ⟨1, fun _ => m, fun _ => n, by simp, fun _ => h⟩
  · rintro _ _ _ _ ⟨k, m, n, rfl, h⟩ ⟨l, m', n', rfl, h'⟩
    refine ⟨_, Fin.addCases m m', Fin.addCases n n', ?_, ?_⟩
    · simp [Fin.sum_univ_add]
    · intro i
      cases i using Fin.addCases <;> simp [h, h']

scoped instance boundedSMul (S : Type*) [SeminormedRing S] [Module S M]
    [SMulCommClass R S M] [IsBoundedSMul S M] : IsBoundedSMul S (M ⊗[R] N) := by
  refine IsBoundedSMul.of_norm_smul_le fun s =>
    bound_of_tmul (fun z : M ⊗[R] N => ‖s • z‖) ?_ (norm_nonneg s) ?_
  · exact fun _ _ => by rw [smul_add]; apply norm_add_le_max
  · intro m n
    rw [TensorProduct.smul_tmul', ← mul_assoc]
    exact (norm_tmul_le R _ _).trans
      (mul_le_mul_of_nonneg_right (norm_smul_le ..) (norm_nonneg n))

scoped instance normedSpace (K : Type*) [NormedField K] [Module K M]
    [SMulCommClass R K M] [IsBoundedSMul K M] : NormedSpace K (M ⊗[R] N) where
  norm_smul_le := norm_smul_le

section

variable {R' M' N' : Type*} [CommRing R']
  [SeminormedAddCommGroup M'] [SeminormedAddCommGroup N'] [Module R' M'] [Module R' N']

theorem norm_le_of_tmul_bi {P : Type*} [SeminormedAddCommGroup P] [IsUltrametricDist P]
    (f : M ⊗[R] N → M' ⊗[R'] N' → P)
    (add_left : ∀ x y z, f (x + y) z = f x z + f y z)
    (add_right : ∀ x y z, f x (y + z) = f x y + f x z)
    (h : ∀ m n m' n', ‖f (m ⊗ₜ[R] n) (m' ⊗ₜ[R'] n')‖ ≤ ‖m‖ * ‖n‖ * (‖m'‖ * ‖n'‖))
    (x : M ⊗[R] N) (y : M' ⊗[R'] N') :
    ‖f x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [mul_comm]
  refine bound_of_tmul (fun z => ‖f z y‖) (fun _ _ => by rw [add_left]; apply norm_add_le_max)
    (norm_nonneg y) (fun m n => ?_) x
  rw [mul_comm]
  exact bound_of_tmul (fun z => ‖f _ z‖) (fun _ _ => by rw [add_right]; apply norm_add_le_max)
    (mul_nonneg (norm_nonneg m) (norm_nonneg n)) (h m n) y

end

section Algebras

variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B] [Algebra R A] [Algebra R B]

scoped instance : SeminormedCommRing (A ⊗[R] B) where
  __ : CommRing (A ⊗[R] B) := inferInstance
  __ : SeminormedAddCommGroup (A ⊗[R] B) := inferInstance
  norm_mul_le := norm_le_of_tmul_bi (· * ·) add_mul mul_add (by
    intro m n m' n'
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_mul_mul_comm]
    exact (norm_tmul_le R _ _).trans (mul_le_mul (norm_mul_le ..) (norm_mul_le ..)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

scoped instance normedAlgebra (K : Type*) [NormedField K] [Algebra K A]
    [SMulCommClass R K A] [IsBoundedSMul K A] :
    NormedAlgebra K (A ⊗[R] B) where
  norm_smul_le := norm_smul_le

scoped instance [NormOneLeOne A] [NormOneLeOne B] : NormOneLeOne (A ⊗[R] B) where
  norm_one_le := (norm_tmul_le R (1 : A) (1 : B)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) norm_one_le).trans norm_one_le)

end Algebras

section Map

variable {R' M' N' : Type*} [CommRing R']
  [SeminormedAddCommGroup M'] [SeminormedAddCommGroup N'] [Module R' M'] [Module R' N']
  {σ : R →+* R'}

theorem norm_map_le (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N')
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ d * ‖x‖)
    (z : M ⊗[R] N) :
    ‖TensorProduct.map f g z‖ ≤ c * d * ‖z‖ :=
  norm_bound_of_tmul _ (mul_nonneg hc hd) (by
    intro m n
    rw [TensorProduct.map_tmul, mul_mul_mul_comm]
    exact (norm_tmul_le R' _ _).trans
      (mul_le_mul (hf m) (hg n) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))) z

theorem norm_map_le_of_le (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N')
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (hg : ∀ x, ‖g x‖ ≤ ‖x‖)
    (z : M ⊗[R] N) :
    ‖TensorProduct.map f g z‖ ≤ ‖z‖ := by
  simpa only [one_mul] using norm_map_le f g zero_le_one zero_le_one
    (by simpa only [one_mul] using hf) (by simpa only [one_mul] using hg) z

private theorem norm_comm_le (z : M ⊗[R] N) : ‖TensorProduct.comm R M N z‖ ≤ ‖z‖ :=
  norm_le_of_tmul _ (fun m n => by rw [TensorProduct.comm_tmul, mul_comm]; apply norm_tmul_le) z

theorem norm_comm (z : M ⊗[R] N) : ‖TensorProduct.comm R M N z‖ = ‖z‖ := by
  refine (norm_comm_le z).antisymm ?_
  have h := norm_comm_le (TensorProduct.comm R M N z)
  rwa [← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply] at h

variable {S : Type*} [SeminormedCommRing S] [Module S M]
  [IsBoundedSMul S M] [IsUltrametricDist M]

theorem norm_lid_le (z : S ⊗[S] M) : ‖TensorProduct.lid S M z‖ ≤ ‖z‖ :=
  norm_le_of_tmul _ (fun _ _ => by rw [TensorProduct.lid_tmul]; exact norm_smul_le ..) z

theorem norm_lid (hS : ‖(1 : S)‖ ≤ 1) (z : S ⊗[S] M) : ‖TensorProduct.lid S M z‖ = ‖z‖ := by
  refine (norm_lid_le z).antisymm ?_
  nth_rw 1 [← (TensorProduct.lid S M).symm_apply_apply z]
  exact (norm_tmul_le S (1 : S) _).trans (mul_le_of_le_one_left (norm_nonneg _) hS)

end Map

end OAI.Analysis.Nonarchimedean.Tensor

/-!
## Projective seminorm over a field

The retractions of `NormedSpace.HahnBanach` let us pull a near-optimal
tensor decomposition back along an injection of either factor. This proves
`le_norm_map`: tensoring preserves lower bounds. Applying it to a map from
a line yields the product formula for the norm of a pure tensor.
-/

namespace OAI.Analysis.Nonarchimedean.Tensor

variable {K M : Type*} [NormedField K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [IsUltrametricDist M]

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [Module K X] [Module K Y]

private theorem le_sum_aux {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    {ι : Type*} (s : Finset ι) (a : ι → G)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h : ∀ i ∈ s, c * ‖a i‖ ≤ r) :
    c * ‖∑ i ∈ s, a i‖ ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · obtain ⟨i, hi, hle⟩ := (Finset.le_sup'_iff hs).mp (hs.norm_sum_le_sup'_norm a)
    exact (mul_le_mul_of_nonneg_left hle hc).trans (h i hi)

variable {N : Type*} [SeminormedAddCommGroup N] [Module K N] [IsBoundedSMul K N] [IsUltrametricDist N]

/-- Lower bounds are preserved on tensoring over an ultrametric field. -/
theorem le_norm_map (f : X →ₗ[K] M) (g : Y →ₗ[K] N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcf : ∀ x, c * ‖x‖ ≤ ‖f x‖) (hdg : ∀ y, d * ‖y‖ ≤ ‖g y‖)
    (z : X ⊗[K] Y) :
    c * d * ‖z‖ ≤ ‖TensorProduct.map f g z‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨k, m, n, h, hlt⟩ := exists_sum_tmul_of_norm_lt _ hr
  obtain ⟨p, hp, hpl⟩ := NormedSpace.exists_retraction_on_finset f hf Finset.univ m
  obtain ⟨q, hq, hql⟩ := NormedSpace.exists_retraction_on_finset g hg Finset.univ n
  replace h := congrArg (TensorProduct.map p q) h
  rw [TensorProduct.map_map, hp, hq, TensorProduct.map_id, LinearMap.id_apply, map_sum] at h
  rw [h]
  refine le_sum_aux _ _ (mul_nonneg hc hd) ((norm_nonneg _).trans hr.le) fun i hi => ?_
  rw [TensorProduct.map_tmul]
  refine (mul_le_mul_of_nonneg_left (norm_tmul_le K ..) (mul_nonneg hc hd)).trans ?_
  rw [mul_mul_mul_comm]
  exact (mul_le_mul ((hcf _).trans (hpl i hi)) ((hdg _).trans (hql i hi))
    (mul_nonneg hd (norm_nonneg _)) (norm_nonneg _)).trans (hlt i).le

theorem norm_map (f : X →ₗ[K] M) (g : Y →ₗ[K] N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf' : ∀ x, ‖f x‖ = ‖x‖) (hg' : ∀ y, ‖g y‖ = ‖y‖)
    (z : X ⊗[K] Y) :
    ‖TensorProduct.map f g z‖ = ‖z‖ := by
  refine (norm_map_le_of_le f g (fun x => (hf' x).le) (fun y => (hg' y).le) _).antisymm ?_
  simpa only [one_mul] using le_norm_map f g hf hg zero_le_one zero_le_one
    (fun x => by rw [hf', one_mul]) (fun y => by rw [hg', one_mul]) z

variable (K) in
theorem norm_tmul (m : M) (n : N) :
    ‖m ⊗ₜ[K] n‖ = ‖m‖ * ‖n‖ := by
  refine (norm_tmul_le ..).antisymm ?_
  let : NormedSpace K M := { norm_smul_le := norm_smul_le }
  by_cases hm : m = 0
  · simp [hm]
  have hi : Function.Injective (LinearMap.toSpanSingleton K M m) :=
    (injective_iff_map_eq_zero _).2 fun _ hz => (smul_eq_zero.mp hz).resolve_right hm
  have h := le_norm_map _ LinearMap.id hi (fun _ _ => id) (norm_nonneg m) zero_le_one
    (fun x => by rw [LinearMap.toSpanSingleton_apply, norm_smul, mul_comm])
    (fun y => by rw [LinearMap.id_apply, one_mul]) ((1 : K) ⊗ₜ[K] n)
  rw [mul_one, TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.id_apply, ← norm_lid (S := K) (by simp),
      TensorProduct.lid_tmul, one_smul] at h
  exact h

section Ring
variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B]
  [Algebra K A] [Algebra K B]
  [IsBoundedSMul K A] [IsBoundedSMul K B]
  [IsUltrametricDist A] [IsUltrametricDist B]

scoped instance [NormOneClass A] [NormOneClass B] : NormOneClass (A ⊗[K] B) where
  norm_one := by rw [Algebra.TensorProduct.one_def, norm_tmul, norm_one, norm_one, one_mul]

end Ring

end OAI.Analysis.Nonarchimedean.Tensor
