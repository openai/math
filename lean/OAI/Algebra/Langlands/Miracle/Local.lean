module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# A local flatness criterion

Let R be Noetherian. Suppose x ∈ R is regular on M, M/xM is flat over R/x.
Then M is flat provided M is also a finite module over some Noetherian S with
commuting action, and x acts as an element of the Jacobson radical of S.

Proof by Noetherian induction verifying tensor-injectivity for ideals I. The kernel for I
is swept out by the kernel for (I:x).
-/

public section

noncomputable section

namespace OAI.Algebra.Langlands.Miracle

open TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

open scoped Pointwise in
private lemma split {x : R}
    (hf : Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
    {ι : Type*} [Fintype ι] (r : ι → R) (m : ι → M) (h : ∑ i, r i • m i = 0) :
    ∃ (k : ℕ) (a : ι → Fin k → R) (y : Fin k → M) (z : ι → M) (b : Fin k → R),
      (∀ i, m i = x • z i + ∑ j, a i j • y j) ∧
      (∀ j, ∑ i, a i j * r i = x * b j) := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let p : M →ₗ[R] QuotSMulTop x M := Submodule.mkQ _
  have sm (r : R) (m : M) : q r • p m = p (r • m) := rfl
  obtain ⟨k, A, Y, hY, hA⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (show ∑ i, q (r i) • p (m i) = 0 by simp_rw [sm, ← map_sum, h, map_zero])
  choose a ha using fun i j => show ∃ a, q a = A i j from Ideal.Quotient.mk_surjective _
  choose y hy using fun j => show ∃ y, p y = Y j from Submodule.mkQ_surjective _ _
  have h₁ i : ∃ z, m i = x • z + ∑ j, a i j • y j := by
    have hh : p (m i - ∑ j, a i j • y j) = 0 := by
      simp_rw [map_sub, map_sum, hY, ← sm, ha, hy, sub_self]
    have mem := (Submodule.Quotient.mk_eq_zero ..).mp hh
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp mem
    exact ⟨z, (sub_eq_iff_eq_add.mp hz.symm)⟩
  have h₂ j : ∃ b, ∑ i, a i j * r i = x * b := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    simp_rw [map_sum, map_mul, ha, mul_comm (A _ _), hA]
  choose z hz using h₁
  choose b hb using h₂
  exact ⟨k, a, y, z, b, hz, hb⟩

private def μ (I : Ideal R) : M ⊗[R] I →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp (I.subtype.lTensor M)

private lemma μ_tmul {I : Ideal R} (m : M) (r : I) :
    μ I (m ⊗ₜ r) = (r : R) • m := by simp [μ]

private lemma kernel_step {x : R}
    (hf : Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
    (hx : IsSMulRegular M x)
    {I J : Ideal R} (g : J →ₗ[R] I) (hg : ∀ r, (g r : R) = x * r)
    (hj : ∀ r, x * r ∈ I → r ∈ J)
    (w : M ⊗[R] I) (hw : μ I w = 0) :
    ∃ v, μ J v = 0 ∧ g.lTensor M v = w := by
  suffices w ∈ LinearMap.range (g.lTensor M) by
    obtain ⟨v, rfl⟩ := this
    refine ⟨v, hx.right_eq_zero_of_smul (Eq.trans ?_ hw), rfl⟩
    clear hw
    induction v with
    | tmul m r => simp [μ_tmul, hg, mul_smul]
    | add v v' h h' => rw [map_add, smul_add, h, h', map_add, map_add]
  obtain ⟨s, hs⟩ := w.exists_finset
  let m (i : s) := i.1.1
  let r (i : s) := i.1.2
  rw [← Finset.sum_attach] at hs
  change w = ∑ i, m i ⊗ₜ[R] r i at hs
  rw [hs] at hw ⊢
  simp_rw [map_sum, μ_tmul] at hw
  obtain ⟨k, a, y, z, b, e, d⟩ := split hf (fun i => (r i : R)) m hw
  have mem (m : M) (r : I) (c : R) (h : (r : R) = x * c) :
      m ⊗ₜ[R] r ∈ LinearMap.range (g.lTensor M) := by
    refine ⟨m ⊗ₜ ⟨c, hj c (by rw [← h]; exact r.property)⟩, ?_⟩
    rw [LinearMap.lTensor_tmul]
    congr 1
    exact Subtype.ext ((hg _).trans h.symm)
  simp_rw [e, add_tmul, Finset.sum_add_distrib]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    rw [smul_tmul]
    exact mem _ _ (r i) rfl
  · simp_rw [sum_tmul, smul_tmul]
    rw [Finset.sum_comm]
    apply Submodule.sum_mem
    intro j _
    rw [← tmul_sum]
    apply mem _ _ (b j)
    rw [Submodule.coe_sum]
    exact d j

variable {S : Type*} [CommRing S] [Module S M] [SMulCommClass R S M]
  [Module.Finite S M]

private lemma finite_tensor (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite S (M ⊗[R] N) := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := N)
  let g : (Fin n → M) →ₗ[S] (M ⊗[R] N) :=
    { toFun := fun x => ∑ i, x i ⊗ₜ f i
      map_add' := by simp [add_tmul, Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, smul_tmul'] }
  apply Module.Finite.of_surjective g
  rw [← LinearMap.range_eq_top]
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x with
  | tmul m r =>
    have hr : r ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hr
    use fun i => c i • m
    simp [g, tmul_sum, smul_tmul]
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- Local criterion for flatness by a regular element of the module. -/
theorem flat_of_regular [IsNoetherianRing R] [IsNoetherianRing S]
    {x : R} (y : S) (he : ∀ m : M, y • m = x • m)
    (hy : y ∈ (⊥ : Ideal S).jacobson)
    (hx : IsSMulRegular M x)
    (hf : Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  suffices ker : ∀ w : M ⊗[R] I, μ I w = 0 → w = 0 by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply ker
    simp [μ, hw]
  refine wellFounded_gt.induction (C := fun (I : Ideal R) => ∀ w : M ⊗[R] I, μ I w = 0 → w = 0) I ?_
  · intro I ih
    by_cases hs : ∀ r, x * r ∈ I → r ∈ I
    case neg =>
      let J : Ideal R := Submodule.comap (LinearMap.mulLeft R x) I
      let g : J →ₗ[R] I := ((LinearMap.mulLeft R x).comp J.subtype).codRestrict I (fun r => r.property)
      have hJ : I < J := lt_of_le_not_ge (fun _ hr => I.mul_mem_left _ hr) (by exact hs)
      intro w hw
      obtain ⟨v, hv, rfl⟩ := kernel_step hf hx g (fun _ => rfl) (fun _ h => h) w hw
      rw [ih J hJ v hv, map_zero]
    have := finite_tensor (M := M) (S := S) (R := R) I
    let g : I →ₗ[R] I := x • LinearMap.id
    let K : Set (M ⊗[R] I) := {w | μ I w = 0}
    let T := Submodule.span S K
    have hT : T = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) _ le_rfl
      apply Submodule.span_le.mpr
      intro w hw
      obtain ⟨v, hv, rfl⟩ := kernel_step hf hx g (fun _ => rfl) hs w hw
      have eq : g.lTensor M v = y • v := by
        clear hv hw
        induction v with
        | tmul m r => rw [LinearMap.lTensor_tmul, smul_tmul', he, smul_tmul]; rfl
        | add v v' h h' => rw [map_add, smul_add, h, h']
      rw [eq]
      exact Submodule.smul_mem_smul hy
        (Submodule.subset_span (show v ∈ K from hv))
    intro w hw
    have : w ∈ T := Submodule.subset_span (show w ∈ K from hw)
    rwa [hT] at this

end OAI.Algebra.Langlands.Miracle
