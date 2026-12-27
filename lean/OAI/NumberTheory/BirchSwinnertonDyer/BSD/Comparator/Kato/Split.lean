module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Branch

/-!
# Decomposition of the Iwasawa algebra into branches: interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato
open P6
open Brand hiding Λ reduce
open Nat (Primes)
open Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-- Ω → product of branches; after inverting 2 the inverse is Στ(fold τ)/2. -/
structure Split (p : Primes) extends Tower p where
  cut (τ : Branch p) : Ω →ₐ[ℤ_[p]] Λ p
  continuous_cut (τ) : Continuous (cut τ)
  cut_ψ (τ a) : cut τ (ψ a).val = (Brand.char τ a).val
  cut_inj {x y} : (∀ τ, cut τ x = cut τ y) → x = y
  stem : Λ p →ₐ[ℤ_[p]] Ω
  continuous_stem : Continuous stem
  cut_stem (τ x) : cut τ (stem x) = x
  coin (τ : Branch p) : Ω
  cut_coin (τ) : cut τ (coin τ) = 2
  cut_coin_ne {τ τ'} : τ ≠ τ' → cut τ (coin τ') = 0

namespace Split
variable (W : Split p)
attribute [simp] cut_coin cut_stem

lemma surj_cut (τ) : Surjective (W.cut τ) := fun x => ⟨_, W.cut_stem τ x⟩

lemma sum_coin : ∑ τ, W.coin τ = 2 := by
  refine W.cut_inj fun τ => ?_
  rw [map_ofNat, map_sum, Fintype.sum_eq_single τ, cut_coin]
  exact fun τ' h => W.cut_coin_ne h.symm

def fold (τ : Branch p) : Λ p →ₗ[ℤ_[p]] W.Ω :=
  (LinearMap.mulLeft _ (W.coin τ)).comp W.stem.toLinearMap

lemma fold_apply (τ x) : W.fold τ x = W.coin τ * W.stem x := rfl

lemma continuous_fold (τ) : Continuous (W.fold τ) :=
  continuous_const.mul W.continuous_stem

@[simp] lemma cut_fold (τ x) : W.cut τ (W.fold τ x) = 2 * x := by
  rw [fold_apply, map_mul, cut_coin, cut_stem]

lemma cut_fold_ne {τ τ'} (h : τ ≠ τ') (x) : W.cut τ (W.fold τ' x) = 0 := by
  rw [fold_apply, map_mul, W.cut_coin_ne h, zero_mul]

@[simp] lemma fold_one (τ) : W.fold τ 1 = W.coin τ := by simp [fold_apply]

lemma fold_mul (τ a x) : W.fold τ (W.cut τ a * x) = a * W.fold τ x := by
  refine W.cut_inj fun τ' => ?_
  rw [map_mul (W.cut τ')]
  obtain rfl|h := eq_or_ne τ' τ
  · rw [cut_fold, cut_fold, mul_left_comm]
  · rw [W.cut_fold_ne h, W.cut_fold_ne h, mul_zero]

lemma fold_cut (τ a) : W.fold τ (W.cut τ a) = W.coin τ * a := by
  simpa [mul_comm] using W.fold_mul τ a 1

lemma cut_sum_fold (τ) (f : Branch p → Λ p) :
    W.cut τ (∑ i, W.fold i (f i)) = 2 * f τ := by
  rw [map_sum, Fintype.sum_eq_single τ, cut_fold]
  exact fun _ h => W.cut_fold_ne h.symm _

/-- A comparison after projection to a branch, invertible up to the integer 2 there. -/
structure Landing (τ : Branch p)
    (M : Type) [AddCommGroup M] [Module W.Ω M]
    (N : Type) [AddCommGroup N] [Module (Λ p) N] where
  f : M →ₛₗ[(W.cut τ).toRingHom] N
  ker (x) : f x = 0 → W.coin τ • x = 0
  lift (y) : ∃ x, f x = (2 : Λ p) • y


end Split

instance (p : Primes) (n : ℕ) : Finite (Layer p n) :=
  Module.finite_of_finite (ZMod (p.val ^ n))

open MonoidAlgebra

/-- Layer is spanned over ℤp by the weighted, inverse-indexed group elements. -/
lemma layer_span {n : ℕ} (S : Submodule ℤ_[p] (Layer p n))
    (h : ∀ a, single (reduce p n a⁻¹) (reduce p n a⁻¹).val ∈ S)
    (x : Layer p n) : x ∈ S := by
  rw [← x.sum_coeff_single]
  refine S.sum_mem fun g _ => ?_
  obtain ⟨a, rfl⟩ : ∃ a, reduce p n a = g := surj_ρ p n g
  let g := reduce p n a
  have hg := h a⁻¹
  rw [inv_inv] at hg
  obtain ⟨c, hc⟩ := red_surjective p n (x.coeff g * (g⁻¹).val)
  have hc' := S.smul_mem c hg
  rw [smul_single, Algebra.smul_def] at hc'
  change red p n c = _ at hc
  change single g (red p n c * g.val) ∈ S at hc'
  rwa [hc, mul_assoc, Units.inv_mul, mul_one] at hc'

lemma tower_ψ_induction (W : Tower p) (S : Submodule ℤ_[p] W.Ω)
    (h : ∀ a, (W.ψ a).val ∈ S) (hc : IsClosed (S : Set W.Ω))
    (x : W.Ω) : x ∈ S := by
  let K (n) := (S : Set W.Ω) ∩ {y | W.π n y = W.π n x}
  have cl (n) : IsClosed (K n) :=
    hc.inter ((W.lc_π n).isClosed_fiber _)
  have mono (n) : K (n+1) ⊆ K n := by
    rintro y ⟨hy, hy' : W.π (n+1) y = _⟩
    exact ⟨hy, by simpa only [_root_.Set.mem_ofPred_eq, W.step_π] using congrArg (W.step (Nat.le_succ n)) hy'⟩
  have ne (n) : (K n).Nonempty :=
    layer_span (S.map (W.π n).toLinearMap) (fun a => ⟨_, h a, W.π_ψ n a⟩) (W.π n x)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K mono ne (cl _).isCompact cl
  rw [Set.mem_iInter] at hy
  rw [← W.separate (fun n => (hy n).2)]
  exact (hy 0).1

lemma tower_ext (W : Tower p)
    {M : Type} [CommRing M] [Algebra ℤ_[p] M] [TopologicalSpace M] [T2Space M]
    {f g : W.Ω →ₐ[ℤ_[p]] M} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, f (W.ψ a).val = g (W.ψ a).val) : f = g :=
  AlgHom.ext (tower_ψ_induction W (f.toLinearMap.eqLocus g.toLinearMap) h (isClosed_eq hf hg))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
