module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Coind

/-!
# Coinduction

Results (including a local trace formula for induction to ℚ)
used to reduce number-field transfer to the rational case.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace

open Function BSD.Common
open scoped Abelian RepNotation

namespace Rho

variable {H G : Type} [Group H] [Group G]

abbrev coind (V : Rho H) (φ : H →* G) [φ.range.FiniteIndex] : Rho G :=
  of (Representation.coind φ V.ρ)

variable (V : Rho H) (φ : H →* G) [φ.range.FiniteIndex]

lemma dim_coind (hi : Injective φ) :
    (V.coind φ).dim = φ.range.index * V.dim :=
  Representation.finrank_coindV φ _ hi

lemma homDim_coind (W : Rho G) :
    W.homDim (V.coind φ) = (W.pull φ).homDim V :=
  (Representation.coindReciprocity φ _ _).finrank_eq

variable {V}

private lemma exists_rotation (hi : Injective φ) (g : G) :
    ∃ π : φ.range.normalCore →* H,
      (∀ x, φ (π x) = g * x * g⁻¹) ∧ π.range.FiniteIndex := by
  let N := φ.range.normalCore
  have hn : N.Normal := inferInstance
  choose f hf using fun x : N =>
    φ.range.normalCore_le (hn.conj_mem _ x.2 g)
  let π : N →* H := {
    toFun := f
    map_one' := hi (by simp [hf])
    map_mul' x y := hi (by simp [hf, mul_assoc])
  }
  have : (N.comap φ).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap, Subgroup.relIndex]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨π, hf, Subgroup.finiteIndex_of_le (H := N.comap φ) (fun h hh => ?_)⟩
  refine ⟨⟨_, hn.conj_mem (φ h) hh g⁻¹⟩, hi ((hf _).trans ?_)⟩
  simp [mul_assoc]

/-- Restrict to the normal core, where evaluation on any element
is equivariant into a finite-index restriction of the input. -/
lemma Semisimple.coind (hs : V.Semisimple) (hi : Injective φ) :
    (V.coind φ).Semisimple := by
  let N := φ.range.normalCore
  refine ((V.coind φ).semisimple_restrict_iff N).mp ?_
  let t (i : G ⧸ φ.range) := i.out⁻¹
  choose π hp hf using fun i => exists_rotation φ hi (t i)
  let f : ((V.coind φ).pull N.subtype).ρ →ᵣ Representation.pi (fun i => (V.pull (π i)).ρ) :=
    .ofLinearMap (IsTransversal.restrictLinear φ t V.ρ) (by
      intro x v
      refine funext fun i => ?_
      change v.1 (t i * x) = V.ρ (π i x) (v.1 (t i))
      rw [← v.2, hp, inv_mul_cancel_right])
  have := Representation.IsSemisimpleRepresentation.pi fun i => hs.pull (π i) (hf i)
  exact this.of_injective f ((IsTransversal.standard φ).injective _)

end Rho

open Topology

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {H G : Type} [Group H] [Group G]

section

variable [TopologicalSpace H] [TopologicalSpace G]
    [CompactSpace H] [T2Space G] [ContinuousMul G]
    {V : Rho H} (φ : H →* G) (hφ : Continuous φ)

include hφ

private lemma Soft.coind_eval (hs : Soft ℓ V) {ι : Type} [Finite ι]
    {t : ι → G} (ht : IsTransversal φ t)
    (v : Representation.coindV φ V.ρ) (f : V →ₗ[ℂ] ℂ) :
    Weak ℓ (fun g => f (v.1 g)) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let q (p : ι × H) := φ p.2 * t p.1
  have hq : Continuous q := continuous_prod_of_discrete_left.mpr fun i =>
    hφ.mul (continuous_const (y := t i))
  have hqs : Surjective q := by
    intro g
    obtain ⟨h, i, rfl⟩ := ht.cover g
    exact ⟨(i, h), rfl⟩
  refine Weak.of_comp (hq.isClosedMap.isQuotientMap hq hqs) fun l => ?_
  refine continuous_prod_of_discrete_left.mpr fun i => ?_
  exact (hs (v.1 (t i)) f l).congr fun h => congrArg (fun x => l (f x)) (v.2 h _).symm

lemma Soft.coind [φ.range.FiniteIndex] (hs : Soft ℓ V) :
    Soft ℓ (V.coind φ) := by
  intro v f
  classical
  let := Fintype.ofFinite (G ⧸ φ.range)
  let t (i : G ⧸ φ.range) := i.out⁻¹
  have ht : IsTransversal φ t := .standard φ
  let d := IsTransversal.restrictLinear φ t V.ρ
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective d
    (LinearMap.ker_eq_bot.mpr (ht.injective _))
  refine (Weak.sum (s := Finset.univ) fun i _ =>
    (hs.coind_eval φ hφ ht v (f ∘ₗ r ∘ₗ LinearMap.single ℂ (fun _ => V) i)).comp
      (continuous_const.mul continuous_id' (f := fun _ => t i))).congr fun g => ?_
  simp only [LinearMap.comp_apply, ← map_sum]
  let x := (V.coind φ).ρ g v
  change f (r (∑ i, Pi.single i (d x i))) = f x
  rw [show ∑ i, Pi.single i (d x i) = d x by ext; simp [Pi.single_apply]]
  exact congrArg f (DFunLike.congr_fun hr x)

end

/-! ## Cyclotomic exclusion -/

namespace Rho

lemma Semisimple.excludes {V : Rho G} (hs : V.Semisimple) (χ : G →* ℂ)
    (hh : (line χ).homDim V = 0) :
    (χ : G → ℂ) ∉ translates V.char := by
  intro h
  obtain ⟨x, hx, hxe⟩ := Representation.Coeff.eigen V.ρ hs χ h
  let f : (line χ).ρ →ᵣ V.ρ :=
    .ofLinearMap (LinearMap.toSpanSingleton _ _ x) (by
      intro g z
      change (χ g * z) • x = V.ρ g (z • x)
      rw [map_smul, hxe, smul_smul, mul_comm])
  rw [homDim, Module.finrank_zero_iff] at hh
  have : (1 : ℂ) • x = 0 := DFunLike.congr_fun (Subsingleton.elim f 0) (1 : ℂ)
  exact hx (by rwa [one_smul] at this)

end Rho

end BSDSpec.Trace

/-! ## Induction to ℚ: local formulas -/

namespace BSDSpec.Trace

open BSD BSD.Common Sums Filter
open scoped Abelian

variable {K : Type} [Field K] [NumberField K]
    (V : Rho (GalAbs K)) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)

abbrev Rho.induced : Rho (GalAbs ℚ) := V.coind (GalAbs.restrict i).toMonoidHom

lemma Rho.dim_induced :
    (V.induced i).dim = Module.finrank ℚ K * V.dim :=
  (V.dim_coind _ (GalAbs.restrict_injective i)).trans
    (congrArg (· * V.dim) (GalAbs.index_range_restrict i))

lemma Rho.homDim_induced (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (n : ℕ) :
    (Rho.line (cyclo ℚ ℓ ^ n)).homDim (V.induced i) =
      (Rho.line (cyclo K ℓ ^ n)).homDim V := by
  refine (V.homDim_coind _ _).trans ?_
  have he : (cyclo ℚ ℓ ^ n).comp (GalAbs.restrict i).toMonoidHom = cyclo K ℓ ^ n :=
    MonoidHom.ext fun σ => congrArg (· ^ n) (cyclo_restrict ℓ i σ)
  rw [← he]
  rfl

lemma Rho.Semisimple.induced {V : Rho (GalAbs K)} (h : V.Semisimple) :
    (V.induced i).Semisimple :=
  h.coind _ (GalAbs.restrict_injective i)

lemma Soft.induced {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (GalAbs K)}
    (h : Soft ℓ V) : Soft ℓ (V.induced i) :=
  h.coind _ (GalAbs.restrict i).continuous

variable [Places K]

open Polynomial

private lemma next_expand (P : ℂ[X]) {n : ℕ} (hn : 0 < n) :
    (P.expand ℂ n).nextCoeff = if n = 1 then P.nextCoeff else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [nextCoeff, natDegree_expand]
    split
    · rfl
    · rename_i hd
      rw [coeff_expand hn, _root_.ite_eq_right]
      intro hc
      have : n ∣ 1 :=
        (Nat.dvd_add_iff_right hc).mpr (by rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_left ..)
      exact h (Nat.eq_one_of_dvd_one this)

private lemma next_unram (v : FPlace K) (h : v.inertia ≤ V.ρ.ker) :
    (frobPoly false V.ρ v).nextCoeff = - V.char v.arithFrob := by
  rw [frobPoly_unramified _ _ _ h, FPlace.frob_false,
    (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (LinearMap.charpoly_monic _),
    ← V.sum_roots]
  rfl

private lemma degree_iff (v : FPlace K) :
    (frobPoly false V.ρ v).natDegree = V.dim ↔ v.inertia ≤ V.ρ.ker := by
  constructor
  · rw [frobPoly_eq, LinearMap.charpoly_natDegree]
    intro h g hg
    have he : inertiaSpace V.ρ v.inertia = ⊤ := Submodule.eq_top_of_finrank_eq h
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ inertiaSpace V.ρ v.inertia := he.symm ▸ Submodule.mem_top
    exact hx ⟨g, hg⟩
  · intro h
    rw [frobPoly_unramified _ _ _ h, LinearMap.charpoly_natDegree]
    rfl

lemma p_eq_of_q_eq (w : FPlace K) (v : FPlace ℚ) (h : w.q = v.q) :
    w.p = v.p := by
  rw [w.q_eq_p_pow] at h
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq w.p.2 v.p.2).mp
    ((dvd_pow_self _ (w.inertiaDeg_pos ℚ).ne').trans (dvd_of_eq h)))

lemma aggregate_prime (c : FPlace K → ℂ) (v : FPlace ℚ) :
    aggregate FPlace.q c v.q =
      ∑ w : {w : FPlace K // w.below ℚ = v},
        if w.1.inertiaDeg ℚ = 1 then c w else 0 := by
  let e := Function.Embedding.subtype (fun w : FPlace K => w.below ℚ = v)
  rw [aggregate, finsum_eq_sum_of_support_subset _ (s := Finset.univ.map e)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h : w.val.q = v.q ↔ w.val.inertiaDeg ℚ = 1 := by
      rw [w.val.q_eq_pow ℚ, w.2]
      simpa using (pow_right_strictMono₀ v.one_lt_q).injective.eq_iff
        (a := w.val.inertiaDeg ℚ) (b := 1)
    change ∑ᶠ _ : w.val.q = v.q, c w = _
    split
    · rename_i hw
      have := h.mpr hw
      simp [this]
    · rename_i hw
      have := h.not.mpr hw
      simp [this]
  · intro w hw
    have hh : w.q = v.q := by
      by_contra hn
      change ∑ᶠ _ : w.q = v.q, c w ≠ 0 at hw
      simp [hn] at hw
    have hb : w.below ℚ = v := by rw [w.below_rat, p_eq_of_q_eq w v hh]; rfl
    exact Finset.mem_map.mpr ⟨⟨w, hb⟩, Finset.mem_univ _, rfl⟩

variable (K)

open NumberField

private lemma eventually_degrees :
    ∀ᶠ v : FPlace ℚ in cofinite,
      ∑ w : {w : FPlace K // w.below ℚ = v}, w.1.inertiaDeg ℚ = Module.finrank ℚ K := by
  have ht : Tendsto (fun v : FPlace ℚ => (v.p : ℕ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite Subtype.val_injective
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs)] with v hv
  rw [← v.sum_ramification_inertia K]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [w.val.ramificationIdx_eq_one_of_not_dvd_discr, one_mul]
  rw [← w.val.p_below ℚ, w.2, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (discr_ne_zero K)) hv

/-- Outside a fixed finite set independent of V, the induction is
unramified if V is, with trace given by degree-one places. -/
lemma eventually_induced :
    ∀ᶠ v : FPlace ℚ in cofinite,
      ∀ (V : Rho (GalAbs K)) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K),
        (∀ w : FPlace K, w.p = v.p → w.inertia ≤ V.ρ.ker) →
        v.inertia ≤ (V.induced i).ρ.ker ∧
        (V.induced i).char v.arithFrob = aggregate FPlace.q (V.char ∘ FPlace.arithFrob) v.q := by
  filter_upwards [eventually_degrees K] with v hd V i h
  let I := {w : FPlace K // w.below ℚ = v}
  have hu (w : I) : w.1.inertia ≤ V.ρ.ker := h _ (by rw [← w.1.p_below ℚ, w.2])
  let P (w : I) := (frobPoly false V.ρ w.1).expand ℂ (w.1.inertiaDeg ℚ)
  have hm (w : I) (_ : w ∈ Finset.univ) : (P w).Monic :=
    (frobPoly_monic ..).expand (w.1.inertiaDeg_pos ℚ)
  have he : frobPoly false (V.induced i).ρ v = ∏ w, P w :=
    frobPoly_coind false i V.ρ v
  have hv : v.inertia ≤ (V.induced i).ρ.ker := by
    rw [← degree_iff, he, natDegree_prod_of_monic _ _ hm, V.dim_induced i, ← hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [P]
    rw [natDegree_expand, (degree_iff ..).mpr (hu w), mul_comm]
  refine ⟨hv, neg_injective ?_⟩
  rw [← next_unram _ _ hv, he, Monic.nextCoeff_prod _ _ hm, aggregate_prime, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [P, Function.comp_apply]
  rw [next_expand _ (w.1.inertiaDeg_pos ℚ), next_unram _ _ (hu w)]
  split <;> simp

end BSDSpec.Trace

end OAI.NumberTheory.BirchSwinnertonDyer
