module
public import Mathlib.Topology.Algebra.Ring.Compact
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Tight rings

The local coefficient rings used in the patch are compact Hausdorff,
local and noetherian. Their finite (= finitely generated) modules
have canonical topology and finite, separating, quotients by powers
of the maximal ideal.

Use `open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch` if needed to activate low-priority
instances extracting the properties of Tight rings.

For finitely generated modules:
* If topology is freely chosen, use `letI := moduleTopology R M`.
  If finite, can instead use discrete topology (`isModuleTopology_finite`).
  If T2 with continuous add and smul, it's automatically the module
  topology (`isModuleTopology`).
* With `[IsModuleTopology R M]`, install as needed:
  `IsModuleTopology.topologicalAddGroup R M`, `compact_module R M`,
  `t2_module R M` (ContinuousSMul already inferred). Linear maps
  continuous by `IsModuleTopology.continuous_of_linearMap`.

Ring maps automatically local and continuous (`isLocalHom`, `continuous`).
Also continuous to any finite ring (`continuous_finite`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

class Tight (R : Type*) [CommRing R] [TopologicalSpace R] : Prop where
  t2Space : T2Space R := by infer_instance
  compactSpace : CompactSpace R := by infer_instance
  topRing : IsTopologicalRing R := by infer_instance
  localRing : IsLocalRing R := by infer_instance
  noetherian : IsNoetherianRing R := by infer_instance

attribute [scoped instance low] Tight.t2Space Tight.compactSpace Tight.topRing Tight.localRing Tight.noetherian

namespace Tight

open Filter Topology IsLocalRing

universe u
variable (R : Type*) [CommRing R] [TopologicalSpace R] [Tight R]
  (M : Type u) [AddCommGroup M] [Module R M]

/-- The `n`th submodule in the maximal-ideal filtration. -/
abbrev layer (n : ℕ) : Submodule R M := maximalIdeal R ^ n • ⊤

lemma layer_self (n : ℕ) : layer R R n = maximalIdeal R ^ n := by
  simp [layer]

lemma layer_antitone : Antitone (layer R M) := by
  intro i j h
  unfold layer
  exact Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl

lemma finite_level (n : ℕ) : Finite (R ⧸ maximalIdeal R ^ n) :=
  isOpen_iff_finite_quotient.mp (isOpen_maximalIdeal_pow R n)

/-- A test on a finite module factors through a finite level.
Given the conclusion `h`, use `letI := h.module` to make `M` into a
module over that level. -/
lemma finite_test [Finite M] :
    ∃ n : ℕ, Module.IsTorsionBySet R M ((maximalIdeal R ^ n : Ideal R) : Set R) := by
  have : Finite (R ⧸ Module.annihilator R M) := by
    have : Finite (AddMonoid.End M) := Finite.of_injective _ DFunLike.coe_injective
    exact Finite.of_equiv _ ((Module.toAddMonoidEnd R M).quotientKerEquivRange.toEquiv.symm)
  obtain ⟨n, h⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient (Module.annihilator R M)
  exact ⟨n, fun x a => Module.mem_annihilator.mp (h a.2) x⟩

lemma discrete_level (n : ℕ) : DiscreteTopology (R ⧸ maximalIdeal R ^ n) :=
  (QuotientAddGroup.discreteTopology_iff (N :=
    (maximalIdeal R ^ n).toAddSubgroup)).mpr (isOpen_maximalIdeal_pow R n)

lemma continuousSMul_finite [Finite M] [TopologicalSpace M] [DiscreteTopology M] :
    ContinuousSMul R M := by
  obtain ⟨n, h⟩ := finite_test R M
  let I := maximalIdeal R ^ n
  let : Module (R ⧸ I) M := h.module
  have := discrete_level R n
  have : Continuous (fun p : (R ⧸ I) × M => p.1 • p.2) := continuous_of_discreteTopology
  exact ⟨this.comp ((I.continuous_mkQ.comp continuous_fst).prodMk continuous_snd)⟩

lemma isModuleTopology_finite [Finite M] [TopologicalSpace M] [DiscreteTopology M] :
    IsModuleTopology R M :=
  have := continuousSMul_finite R M
  IsModuleTopology.of_continuous_id (@continuous_of_discreteTopology M _ _ M (moduleTopology R M) id)

section FG
variable [Module.Finite R M]

lemma finite_layer (n : ℕ) : Finite (M ⧸ layer R M n) := by
  have := finite_level R n
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R ^ n) (M ⧸ layer R M n)
  exact Module.finite_of_finite (R ⧸ maximalIdeal R ^ n)

lemma iInf_layer : ⨅ n : ℕ, layer R M n = ⊥ :=
  Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance)

lemma zero_of_mem {x : M} (h : ∀ n, x ∈ layer R M n) : x = 0 :=
  (iInf_layer R M).le ((Submodule.mem_iInf _).mpr h)

lemma separate {x : M}
    (h : ∀ {N : Type u} [AddCommGroup N] [Module R N] [Finite N] (f : M →ₗ[R] N), f x = 0) :
    x = 0 :=
  zero_of_mem R M fun n =>
    have := finite_layer R M n
    (Submodule.Quotient.mk_eq_zero _).mp (h (layer R M n).mkQ)

end FG

lemma compact_directed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {I : Type*} [Nonempty I] (s : I → Set X) (hs : ∀ i, IsClosed (s i)) (hd : Directed (· ⊇ ·) s)
    {U : Set X} (o : IsOpen U) (h : ∀ x, (∀ i, x ∈ s i) → x ∈ U) :
    ∃ i, s i ⊆ U := by
  simpa only [Set.disjoint_compl_left_iff_subset] using
    o.isClosed_compl.isCompact.elim_directed_family_closed s hs
      (Set.disjoint_compl_left_iff_subset.mpr fun x t => h x (Set.mem_iInter.mp t)) hd

section Top

variable [TopologicalSpace M] [IsModuleTopology R M]

lemma ker_open {N : Type*} [AddCommGroup N] [Module R N] [Finite N]
    (f : M →ₗ[R] N) : IsOpen (LinearMap.ker f : Set M) := by
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  have := continuousSMul_finite R N
  exact (isOpen_discrete ({0} : Set N)).preimage (IsModuleTopology.continuous_of_linearMap f)

variable [Module.Finite R M]

lemma open_layer (n : ℕ) : IsOpen (layer R M n : Set M) := by
  have := finite_layer R M n
  simpa using ker_open R M (layer R M n).mkQ

lemma discrete_layer (n : ℕ) : DiscreteTopology (M ⧸ layer R M n) :=
  have := _root_.IsModuleTopology.isTopologicalAddGroup R M
  (QuotientAddGroup.discreteTopology_iff (N := (layer R M n).toAddSubgroup)).mpr (open_layer R M n)

include R

lemma compact_module : CompactSpace M :=
  have := _root_.IsModuleTopology.isTopologicalAddGroup R M
  Module.Finite.compactSpace R M

lemma layer_mem (n : ℕ) : (layer R M n : Set M) ∈ 𝓝 0 :=
  (open_layer R M n).mem_nhds (layer R M n).zero_mem

lemma t2_module : T2Space M := by
  have := _root_.IsModuleTopology.isTopologicalAddGroup R M
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro x nx
  obtain ⟨n, h⟩ := not_forall.mp (mt (zero_of_mem R M) nx)
  exact ⟨_, layer_mem R M n, h⟩

lemma closed_submodule (S : Submodule R M) : IsClosed (S : Set M) :=
  have := _root_.IsModuleTopology.isTopologicalAddGroup R M
  have := t2_module R M
  (Submodule.isCompact_of_fg (IsNoetherian.noetherian S)).isClosed

lemma basis_module : (𝓝 (0 : M)).HasBasis (fun _ => True) (fun n => (layer R M n : Set M)) := by
  have := compact_module R M
  refine (nhds_basis_opens _).to_hasBasis' ?_ (fun n _ => layer_mem R M n)
  rintro U ⟨h, o⟩
  obtain ⟨n, H⟩ := compact_directed (fun n => (layer R M n : Set M)) (fun _ => closed_submodule R M _)
    (layer_antitone R M).directed_ge o (fun _ hx => (zero_of_mem R M hx).symm ▸ h)
  exact ⟨n, trivial, H⟩

lemma linear_module : IsLinearTopology R M :=
  IsLinearTopology.mk_of_hasBasis _ (basis_module R M)

end Top

lemma linear : IsLinearTopology R R := linear_module R R

lemma basis : (𝓝 (0 : R)).HasBasis (fun _ => True) (fun n : ℕ => (maximalIdeal R ^ n : Ideal R)) := by
  simpa only [layer_self] using basis_module R R

lemma isModuleTopology [Module.Finite R M] [t : TopologicalSpace M]
    [T2Space M] [ContinuousAdd M] [ContinuousSMul R M] : IsModuleTopology R M := by
  have haveC : @CompactSpace M (moduleTopology R M) := by
    let := moduleTopology R M
    exact compact_module R M
  have h := @Continuous.isClosedEmbedding M M (moduleTopology R M) t haveC _ id
    (continuous_id_iff_le.mpr (moduleTopology_le R M)) Function.injective_id
  constructor
  obtain ⟨⟨⟨e⟩, _⟩, _⟩ := h
  simpa only [induced_id] using e.symm

include R in
lemma of_finite (S : Type*) [CommRing S] [TopologicalSpace S] [IsLocalRing S] [Algebra R S]
    [Module.Finite R S] [IsModuleTopology R S] : Tight S where
  t2Space := t2_module R S
  compactSpace := compact_module R S
  topRing := IsModuleTopology.isTopologicalRing R S
  noetherian := IsNoetherianRing.of_finite R S

lemma of_discrete (S : Type*) [CommRing S] [TopologicalSpace S] [IsLocalRing S]
    [Finite S] [DiscreteTopology S] : Tight S where

section Maps
variable {R}

lemma le_ker {S : Type*} [Ring S] [Finite S] (f : R →+* S) :
    ∃ n : ℕ, maximalIdeal R ^ n ≤ RingHom.ker f :=
  have : Finite (R ⧸ RingHom.ker f) := Finite.of_equiv _ f.quotientKerEquivRange.toEquiv.symm
  exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

lemma continuous_finite {S : Type*} [Ring S] [Finite S] [TopologicalSpace S] (f : R →+* S) :
    Continuous f := by
  obtain ⟨n, h⟩ := le_ker f
  have := discrete_level R n
  have : Continuous (Ideal.Quotient.lift _ f (fun _ hx => h hx)) := continuous_of_discreteTopology
  exact this.comp (Submodule.continuous_mkQ _)

variable {S : Type*} [CommRing S] [TopologicalSpace S] [Tight S]

lemma isLocalHom (f : R →+* S) : IsLocalHom f := by
  obtain ⟨n, h⟩ := le_ker ((Ideal.Quotient.mk (maximalIdeal S)).comp f)
  apply ((local_hom_TFAE f).out 1 4).mpr
  intro x hx
  have hh := h (Ideal.pow_mem_pow hx n)
  rw [RingHom.mem_ker, RingHom.comp_apply, map_pow f, Ideal.Quotient.eq_zero_iff_mem] at hh
  change f x ∈ maximalIdeal S
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance n hh

lemma maps_pow (f : R →+* S) (n : ℕ) :
    maximalIdeal R ^ n ≤ Ideal.comap f (maximalIdeal S ^ n) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (((local_hom_TFAE f).out 1 3).mp (isLocalHom f)) _

lemma continuous (f : R →+* S) : Continuous f := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, (basis R).tendsto_iff (basis S)]
  exact fun n _ => ⟨n, trivial, fun _ hx => maps_pow f n hx⟩

lemma continuousSMul [Algebra R S] : ContinuousSMul R S := by
  constructor
  simp only [Algebra.smul_def]
  exact ((continuous (algebraMap R S)).comp continuous_fst).mul continuous_snd

end Maps

lemma complete_ideal [Module.Finite R M] {I : Ideal R} (h : I ≠ ⊤) : IsAdicComplete I M where
  toIsHausdorff := .of_isLocalRing I M h
  prec' f hf := by
    let := moduleTopology R M
    have := compact_module R M
    have := _root_.IsModuleTopology.isTopologicalAddGroup R M
    let t (n : ℕ) : Set M := {x | f n ≡ x [SMOD I ^ n • (⊤ : Submodule R M)]}
    have c (n) : IsClosed (t n) := by
      simp only [t, SModEq.sub_mem]
      exact (closed_submodule R M _).preimage (continuous_const.sub continuous_id)
    have d (n : ℕ) : t (n+1) ⊆ t n := fun x hx =>
      (hf (Nat.le_succ n)).trans (SModEq.mono
        (Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ n)) le_rfl) hx)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t d (fun n => ⟨f n, rfl⟩) (c _).isCompact c
    exact ⟨x, Set.mem_iInter.mp hx⟩

lemma complete [Module.Finite R M] : IsAdicComplete (maximalIdeal R) M :=
  complete_ideal R M (Ideal.IsMaximal.ne_top inferInstance)

section Embedding
variable [TopologicalSpace M] [IsModuleTopology R M] [Module.Finite R M]

lemma layer_embedding : IsClosedEmbedding (fun x n => (layer R M n).mkQ x) := by
  have := compact_module R M
  have := discrete_layer R M
  refine (continuous_pi (fun n => (layer R M n).continuous_mkQ)).isClosedEmbedding ?_
  intro x y h
  refine sub_eq_zero.mp (zero_of_mem R M (fun n => ?_))
  rw [← Submodule.Quotient.mk_eq_zero]
  change (layer R M n).mkQ (x-y) = _
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun h n)

lemma continuous_iff_layer {X : Type*} [TopologicalSpace X] (f : X → M) :
    Continuous f ↔ ∀ n, IsLocallyConstant ((layer R M n).mkQ ∘ f) := by
  rw [(layer_embedding R M).continuous_iff, continuous_pi_iff]
  refine forall_congr' fun n => ?_
  have := discrete_layer R M n
  exact (IsLocallyConstant.iff_continuous _).symm

end Embedding

lemma continuous_iff_level {X : Type*} [TopologicalSpace X] (f : X → R) :
    Continuous f ↔ ∀ n : ℕ, IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal R ^ n) ∘ f) := by
  refine (continuous_iff_layer R R f).trans (forall_congr' fun n => ?_)
  rw [layer_self]
  rfl

section Examples

variable (p : ℕ) [Fact p.Prime]

instance padicInt : Tight ℤ_[p] where

open scoped PowerSeries.WithPiTopology in
instance powerSeries : Tight (PowerSeries R) where
  compactSpace := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → R))

lemma prime_mem [Algebra ℤ_[p] R] : (p : R) ∈ maximalIdeal R := by
  rw [← map_natCast (algebraMap ℤ_[p] R)]
  have h := maps_pow (algebraMap ℤ_[p] R) 1
  rw [pow_one, pow_one] at h
  apply h
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma torsion [Algebra ℤ_[p] R] [Finite M] :
    ∃ n : ℕ, (p : R)^n ∈ Module.annihilator R M := by
  obtain ⟨n, h⟩ := finite_test R M
  exact ⟨n, Module.mem_annihilator.mpr fun x => @h x ⟨_, Ideal.pow_mem_pow (prime_mem R p) n⟩⟩

end Examples
end Tight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
