module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Sieve
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Singular classes under extension and norm
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]

@[expose] def normU (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] : Lˣ →* Kˣ :=
  Units.map (Algebra.norm K)

variable [NumberField K] [NumberField L]
variable {q : ℕ}

open FractionalIdeal
open scoped nonZeroDivisors

/-- Clear denominators to work with integral ideals. -/
private lemma rep {x : M K q} (hx : x ∈ V K q) :
    ∃ u : Kˣ, ∃ a : 𝓞 K, ∃ I : Ideal (𝓞 K),
      algebraMap (𝓞 K) K a = u ∧ Ideal.span {a} = I ^ q ∧ cl q u = x := by
  obtain ⟨u, rfl⟩ := surj_cl q x
  rw [mem_V, Rill.mem_V] at hx
  obtain ⟨J, hJ⟩ := hx
  rw [toPrincipalIdeal_eq_iff, Units.val_pow_eq_pow_val] at hJ
  let d : Kˣ := Units.mk0 (algebraMap (𝓞 K) K J.val.den) <|
    (IsFractionRing.injective _ _).ne (nonZeroDivisors.coe_ne_zero _) |>.trans_eq (map_zero _)
  let v := d ^ q * u
  have e : spanSingleton (𝓞 K)⁰ (v : K) = ((J.val.num ^ q : Ideal _) : FractionalIdeal _ K) := by
    rw [coeIdeal_pow, ← den_mul_self_eq_num', mul_pow, ← hJ,
      spanSingleton_pow, spanSingleton_mul_spanSingleton]
    rfl
  have m := mem_spanSingleton_self (𝓞 K)⁰ (v : K)
  rw [e, mem_coeIdeal] at m
  obtain ⟨a, -, ha⟩ := m
  refine ⟨v, a, J.val.num, ha, coeIdeal_injective (K := K) ?_, ?_⟩
  · dsimp only
    rw [coeIdeal_span_singleton, ha, e]
  · dsimp only [v]
    rw [cl_mul, (cl_eq_zero q).mpr ⟨d, rfl⟩, zero_add]

private lemma of_rep {u : Kˣ} {a : 𝓞 K} {I : Ideal (𝓞 K)}
    (ha : algebraMap (𝓞 K) K a = u) (hI : Ideal.span {a} = I ^ q) : cl q u ∈ V K q := by
  rw [mem_V, Rill.mem_V]
  have e : (toPrincipalIdeal (𝓞 K) K u).val = (I : FractionalIdeal _ K) ^ q := by
    rw [← coeIdeal_pow, ← hI, coeIdeal_span_singleton, ha, coe_toPrincipalIdeal]
  by_cases h : q = 0
  · subst q
    refine ⟨1, Units.ext ?_⟩
    rw [e, pow_zero, pow_zero]
    rfl
  have hI : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    intro hf
    rw [hf, zero_pow h] at e
    exact Units.ne_zero _ e
  exact ⟨.mk0 _ hI, Units.ext e⟩

lemma via_mem_V (f : K →+* L) {x : M K q} (hx : x ∈ V K q) : via q f x ∈ V L q := by
  obtain ⟨u, a, I, ha, hI, rfl⟩ := rep hx
  rw [via_cl]
  have e := congrArg (Ideal.map (RingOfIntegers.mapRingHom f)) hI
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow] at e
  exact of_rep (congrArg f ha) e

lemma norm_mem_V [Algebra K L] {x : M L q} (hx : x ∈ V L q) :
    carries q (normU K) x ∈ V K q := by
  obtain ⟨u, a, I, ha, hI, rfl⟩ := rep hx
  rw [carries_cl]
  have e := congrArg (Ideal.relNorm (𝓞 K)) hI
  rw [Ideal.relNorm_singleton, map_pow] at e
  refine of_rep ?_ e
  rw [Algebra.algebraMap_intNorm (L := L), ha]
  rfl

omit [NumberField K] in
lemma stable_V [Algebra K L] (σ : G ≃* Gal(L/K)) : Stable (ride q σ) (V L q) :=
  fun g _ => via_mem_V (σ g).toRingHom

omit [NumberField K] in
lemma PV_le [Algebra K L] (σ : G ≃* Gal(L/K)) (a b : G) : PV q σ a b ≤ V L q := by
  rintro _ ⟨x, hx, rfl⟩
  exact (stable_V σ).mask_mem _ a b hx

section Units

private def Whole (f : Kˣ →* Lˣ) : Prop :=
  ∃ g : (𝓞 K)ˣ →* (𝓞 L)ˣ, ∀ x, f (Rill.rise K x) = Rill.rise L (g x)

omit [NumberField K] [NumberField L] in
private lemma whole_un (f : K →+* L) : Whole (un f) :=
  ⟨Units.map (RingOfIntegers.mapRingHom f : _ →* _), fun _ => Units.ext rfl⟩

private lemma whole_norm [Algebra K L] : Whole (normU K (L := L)) := by
  refine ⟨Units.map (Algebra.intNorm (𝓞 K) (𝓞 L)), fun x => Units.ext ?_⟩
  exact (Algebra.algebraMap_intNorm (L := L) x.val).symm

omit [NumberField K] [NumberField L] in
private lemma riseWhole {f : Kˣ →* Lˣ} (h : Whole f) {y} (hy : y ∈ (Rill.rise K).range) :
    f y ∈ (Rill.rise L).range := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨y, rfl⟩ := hy
  exact ⟨_, (hg y).symm⟩

omit [NumberField K] [NumberField L] in
lemma rise_un (f : K →+* L) {y} (hy : y ∈ (Rill.rise K).range) :
    un f y ∈ (Rill.rise L).range := riseWhole (whole_un f) hy

lemma rise_norm [Algebra K L] {y} (hy : y ∈ (Rill.rise L).range) :
    normU K y ∈ (Rill.rise K).range := riseWhole whole_norm hy

lemma cl_mem_V {y} (hy : y ∈ (Rill.rise L).range) : cl q y ∈ V L q := by
  obtain ⟨x, rfl⟩ := hy
  rw [mem_V]
  exact Rill.ray_le L q ⟨x, rfl⟩

@[expose] def T (L : Type) [Field L] (q : ℕ) : AddSubgroup (M L q) :=
  ((Units.torsion L).map (Rill.ray L q)).toAddSubgroup

omit [NumberField L] in
lemma mem_T {x : M L q} :
    x ∈ T L q ↔ ∃ y ∈ Units.torsion L, cl q (Rill.rise L y) = x := Iff.rfl

lemma T_le : T L q ≤ V L q := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_T.mp hx
  exact cl_mem_V ⟨_, rfl⟩

instance [NeZero q] : Finite (T L q) :=
  Finite.of_injective _ (AddSubgroup.inclusion_injective T_le)

omit [NumberField K] [NumberField L] in
private lemma TWhole {f : Kˣ →* Lˣ} (h : Whole f) {x : M K q} (hx : x ∈ T K q) :
    carries q f x ∈ T L q := by
  obtain ⟨y, hy, rfl⟩ := mem_T.mp hx
  obtain ⟨g, hg⟩ := h
  rw [carries_cl, hg]
  refine mem_T.mpr ⟨_, ?_, rfl⟩
  obtain ⟨n, hn, he⟩ := ((CommGroup.mem_torsion y).mp hy).exists_pow_eq_one
  exact (CommGroup.mem_torsion _).mpr <| isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, by rw [← map_pow, he, map_one]⟩

omit [NumberField K] [NumberField L] in
lemma via_mem_T (f : K →+* L) {x : M K q} (hx : x ∈ T K q) : via q f x ∈ T L q :=
  TWhole (whole_un f) hx

omit [NumberField K] [NumberField L] in
lemma stable_T [Algebra K L] (σ : G ≃* Gal(L/K)) : Stable (ride q σ) (T L q) :=
  fun g _ => via_mem_T (σ g).toRingHom

lemma norm_mem_T [Algebra K L] {x : M L q} (hx : x ∈ T L q) :
    carries q (normU K) x ∈ T K q := TWhole whole_norm hx

end Units

omit [NumberField K] [NumberField L] in
lemma via_mem_U (f : K →+* L) {x : M K q} (hx : x ∈ U K q) : via q f x ∈ U L q := by
  obtain ⟨y, rfl⟩ := (mem_U q).mp hx
  rw [via_cl]
  exact cl_mem_U q (rise_un f ⟨_, rfl⟩)

lemma norm_mem_U [Algebra K L] {x : M L q} (hx : x ∈ U L q) :
    carries q (normU K) x ∈ U K q := by
  obtain ⟨y, rfl⟩ := (mem_U q).mp hx
  rw [carries_cl]
  exact cl_mem_U q (rise_norm ⟨_, rfl⟩)

omit [NumberField K] [NumberField L] in
lemma stable_U [Algebra K L] (σ : G ≃* Gal(L/K)) : Stable (ride q σ) (U L q) :=
  fun g _ => via_mem_U (σ g).toRingHom

omit [NumberField K] [NumberField L] in
lemma orbitY_le_U [Algebra K L] (σ : G ≃* Gal(L/K)) {y} (hy : y ∈ (Rill.rise L).range) :
    orbitY q σ y ≤ U L q :=
  orbitY_le q σ y fun g => (stable_U σ) g _ (cl_mem_U q hy)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
