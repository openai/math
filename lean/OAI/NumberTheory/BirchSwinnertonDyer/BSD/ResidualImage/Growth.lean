module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Hermite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Jordan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density

/-!
# Uniform largeness of residual Galois images after a fixed base extension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Filter Topology Function Subgroup Common

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]
  (K : Type) [Field K] [Algebra (ZMod p) K]

lemma SmallDigits.conjugate {D : ℕ} {g : GLV (ZMod p) V} (hg : SmallDigits K D g)
    (x : GLV (ZMod p) V) : SmallDigits K D (x * g * x⁻¹) := by
  obtain ⟨t, hf, ht⟩ := hg
  refine ⟨t, hf, fun μ h ↦ ht μ ?_⟩
  rw [eig, Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange] at h ⊢
  rw [← x.charpoly_conj g.toLinearMap]
  exact h

variable [CharP K p]

omit [FiniteDimensional (ZMod p) V] in
lemma smallDigits_of_p_power (D : ℕ) {g : GLV (ZMod p) V} {n : ℕ}
    (h : g ^ (p^n) = 1) : SmallDigits K D g := by
  refine ⟨1, .inl rfl, fun μ hμ ↦ ⟨0, by simp, ?_⟩⟩
  simp only [Multiset.map_zero, Multiset.prod_zero]
  have hv := Module.End.HasEigenvalue.pow hμ (p^n)
  let f : GLV (ZMod p) V →* Module.End (ZMod p) V :=
    ⟨⟨LinearEquiv.toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩
  have he : g.toLinearMap ^ (p^n) = 1 := by
    change (f g) ^ _ = _
    rw [← map_pow, h, map_one]
  rw [← LinearMap.baseChange_pow, he, LinearMap.baseChange_one] at hv
  obtain ⟨x, hx⟩ := hv.exists_hasEigenvector
  refine sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p^n) ?_)
  rw [sub_pow_char_pow _ _ n (p := p)]
  refine (smul_eq_zero.mp
    (show _ • x = 0 by rw [sub_smul, ← hx.apply_eq_smul]; simp)).resolve_right hx.2

/-- Reduction of small-digit generation to studying prime-to-p quotients. -/
lemma generated_of_quotients {G : Type} [Group G]
    (ρ : G →* GLV (ZMod p) V) (U : Subgroup G) [hn : U.Normal] (hU : p.Coprime U.index) (D : ℕ)
    (h : ∀ {Q : Type} [Group Q] [Finite Q] (φ : ρ.range →* Q),
      let q := φ.comp ρ.rangeRestrict
      Surjective φ → ¬ p ∣ Nat.card Q →
      (∀ σ ∈ U, SmallDigits K D (ρ σ) → q σ = 1) → U ≤ q.ker) :
    U.map ρ ≤ Subgroup.closure {g | g ∈ U.map ρ ∧ SmallDigits K D g} := by
  have : Finite (GLV (ZMod p) V) := finite_GL
  let H := Subgroup.closure {g | g ∈ U.map ρ ∧ SmallDigits K D g}
  let N := (H.subgroupOf ρ.range).normalCore
  have mem : ∀ g : ρ.range, g.val ∈ U.map ρ → SmallDigits K D g.val → g ∈ N := by
    rintro ⟨_, hr⟩ ⟨σ, hσ, rfl⟩ hs ⟨_, τ, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨⟨_, hn.conj_mem σ hσ τ, ?_⟩, hs.conjugate K (ρ τ)⟩
    rw [map_mul, map_mul, map_inv]
    rfl
  have nd : ¬ p ∣ N.index := by
    let P : Sylow p ρ.range := default
    refine mt (dvd_trans · (index_dvd_of_le ?_)) P.not_dvd_index
    rintro ⟨_, σ, rfl⟩ hp
    obtain ⟨n, e⟩ := P.isPGroup' ⟨_, hp⟩
    have eq : ρ σ ^ (p^n) = 1 := congrArg (fun x : P ↦ x.val.val) e
    refine mem _ ?_ (smallDigits_of_p_power _ _ eq)
    have hc : U.index.Coprime (orderOf (ρ σ)) :=
      .of_dvd_right (orderOf_dvd_of_pow_eq_one eq) (hU.symm.pow_right _)
    have hm : ρ σ ^ U.index ∈ U.map ρ := ⟨_, U.pow_index_mem σ, map_pow ..⟩
    exact zpowers_le.mpr hm (mem_zpowers_pow_iff.mpr hc)
  rintro _ ⟨σ, hσ, rfl⟩
  suffices ρ.rangeRestrict σ ∈ N from (H.subgroupOf _).normalCore_le this
  refine (QuotientGroup.eq_one_iff _).mp
    (h (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective _) nd ?_ hσ)
  intro τ hτ hs
  exact (QuotientGroup.eq_one_iff _).mpr (mem _ ⟨τ, hτ, rfl⟩ hs)

end

variable (A : AV ℚ)

def Away (σ : GalAbs ℚ) (v : FPlace ℚ) : Prop :=
  σ ∈ v.inertia → ∀ p : Nat.Primes, p ≠ v.p →
    ∃ n : ℕ, (A.ρₙ p σ) ^ (p.val^n) = 1

lemma uniform_away : ∀ᶠ σ in 𝓝 1, ∀ v, Away A σ v := by
  have per (v : FPlace ℚ) : ∀ᶠ σ in 𝓝 1, Away A σ v := by
    obtain ⟨S, ho, h⟩ := A.uniform_ρₙ v
    have he := ho.mem_nhds (one_mem S)
    rw [v.isClosedEmbedding_loc.isInducing.nhds_eq_comap, map_one, Filter.mem_comap] at he
    obtain ⟨t, ht, hts⟩ := he
    filter_upwards [ht]
    rintro _ hσ ⟨τ, hτ, rfl⟩ p hne
    exact h p hne τ ⟨hts hσ, hτ⟩
  filter_upwards [(eventually_cofinite.mp A.eventually_goodAt).eventually_all
    |>.mpr (fun v _ ↦ per v)] with σ hσ v
  by_cases h : A.GoodAt v
  · intro hi p hne
    exact ⟨0, by rw [pow_zero, pow_one]; exact A.unram_ρₙ v h p hne hi⟩
  · exact hσ v h

lemma eig_root {p : Nat.Primes} {σ : GalAbs ℚ} {μ : AlgebraicClosure (ZMod p)}
    (h : eig (A.ρₙ p σ) μ) : (A.shortPoly p σ).IsRoot μ := by
  rwa [eig, Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange] at h

lemma tame_small :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ τ : Modular.Gq p, Modular.IsTameGen τ →
      SmallDigits (AlgebraicClosure (ZMod p)) (2*A.dim).factorial
        (A.ρₙ p ((ratPlace p).loc τ)) := by
  filter_upwards [A.tame_weights] with p hw τ hτ
  obtain ⟨t, ht, -, hd⟩ := hw τ hτ
  exact ⟨t, .inr ⟨_, Nat.factorial_pos _, ht ▸ IsPrimitiveRoot.orderOf t⟩,
    fun _ h ↦ hd _ (eig_root A h)⟩

lemma controlled_of_tame {W : Subgroup (GalAbs ℚ)}
    (ha : ∀ σ ∈ W, ∀ v, Away A σ v)
    (p : Nat.Primes) {Q : Type} [Group Q] [Finite Q]
    (φ : (A.ρₙ p).range →* Q) (hs : Surjective φ) (hQ : ¬ p.val ∣ Nat.card Q)
    {τ : Modular.Gq p} (hτ : Modular.IsTameGen τ) :
    let q := φ.comp (A.ρₙ p).rangeRestrict
    q ((ratPlace p).loc τ) = 1 → Controlled W q := by
  intro q ht
  have hk : IsOpen (q.ker : Set (GalAbs ℚ)) := by
    apply Subgroup.isOpen_of_mem_nhds
    filter_upwards [(A.lc_ρₙ p).eventually_eq 1] with σ hσ
    rw [map_one] at hσ
    have e : (A.ρₙ p).rangeRestrict σ = 1 := Subtype.ext hσ
    exact (congrArg φ e).trans (map_one φ)
  refine ⟨hs.comp (A.ρₙ p).rangeRestrict_surjective, hk, ?_⟩
  have kill {x : Q} {n : ℕ} (e : x^(p.val^n) = 1) : x = 1 :=
    orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd (.of_dvd_left
      (orderOf_dvd_of_pow_eq_one e) ((p.prop.coprime_iff_not_dvd.mpr hQ).pow_left n))
      (orderOf_dvd_natCard _))
  rintro v σ ⟨hw, hi⟩
  by_cases hv : p = v.p
  · have ev : v = ratPlace p := hv.symm
    subst v
    obtain ⟨s, hs', rfl⟩ := hi
    let S := q.ker.comap (ratPlace p).loc.toMonoidHom
    have ho : IsOpen (S : Set (Modular.Gq p)) := hk.preimage (ratPlace p).loc.continuous
    refine hτ.le S (S.isClosed_of_isOpen ho) ht ?_ hs'
    intro w hw
    obtain ⟨n, hn⟩ := ((Modular.Wq_tendsto hw).eventually
      (show ∀ᶠ x in 𝓝 1, x ∈ S from ho.mem_nhds (one_mem S))).exists
    change q ((ratPlace p).loc (w ^ _)) = 1 at hn
    rw [map_pow, map_pow] at hn
    exact kill hn
  · obtain ⟨n, e⟩ := ha σ hw v hi p hv
    have e' : (A.ρₙ p).rangeRestrict σ ^ _ = 1 := Subtype.ext e
    apply kill (n := n)
    rw [show q σ = φ _ from rfl, ← map_pow, e', map_one]

lemma eventually_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  eventually_cofinite.mpr <| by
    simp only [not_lt]
    exact (Set.finite_Iic n).preimage Subtype.val_injective.injOn

def Growing (U : Subgroup (GalAbs ℚ)) : Prop :=
  ∀ d : ℕ, ∃ B C : ℕ, d ≤ B ∧ ∀ᶠ p : Nat.Primes in cofinite, Window (U.map (A.ρₙ p)) B C

/-- Shrink once for bounded index and anti-concentration at arbitrarily high degrees. -/
theorem growth (U₀ : Subgroup (GalAbs ℚ)) (ho : IsOpen (U₀ : Set (GalAbs ℚ))) :
    ∃ U : Subgroup (GalAbs ℚ), U ≤ U₀ ∧ IsOpen (U : Set (GalAbs ℚ)) ∧ U.Normal ∧
      Growing A U := by
  obtain ⟨L, hL⟩ := GalAbs.exists_quotient_ker_subset
    (inter_mem (ho.mem_nhds (one_mem _)) (uniform_away A))
  obtain ⟨J, hJ⟩ := jordan (2*A.dim)
  obtain ⟨U, hu, hU, hn, hq⟩ :=
    shrink_virtually_abelian (GalAbs.quotient_openKer L.val) J
  refine ⟨U, fun _ hg ↦ (hL (hu hg)).1, hU, hn, fun d => ?_⟩
  obtain ⟨B, C, hd, hC⟩ := large_bounds (2*A.dim) (2*A.dim).factorial d
  refine ⟨B, C, hd, ?_⟩
  have hi : ∀ᶠ p : Nat.Primes in cofinite, (ratPlace p).inertia ≤ U :=
    FPlace.eventually_inertia_le hU
  filter_upwards [eventually_large C, eventually_large U.index, hi, tame_small A,
    eventually_large (2*A.dim)] with p hp hp' hi ht hm
  apply hC (K := AlgebraicClosure (ZMod p)) hp hm.le (A.finrank_short p).le
  refine generated_of_quotients _ _ _ (p.prop.coprime_iff_not_dvd.mpr (fun h ↦ hp'.not_ge
    (Nat.le_of_dvd (index_pos_of_isOpen hU) h))) _ ?_
  intro Q _ _ φ q hs hQ hk
  apply hq _ (hJ _ _ (A.finrank_short p) _ _ _ hs hQ)
  obtain ⟨τ, hτ⟩ := Modular.exists_isTameGen p
  exact controlled_of_tame A (fun _ h ↦ (hL h).2) p φ hs hQ hτ
    (hk _ (hi ⟨τ, hτ.mem, rfl⟩) (ht τ hτ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
