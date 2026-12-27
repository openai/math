module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MixedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak.Weak

/-!
# Purity at almost all places

Operations on representations with controlled weights. The structure
fields using a frame can equally be used with the standard frame over
a field with given Places data. In this file we usually deal with the
latter case to facilitate usage across the API.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian BSD Filter

variable {K L : Type} [Field K] [NumberField K] [Places K]
  {V W V' W' : Rho (Galois K)}
  {ℓ ℓ' : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]
  {E E' : IntermediateField ℚ ℂ} {α β : ℝ} {w w' : ℕ}

local notation "Pure" => IsPure (standard K)
local notation "Mixed" => IsMixed (standard K)
local notation "Agree" => AgreeRoots (standard K)

lemma IsPure.isMixed (h : Pure ℓ E w V) : Mixed ℓ E (w/2) V :=
  ⟨by positivity, h.finite, h.weak, h.unram, h.pureAt.mono fun _ hv ↦ hv.mixedAt⟩

lemma IsPure.mono (h : Pure ℓ E w V) (le : E ≤ E') [FiniteDimensional ℚ E'] :
    Pure ℓ E' w V :=
  ⟨inferInstance, h.weak, h.unram, h.pureAt.mono fun _ hv ↦ hv.mono le⟩

lemma IsMixed.mono (h : Mixed ℓ E α V) (le : E ≤ E') [FiniteDimensional ℚ E'] :
    Mixed ℓ E' α V :=
  ⟨h.nonneg, inferInstance, h.weak, h.unram, h.mixedAt.mono fun _ hv ↦ hv.mono le⟩

lemma IsMixed.weaken (h : Mixed ℓ E α V) (le : α ≤ β) : Mixed ℓ E β V :=
  ⟨h.nonneg.trans le, h.finite, h.weak, h.unram,
    h.mixedAt.mono fun v hv ↦ hv.weaken (FPlace.q_pos v) le⟩

lemma IsPure.of_char (h : Pure ℓ E w V) (hc : W.char = V.char)
    (le : V.ρ.ker ≤ W.ρ.ker) : Pure ℓ E w W :=
  ⟨h.finite, hc.symm ▸ h.weak, h.unram.mono fun _ hv ↦ hv.trans le, by
    rw [Rho.roots_eq_of_char hc]; exact h.pureAt⟩

lemma IsMixed.of_char (h : Mixed ℓ E α V) (hc : W.char = V.char)
    (le : V.ρ.ker ≤ W.ρ.ker) : Mixed ℓ E α W :=
  ⟨h.nonneg, h.finite, hc.symm ▸ h.weak, h.unram.mono fun _ hv ↦ hv.trans le, by
    rw [Rho.roots_eq_of_char hc]; exact h.mixedAt⟩

lemma IsPure.iso (h : Pure ℓ E w V) (i : V.Iso W) : Pure ℓ E w W :=
  h.of_char i.char_eq.symm i.ker_eq.le

lemma IsMixed.iso (h : Mixed ℓ E α V) (i : V.Iso W) : Mixed ℓ E α W :=
  h.of_char i.char_eq.symm i.ker_eq.le

lemma AgreeRoots.refl (V : Rho (Galois K)) : Agree V V :=
  .of_forall fun _ ↦ rfl

lemma AgreeRoots.symm (h : Agree V W) : Agree W V :=
  h.mono fun _ hv ↦ hv.symm

lemma AgreeRoots.trans (h : Agree V W) (h' : Agree W V') : Agree V V' :=
  h.mp (h'.mono fun _ hv' hv ↦ hv.trans hv')

lemma AgreeRoots.of_char (h : V.char = W.char) : Agree V W :=
  .of_forall fun _ ↦ congrFun (Rho.roots_eq_of_char h) _

lemma AgreeRoots.dim_eq (h : Agree V W) : V.dim = W.dim := by
  change ∀ᶠ v : FPlace K in cofinite, _ at h
  obtain ⟨v, hv⟩ := h.exists
  simpa using congrArg Multiset.card hv

/-! ## Tensor operations -/

lemma IsMixed.prod (h : Mixed ℓ E α V) (h' : Mixed ℓ E α W) :
    Mixed ℓ E α (V.prod W) where
  nonneg := h.nonneg
  finite := h.finite
  weak := (h.weak.add h'.weak).congr fun g ↦ (V.char_prod W g).symm
  unram := by
    rw [Rho.ker_prod]
    exact h.unram.mp (h'.unram.mono fun _ hv' hv ↦ le_inf hv hv')
  mixedAt := by
    filter_upwards [h.mixedAt, h'.mixedAt] with v hv hv'
    rw [Rho.roots_prod]
    exact hv.add hv'

lemma IsPure.prod (h : Pure ℓ E w V) (h' : Pure ℓ E w W) : Pure ℓ E w (V.prod W) where
  finite := h.finite
  weak := (h.isMixed.prod h'.isMixed).weak
  unram := (h.isMixed.prod h'.isMixed).unram
  pureAt := by
    filter_upwards [h.pureAt, h'.pureAt] with v hv hv'
    rw [Rho.roots_prod]
    exact hv.add hv'

lemma AgreeRoots.prod (h : Agree V V') (h' : Agree W W') :
    Agree (V.prod W) (V'.prod W') := by
  filter_upwards [h, h'] with v hv hv'
  rw [Rho.roots_prod, Rho.roots_prod, hv, hv']

lemma IsMixed.tprod (h : Mixed ℓ E α V) (h' : Mixed ℓ E β W) :
    Mixed ℓ E (α+β) (V.tprod W) where
  nonneg := add_nonneg h.nonneg h'.nonneg
  finite := h.finite
  weak := (h.weak.mul h'.weak).congr fun g ↦ (V.char_tprod W g).symm
  unram := by
    filter_upwards [h.unram, h'.unram] with v hv hv'
    exact (le_inf hv hv').trans (V.le_ker_tprod W)
  mixedAt := by
    filter_upwards [h.mixedAt, h'.mixedAt] with v hv hv'
    rw [Rho.roots_tprod]
    exact hv.tprod hv' (FPlace.q_pos v)

lemma IsPure.tprod (h : Pure ℓ E w V) (h' : Pure ℓ E w' W) :
    Pure ℓ E (w+w') (V.tprod W) where
  finite := h.finite
  weak := (h.isMixed.tprod h'.isMixed).weak
  unram := (h.isMixed.tprod h'.isMixed).unram
  pureAt := by
    filter_upwards [h.pureAt, h'.pureAt] with v hv hv'
    rw [Rho.roots_tprod]
    exact hv.tprod hv' (FPlace.q_pos v)

lemma AgreeRoots.tprod (h : Agree V V') (h' : Agree W W') :
    Agree (V.tprod W) (V'.tprod W') := by
  filter_upwards [h, h'] with v hv hv'
  rw [Rho.roots_tprod, Rho.roots_tprod, hv, hv']

lemma IsMixed.tprod_sup (h : Mixed ℓ E α V) (h' : Mixed ℓ E' β W) :
    Mixed ℓ (E ⊔ E') (α+β) (V.tprod W) := by
  have := h.finite
  have := h'.finite
  exact (h.mono le_sup_left).tprod (h'.mono le_sup_right)

lemma IsPure.tprod_sup (h : Pure ℓ E w V) (h' : Pure ℓ E' w' W) :
    Pure ℓ (E ⊔ E') (w+w') (V.tprod W) := by
  have := h.finite
  have := h'.finite
  exact (h.mono le_sup_left).tprod (h'.mono le_sup_right)

lemma AgreeRoots.dual (h : Agree V W) : Agree V.dual W.dual := by
  filter_upwards [h] with v hv
  rw [Rho.roots_dual, Rho.roots_dual, hv]

/-! ## Artin -/

lemma Rho.rho_eq {G : Type} [Group G] {X : Rho G} {a b : G}
    (h : a * b⁻¹ ∈ X.ρ.ker) : X.ρ a = X.ρ b := calc
  _ = X.ρ (a * b⁻¹) * X.ρ b := by rw [← map_mul]; simp
  _ = _ := by rw [MonoidHom.mem_ker.mp h, one_mul]

lemma Rho.Artin.isPure (h : V.Artin) [FiniteDimensional ℚ E] (he : ∀ g, V.char g ∈ E) :
    Pure ℓ E 0 V where
  finite := inferInstance
  weak := Weak.of_isLocallyConstant (by
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    refine ⟨(fun x ↦ x * g⁻¹) ⁻¹' (V.ρ.ker : Set _), ?_, ?_, ?_⟩
    · exact h.preimage (continuous_id.mul continuous_const)
    · simp
    · intro x hx
      exact congrArg (LinearMap.trace ℂ V) (Rho.rho_eq hx))
  unram := FPlace.eventually_inertia_le h
  pureAt := by
    let := h.finite_quotient
    exact .of_forall fun _ ↦ V.pureAt he _ _

lemma Rho.Artin.isPure_adjoin (h : V.Artin) :
    Pure ℓ (IntermediateField.adjoin ℚ (Set.range V.char)) 0 V := by
  let := h.finite_quotient
  have := V.finite_charField
  exact h.isPure fun g ↦ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩

lemma IsPure.triv [FiniteDimensional ℚ E] : Pure ℓ E 0 (Rho.triv _) :=
  Rho.artin_triv.isPure (by simp)

lemma IsPure.zero [FiniteDimensional ℚ E] : Pure ℓ E w (Rho.zero _) := by
  have h : Pure ℓ E 0 (Rho.zero _) := Rho.artin_zero.isPure (by simp)
  exact ⟨h.finite, h.weak, h.unram, .of_forall fun _ ↦ by rw [Rho.roots_zero]; exact .zero⟩

lemma IsMixed.zero [FiniteDimensional ℚ E] (ha : 0 ≤ α) : Mixed ℓ E α (Rho.zero _) :=
  (IsPure.zero (w := 0)).isMixed.weaken (by simpa using ha)

/-! ## Tate twists -/

private lemma eventually_ne (ℓ : Nat.Primes) : ∀ᶠ v : (standard K).V in cofinite, (FPlace.p v) ≠ ℓ :=
  FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)

lemma IsPure.tate [FiniteDimensional ℚ E] (n : ℕ) :
    Pure ℓ E (2*n) (Rho.line (cyclo K ℓ ^ n)) where
  finite := inferInstance
  weak := ((cyclo_weak K ℓ).pow n).congr (by simp)
  unram := by
    rw [Rho.ker_line]
    filter_upwards [eventually_ne ℓ] with v hv σ hσ
    rw [MonoidHom.mem_ker, MonoidHom.pow_apply, cyclo_inertia v hv hσ, one_pow]
  pureAt := by
    filter_upwards [eventually_ne ℓ] with v hv
    rw [Rho.roots_line, MonoidHom.pow_apply, cyclo_frob v hv]
    exact .tate n

lemma IsPure.twist (h : Pure ℓ E w V) (n : ℕ) :
    Pure ℓ E (w + 2*n) (V.twist (cyclo K ℓ ^ n)) := by
  have := h.finite
  exact (h.tprod (.tate n)).iso (V.tprod_line _)

lemma AgreeRoots.twist (h : Agree V W) (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (n : ℕ) :
    Agree (V.twist (cyclo K ℓ ^ n)) (W.twist (cyclo K ℓ' ^ n)) := by
  filter_upwards [h, eventually_ne ℓ, eventually_ne ℓ'] with v hv h1 h2
  rw [Rho.roots_twist, Rho.roots_twist, MonoidHom.pow_apply, MonoidHom.pow_apply,
    hv, cyclo_frob v h1, cyclo_frob v h2]

lemma Rho.roots_adj (V : Rho (Galois K)) (w : ℕ) (v : FPlace K) (h : v.p ≠ ℓ) :
    (V.adj ℓ w).roots v.arithFrob =
      (V.roots v.arithFrob).map (fun x ↦ (v.q : ℂ)^w * x⁻¹) := by
  rw [adj, roots_twist, roots_dual, MonoidHom.pow_apply, cyclo_frob v h, Multiset.map_map]
  rfl

omit [Places K] in
lemma Rho.weak_adj (h : Weak ℓ V.char) (w : ℕ) : Weak ℓ (V.adj ℓ w).char :=
  (((cyclo_weak K ℓ).pow w).mul (h.comp continuous_inv)).congr (by simp [adj])

lemma Rho.unram_adj (v : FPlace K) (h : v.inertia ≤ V.ρ.ker) (h1 : v.p ≠ ℓ) (w : ℕ) :
    v.inertia ≤ (V.adj ℓ w).ρ.ker := by
  refine le_trans ?_ (V.dual.le_ker_twist _)
  rw [ker_dual]
  refine le_inf h fun σ hσ ↦ ?_
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply, cyclo_inertia v h1 hσ, one_pow]

lemma IsPure.adj (h : Pure ℓ E w V) : Pure ℓ E w (V.adj ℓ w) where
  finite := h.finite
  weak := Rho.weak_adj h.weak w
  unram := by
    filter_upwards [h.unram, eventually_ne ℓ] with v hv h1
    exact Rho.unram_adj v hv h1 w
  pureAt := by
    filter_upwards [h.pureAt, eventually_ne ℓ] with v hv h1
    rw [V.roots_adj w v h1]
    exact hv.adj (FPlace.q_pos v)

lemma AgreeRoots.adj (h : Agree V W) (ℓ ℓ' : Nat.Primes)
    [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (w : ℕ) :
    Agree (V.adj ℓ w) (W.adj ℓ' w) :=
  h.dual.twist ℓ ℓ' w

/-! ## Restriction to field extensions -/

section
variable [Field L] [NumberField L] [Places L] [Algebra K L]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

omit [Places K] [Places L] in
abbrev Rho.restrict (V : Rho (Galois K)) :=
  V.pull (GalAbs.restrict i).toMonoidHom

open scoped LocalNorm in
lemma Rho.restrict_unram (v : FPlace L) (h : (v.below K).inertia ≤ V.ρ.ker) :
    v.inertia ≤ (V.restrict i).ρ.ker ∧
    (V.restrict i).roots v.arithFrob =
      (V.roots (v.below K).arithFrob).map (· ^ v.inertiaDeg K) := by
  let := v.completionAlg (K := K) rfl
  obtain ⟨σ, s⟩ := (v.isCompletionTower (K := K) rfl).exists_square_fin i IsAlgClosed.lift
  constructor
  · intro τ hτ
    change GalAbs.restrict i τ ∈ V.ρ.ker
    have := h ((s.mem_inertia_iff τ).mpr hτ)
    simpa [mul_assoc] using (inferInstance : V.ρ.ker.Normal).conj_mem' _ this σ
  · rw [← roots_pow]
    change V.roots (GalAbs.restrict i v.arithFrob) = _
    rw [← V.roots_conj σ, roots, roots]
    rw [rho_eq (h s.restrict_arithFrob)]

lemma IsMixed.restrict (h : Mixed ℓ E α V) :
    IsMixed (standard L) ℓ E α (V.restrict i) where
  nonneg := h.nonneg
  finite := h.finite
  weak := h.weak.comp (GalAbs.restrict i).continuous
  unram := ((FPlace.tendsto_below K).eventually h.unram).mono fun v hv ↦
    (Rho.restrict_unram i v hv).1
  mixedAt := by
    change ∀ᶠ v : FPlace L in cofinite, MixedAt E v.q α ((V.restrict i).roots v.arithFrob)
    filter_upwards [(FPlace.tendsto_below K).eventually (h.unram.and h.mixedAt)] with v hv
    rw [(Rho.restrict_unram i v hv.1).2, v.q_eq_pow K]
    exact hv.2.pow _

lemma IsPure.restrict (h : Pure ℓ E w V) :
    IsPure (standard L) ℓ E w (V.restrict i) where
  finite := h.finite
  weak := (h.isMixed.restrict i).weak
  unram := (h.isMixed.restrict i).unram
  pureAt := by
    change ∀ᶠ v : FPlace L in cofinite, PureAt E v.q w ((V.restrict i).roots v.arithFrob)
    filter_upwards [(FPlace.tendsto_below K).eventually (h.unram.and h.pureAt)] with v hv
    rw [(Rho.restrict_unram i v hv.1).2, v.q_eq_pow K]
    exact hv.2.pow _

lemma AgreeRoots.restrict (h : Agree V W)
    (hv : ∀ᶠ v : FPlace K in cofinite, v.inertia ≤ V.ρ.ker)
    (hw : ∀ᶠ v : FPlace K in cofinite, v.inertia ≤ W.ρ.ker) :
    AgreeRoots (standard L) (V.restrict i) (W.restrict i) := by
  change ∀ᶠ v : FPlace L in cofinite, (V.restrict i).roots v.arithFrob =
    (W.restrict i).roots v.arithFrob
  filter_upwards [(FPlace.tendsto_below K).eventually (hv.and (hw.and h))] with v h
  rw [(Rho.restrict_unram i v h.1).2, (Rho.restrict_unram i v h.2.1).2]
  exact congrArg _ h.2.2

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
