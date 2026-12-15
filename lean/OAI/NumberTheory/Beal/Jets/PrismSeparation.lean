module

public import OAI.NumberTheory.Beal.Jets.PrismTensor
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

def Match (σ τ : Branch p K) :=
  ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1

private lemma residue_trans {x y z : ℂ_[p]} (hx : ‖x-y‖ < 1) (hy : ‖z-y‖ < 1) :
    ‖x-z‖ < 1 := by
  rw [show x-z = _ from (sub_add_sub_cancel x y z).symm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt hx ((norm_sub_rev ..).trans_lt hy))

omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 :=
  residue_trans (ht x) (hu x)

private def v (σ : Branch p K) : FinPlace K := (PPlace.ofHom p σ).val

@[simp] private lemma v_abv (σ : Branch p K) x : (v σ).abv x = ‖σ x‖ :=
  PPlace.abv_ofHom ..

private lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  refine Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top (fun x hx => ?_)
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  have hlt : ‖σ x ^ p.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx p.prop.ne_zero
  rw [← sub_add_cancel (τ x) (σ x ^ p.val)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h x) hlt)

section Inertia

variable [IsGalois ℚ K]

private lemma card_inertia (P : FinPlace K) :
    Nat.card (P.asIdeal.inertia Gal(K/ℚ)) = P.e := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal Gal(K/ℚ)]
  rfl

private lemma card_match (σ : Branch p K) :
    Nat.card {τ // Match σ τ} ≤ (v σ).e := by
  rcases isEmpty_or_nonempty {τ // Match σ τ} with h|⟨⟨τ,ht⟩⟩
  · simp
  let := τ.toAlgebra
  let e : Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  have he υ x : τ (e υ x) = υ x := RingHom.congr_fun (e.symm_apply_apply υ) x
  rw [ht.place, ← card_inertia]
  have hm υ (hu : Match σ υ) : e υ ∈ (v τ).asIdeal.inertia Gal(K/ℚ) := by
    intro x
    change _ ∈ (v τ).asIdeal
    rw [← FinPlace.abv_lt_one_iff, v_abv]
    change ‖τ (e υ x - x)‖ < 1
    rw [map_sub, he]
    exact hu.overlap ht x
  exact Nat.card_le_card_of_injective (fun υ => ⟨_, hm υ υ.property⟩)
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

end Inertia

private def radius (σ : Branch p K) := (v σ).step⁻¹

private lemma rad_pos (σ : Branch p K) : 0 < radius σ :=
  inv_pos.mpr (v σ).step_pos

private lemma rad_lt (σ : Branch p K) : radius σ < 1 :=
  inv_lt_one_of_one_lt₀ (v σ).one_lt_step

private lemma rad_pow (σ : Branch p K) :
    radius σ ^ (v σ).e = ‖(p.val : ℂ_[p])‖ := by
  rw [radius, inv_pow, FinPlace.step_pow_e, Local.norm_p, v, (PPlace.ofHom p σ).property]

private lemma rad_attained (σ : Branch p K) : ∃ x : 𝓞 K, ‖σ x‖ = radius σ := by
  obtain ⟨x,hx⟩ := (v σ).valuation_exists_uniformizer' K
  refine ⟨x, ?_⟩
  rw [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
  exact hx

variable (F : Fontaine p)

/-- vanishing test element -/
def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K) : F.R K :=
  F.const K x - F.incl K (F.br s (σ x))

lemma ev_test (s) (σ τ : Branch p K) (x) :
    F.ev s τ (F.test s σ x) = τ x - σ x := by
  rw [test, map_sub, ev_const, ev_incl, F.br_spec _ (branch_norm ..)]

lemma ev_test_self (s) (σ : Branch p K) (x) :
    F.ev s σ (F.test s σ x) = 0 := by rw [ev_test, sub_self]

lemma ev_succ_test (s) (σ τ : Branch p K) (x) :
    F.ev (s+1) τ (F.test s σ x) = τ x - σ x ^ p.val := by
  rw [test, map_sub, ev_const, ev_incl, F.br_succ _ (branch_norm ..)]

open Filter in
/-- A mismatch detector. -/
private lemma mismatch (s) {σ τ : Branch p K} (h : ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ F.ev (s+1) τ x = 1 ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ < radius σ := by
  have : ∃ y : 𝓞 K, 1 ≤ ‖τ y - σ y ^ p.val‖ := by
    unfold Match at h
    simpa using h
  obtain ⟨y,hy⟩ := this
  rw [← F.ev_succ_test s] at hy
  let c := (F.ev (s+1) τ (F.test s σ y))⁻¹
  have hc : ‖c‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  let z := F.test s σ y * F.incl K (F.br (s+1) c)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ υ, Match σ υ → ‖F.ev (s+1) υ z‖ ^ n < radius σ := by
    refine eventually_all.mpr (fun υ => eventually_all.mpr (fun hu => ?_))
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ?_).eventually
      (gt_mem_nhds (rad_pos σ))
    calc
      _ ≤ ‖F.ev (s+1) υ (F.test s σ y)‖ := F.norm_ev_le_of_dvd _ _ (dvd_mul_right ..)
      _ < 1 := by rw [ev_succ_test]; exact hu _
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨z ^ n, ?_, ?_, fun υ hu => by rw [map_pow, norm_pow]; exact hp' υ hu⟩
  · rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  · rw [map_pow, map_mul, ev_incl, F.br_spec _ hc,
      mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]

private lemma separate (s) (σ : Branch p K) (T : Finset (Branch p K))
    (h : ∀ τ ∈ T, ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ (∀ τ ∈ T, F.ev (s+1) τ x = 1) ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ = radius σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := rad_attained σ
    refine ⟨F.test s σ y, F.ev_test_self .., by simp, fun υ hu => ?_⟩
    have h' : ‖υ y‖ = radius σ := by rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ (rad_pos σ) (rad_lt σ) p.prop.one_lt
  | @insert τ T _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih (fun υ hu => h _ (Finset.mem_insert_of_mem hu))
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s (h _ (Finset.mem_insert_self τ T))
    refine ⟨x - (x-1)*y, by simp [hx,hy], ?_, ?_⟩
    · intro υ hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [hyt]
      · simp [hxT _ hu]
    · intro υ hu
      rw [map_sub, norm_sub_of_lt, hxm _ hu]
      rw [hxm _ hu]
      exact (F.norm_ev_le_of_dvd _ _ (dvd_mul_left ..)).trans_lt (hym _ hu)

variable [IsGalois ℚ K]

private lemma candidate (s) (σ : Branch p K) :
    ∃ x, F.ev s σ x = 0 ∧ (∏ τ, ‖F.ev (s+1) τ x‖) = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ (Finset.univ.filter (fun τ => ¬ Match σ τ))
    (fun τ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,(F.kernel_prod_bound hx).antisymm ?_⟩
  rw [← rad_pow σ, ← Fintype.prod_subtype_mul_prod_subtype (Match σ)]
  have h1 (τ : {τ // Match σ τ}) := hxm τ τ.property
  have h2 (τ : {τ // ¬ Match σ τ}) := hxt τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ.property⟩)
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one (rad_pos σ).le (rad_lt σ).le
  simpa [Nat.card_eq_fintype_card] using card_match σ

variable (K) in
/-- Factorization theorem. -/
lemma factor (s) :
    ∃ e : Branch p K → F.R K, F.xi K s = ∏ σ, e σ ∧ ∀ σ, F.ev s σ (e σ) = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s
  -- Their product divisible by ξ; and the forward-shift test
  -- detects that the quotient has to be a unit.
  obtain ⟨u,hu⟩ := F.xi_dvd s (∏ σ, e σ) (fun σ => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ _) (he σ))
  have hu' : IsUnit u := by
    apply F.unit_of_prod (s+1)
    have h : (∏ τ, ‖F.ev (s+1) τ (∏ σ, e σ)‖) =
        ‖(p.val : ℂ_[p])‖ ^ Fintype.card (Branch p K) := by
      simp only [map_prod,norm_prod]
      rw [Finset.prod_comm]
      simp only [hp,Finset.prod_const,Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact (mul_eq_left₀ (pow_pos (normP_pos p) _).ne').mp h |>.ge
  -- Absorb the unit in any branch.
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu'
  let τ : Branch p K := Classical.ofNonempty
  refine ⟨fun σ => e σ * (if σ = τ then z else 1), ?_, fun σ => by rw [map_mul, he, zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]

end Fontaine
end OAI.NumberTheory.Beal.Jets
