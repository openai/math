module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.API

/-!
# Dividing by zeta

Applies whenever there is cancellation of the first trace after removing
the appropriate main term.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Pole

open Filter Sums Transfer Log

variable {ι : Type} {q : ι → ℕ} {Λ : ι → Multiset ℂ} {α Z : ℝ} {n : ℕ}

open scoped Classical in
private def removed (q : ι → ℕ) (α : ℝ) (n : ℕ) (S : Finset ι) (v : ι) : Multiset ℂ :=
  if v ∈ S then 0 else Multiset.replicate n ((q v : ℂ)^(m α))

private lemma factor_removed (g : GoodQ q) (S : Finset ι) (v : ι) (s : ℂ) :
    factor (q v) (removed q α n S v) s = zeta q S v (s - m α)^n := by
  have hq := g.ge v
  have hn : (q v : ℂ) ≠ 0 := by exact_mod_cast (show 0 < q v by omega).ne'
  by_cases hv : v ∈ S
  · simp [factor, removed, zeta, hv]
  · simp [factor, removed, zeta, hv, show -(s - m α) = m α + -s by ring, Complex.cpow_add _ _ hn]

/-- Sharp ratio and pole conclusions from the centered estimate. -/
public lemma detail_of_centered (g : GoodQ q) (hz : ∃ u, IsZeta q ∅ u)
    (h : Valid q Λ α) (hm : (m α : ℝ) ≤ α) (hn : 0 < n → Active α)
    (hr : Rate (aggregate q (fun v ↦ (Λ v).sum - n * (q v : ℂ)^(m α))) α 0 0 Z) :
    Detail q Λ α n Z := by
  classical
  have ratio (S : Finset ι) : ∃ f, SharpLog q
      (fun v s ↦ factor (q v) (Λ v) s / zeta q S v (s - m α)^n) α Z (maxBeta Z) f := by
    have he : (fun v s ↦ factor (q v) (Λ v) s / zeta q S v (s - m α)^n) =
        factors q Λ / factors q (removed q α n S) := by
      ext v s : 2
      simp [factors, factor_removed g]
    rw [he]
    apply ratio_rate g h
    · refine ⟨⟨n, ?_⟩, ?_⟩
      · intro v; by_cases hv : v ∈ S <;> simp [removed, hv]
      · intro v
        by_cases hv : v ∈ S
        · simp [removed, hv]
        intro x hx
        have he : x = _ := (Multiset.mem_replicate.mp (by simpa [removed, hv] using hx :
          x ∈ Multiset.replicate n ((q v : ℂ)^m α))).2
        have hq : 1 ≤ (q v : ℝ) := by exact_mod_cast (le_trans (by decide) (g.ge v))
        rw [he, norm_pow, Complex.norm_natCast, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hq hm
    · apply hr.congr_eventually
      apply aggregate_eventually
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v (hv : v ∉ S)
      simp [removed, hv]
  refine ⟨h, ⟨hn, ?_⟩, ratio⟩
  obtain ⟨f,hf⟩ := ratio ∅
  obtain ⟨u,hu,pu⟩ := hz
  refine ⟨fun s ↦ Complex.exp (f s) * u (s - m α)^n, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨ha,hne⟩ := hu (s - m α) (by simp; linarith)
    exact ⟨(hf.analytic s hs).cexp.mul
      ((ha.comp (f := fun z : ℂ ↦ z - m α) (analyticAt_id.sub analyticAt_const)).pow _),
      mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hne)⟩
  · have ht : 1 < (s - m α).re := by simp; linarith
    have hne : u (s - m α) / (s - m α - 1) ≠ 0 :=
      div_ne_zero (hu _ (show _ < (s - m α).re by linarith)).2
        (sub_ne_zero.mpr (fun e ↦ by simp [e] at ht))
    dsimp only
    rw [mul_div_assoc, ← div_pow]
    convert (hf.hasProd s hs).mul ((pu _ ht).pow n) using 1
    funext v
    have hv : zeta q ∅ v (s - m α) ≠ 0 :=
      fun h ↦ hne ((pu _ ht).unique (hasProd_zero_of_exists_eq_zero ⟨v,h⟩))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hv)]

end BSDSpec.Trace.Pole

public section
namespace BSDSpec.Trace

open Abelian BSD Filter Pole Log Transfer Sums

variable {K : Type} [Field K] [NumberField K] [Places K]
  {V W τ : Rho (Galois K)}
  {ℓ ℓ' : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]
  {E E' : IntermediateField ℚ ℂ} {α : ℝ}
  {Λ : FPlace K → Multiset ℂ}

local notation "Mixed" => IsMixed (standard K)

private lemma rate_places (K : Type) [Field K] [NumberField K] [Places K] (r : ℕ) (c : ℂ) :
    Rate (aggregate FPlace.q (fun v : FPlace K ↦ (v.q : ℂ)^r * c)) r r c 0 := by
  have h : Rate (aggregate FPlace.q (fun _ : FPlace K ↦ c)) 0 0 c 0 := by
    have ho : IsOpen ((1 : Galois K →* Unit).ker : Set (Galois K)) := by
      simp
    simpa using cheb 1 (fun _ ↦ ⟨1,rfl⟩) ho (b := fun _ ↦ c) (fun _ _ ↦ rfl)
      (c := fun _ ↦ c) (.of_forall fun _ ↦ rfl)
  simpa using h.pow_aggregate r (.of_forall fun _ ↦ rfl)

lemma Pole.detail_of_rate {n : ℕ} {Z : ℝ} (hv : Valid FPlace.q Λ α)
    (hn : 0 < n → Active α)
    (hr : Rate (aggregate FPlace.q (fun v ↦ (Λ v).sum)) α (m α) n Z) :
    Detail FPlace.q Λ α n Z := by
  have g : GoodQ (FPlace.q (K := K)) := standard_goodQ K
  apply detail_of_centered g (exists_zeta K _) hv hr.r_le hn
  refine Rate.zero_mean (r := m α) ?_ le_rfl (hr.r_nonneg.trans hr.r_le)
  simpa [mul_comm (n : ℂ), sub_eq_add_neg] using
    g.rate_add hr ((rate_places K (m α) (-n)).mono hr.r_le hr.Z_nonneg)
      (.of_forall fun _ ↦ rfl)

lemma Transfer.Quality.detail (h : Quality (standard K) ℓ E α V)
    (hv : Valid FPlace.q Λ α)
    (he : ∀ᶠ v in cofinite, (Λ v).sum = V.char v.arithFrob) :
    Detail FPlace.q Λ α (tate ℓ α V.ss)
      (cost K (V.dim - tate ℓ α V.ss) (Module.finrank ℚ E) α) := by
  apply detail_of_centered (standard_goodQ K) (exists_zeta K _) hv (m_le h.nonneg)
  · unfold Transfer.tate
    split
    · exact fun _ ↦ by assumption
    · omega
  · apply h.rate_centered
    filter_upwards [he] with v hv
    rw [hv, mul_comm]

lemma IsMixed.detail (h : Mixed ℓ E α V) (hv : Valid FPlace.q Λ α)
    (he : ∀ᶠ v in cofinite, (Λ v).sum = V.char v.arithFrob) :
    Detail FPlace.q Λ α (tate ℓ α V.ss)
      (cost K (V.dim - tate ℓ α V.ss) (Module.finrank ℚ E) α) :=
  h.quality.detail hv he

lemma IsMixed.hasPole (h : Mixed ℓ E α V) (hv : Valid FPlace.q Λ α)
    (he : ∀ᶠ v in cofinite, (Λ v).sum = V.char v.arithFrob) :
    HasPole FPlace.q Λ α (tate ℓ α V.ss) :=
  (h.detail hv he).hasPole

lemma IsMixed.exists_valid (h : Mixed ℓ E α V) :
    ∃ Λ : FPlace K → Multiset ℂ, Valid FPlace.q Λ α ∧
      ∀ᶠ v in cofinite, Λ v = V.roots v.arithFrob := by
  classical
  let P (v : FPlace K) := MixedAt E v.q α (V.roots v.arithFrob)
  refine ⟨fun v ↦ if P v then V.roots v.arithFrob else 0, ⟨⟨V.dim, ?_⟩, ?_⟩,
    (show ∀ᶠ v in cofinite, P v from h.mixedAt).mono fun v hv ↦ _root_.ite_eq_left hv⟩
  · intro v
    split <;> simp
  · intro v x
    split
    · rename_i hv; exact fun hx ↦ MixedAt.bound hv _ hx (.id ℂ)
    · simp

lemma IsMixed.tate_eq (h : Mixed ℓ E α V) (h' : Mixed ℓ' E' α W)
    (he : ∀ᶠ v : FPlace K in cofinite, V.char v.arithFrob = W.char v.arithFrob) :
    tate ℓ α V.ss = tate ℓ' α W.ss := by
  obtain ⟨Λ,hv,he₀⟩ := h.exists_valid
  have he₁ := he₀.mono fun v hv ↦ (congrArg Multiset.sum hv).trans (V.sum_roots _)
  exact (h.hasPole hv he₁).unique (h'.hasPole hv (he₁.mp (he.mono fun _ e e₁ ↦ e₁.trans e))) h.nonneg

/-! ## Artin twists -/

lemma IsMixed.artin (h : Mixed ℓ E α V) (ht : τ.Artin) :
    Mixed ℓ (compositum E τ) α (τ.dual.tprod V) := by
  have h0 := (ht.isPure_adjoin (ℓ := ℓ)).adj
  simpa [compositum, sup_comm _ E, Rho.adj, Rho.twist_one] using h0.isMixed.tprod_sup h

omit [Places K] in
lemma Pole.mult_eq_tate (V : Rho (Galois K)) (ht : τ.Artin) :
    mult ℓ α V.ss τ = tate ℓ α (τ.dual.tprod V).ss := by
  have := ht.dual.finite_quotient
  have e : (τ.dual.tprod V.ss).Iso (τ.dual.tprod V).ss :=
    Rho.iso_ss_of_char_eq (V.semisimple_ss.tprod_left _) (by ext; simp)
  unfold mult Transfer.tate
  split
  · rw [Rho.homDim_eq_invDim, untwist, Rho.tprod_twist]
    exact (e.twist _).invDim_eq
  · rfl

lemma IsMixed.twisted (h : Mixed ℓ E α V) (ht : τ.Artin) :
    Twisted (standard K) ℓ E α V τ := by
  unfold Twisted
  rw [Pole.mult_eq_tate V ht]
  exact ⟨h.artin ht, fun _ ↦ (h.artin ht).detail⟩

lemma IsMixed.mult_eq (h : Mixed ℓ E α V) (h' : Mixed ℓ' E' α W)
    (he : ∀ᶠ v : FPlace K in cofinite, V.char v.arithFrob = W.char v.arithFrob)
    (ht : τ.Artin) :
    mult ℓ α V.ss τ = mult ℓ' α W.ss τ := by
  rw [Pole.mult_eq_tate V ht, Pole.mult_eq_tate W ht]
  apply (h.artin ht).tate_eq (h'.artin ht)
  filter_upwards [he] with v hv
  rw [Rho.char_tprod, Rho.char_tprod, hv]

omit [NumberField K] [Places K] in
lemma Rho.Iso.mult_eq (i : V.Iso W) :
    mult ℓ α V τ = mult ℓ α W τ := by
  unfold mult
  split
  · exact (Iso.refl τ).homDim_eq (i.twist _)
  · rfl

end BSDSpec.Trace

end
end OAI.NumberTheory.BirchSwinnertonDyer
