module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Induced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# First transfer, unweighted

For a trimmed input, estimate the prime sums with no finite quotient
class function, recovering the mean from invariants when the weight
is zero. Needed also after changing embedding on the output side.

1. Over ℚ, with nonnegative cyclotomic powers excluded: matrix coefficient bound.
2. Restore small powers (trivial error estimate), and weight-zero trivial
   summands (zeta).
3. Number fields: coinduce to ℚ (also giving the index contribution to
   the cost), then restore places of higher residue degree (sparse).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl

open Sums Filter BSD NumberField
open scoped Abelian

variable {K : Type} [Field K] [NumberField K] [Places K]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {E : IntermediateField ℚ ℂ} {α : ℝ}

variable (σ : ℂ →+* ℂ)

section Rational

variable {V : Rho (GalAbs ℚ)}

private lemma rate_matrix (h : Quality (standard ℚ) ℓ E α V)
    (hs : V.Semisimple) (hx : ∀ n, (chi ℚ ℓ n).homDim V = 0) :
    Rate (seq σ V) α 0 0 (cost ℚ V.dim (Module.finrank ℚ E) α) := by
  have := h.finite
  have : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := h.finite }
  obtain ⟨T, r, hw, hZ, hc⟩ := h.exists_run (fun n => hs.excludes _ (hx n)) σ
  have hr : Rate (aggregate FPlace.q r.atPlace) α 0 0 T.Z := by rw [← hw]; exact r.rate
  exact (hr.mono le_rfl hZ).congr_aggregate hc

private lemma trivial_primes :
    Rate (seq σ (Rho.triv (GalAbs ℚ))) 0 0 (base 0 (Rho.triv (GalAbs ℚ))) 0 := by
  simp [base, Rho.invDim_triv]
  refine rate_primes.congr fun n _ => ?_
  simp [seq, aggregate_rat]

private lemma rat (g : GoodQ (FPlace.q : FPlace ℚ → ℕ))
    (h : Quality (standard ℚ) ℓ E α V)
    (hs : V.Semisimple) (ht : Trim ℓ α V) :
    Rate (seq σ V) α 0 (base α V) (cost ℚ V.dim (Module.finrank ℚ E) α) := by
  induction hk : V.dim using Nat.strong_induction_on generalizing V with
  | h k ih =>
    subst k
    by_cases hx : ∀ n, (chi ℚ ℓ n).homDim V = 0
    · rw [base_vanish ℓ α (hx 0)]
      exact rate_matrix σ h hs hx
    obtain ⟨n, hn⟩ := not_forall.mp hx
    let X := chi ℚ ℓ n
    have hor := ht n hn
    have hle : (n : ℝ) ≤ α := by
      rcases hor with h | ⟨rfl, rfl⟩
      · linarith
      · simp
    obtain ⟨W, e⟩ := hs.split_irred (Rho.irred_line _) hn
    have hdim : W.dim < V.dim := by rw [e.dim_eq, Rho.dim_prod, Rho.dim_line]; omega
    have hx' := Quality.line_tate ℚ ℓ h.finite n
    have hw := ih W.dim hdim (h.sub_piece (hx'.weaken hle) e)
      (hs.congr e).of_prod_right (ht.right e) rfl
    have hX : Rate (seq σ X) α 0 (base α X) 0 := by
      rcases hor with hm | ⟨rfl, rfl⟩
      · rw [base, _root_.ite_eq_right (by linarith : α ≠ 0)]
        exact .of_lower le_rfl h.nonneg le_rfl ((seq_growth σ g hx').mono hm)
      · simpa [X, chi_zero] using trivial_primes σ
    rw [base_split e]
    refine g.rate_add (hX.mono le_rfl (cost_nonneg h.nonneg))
      (hw.mono le_rfl (cost_mono hdim.le le_rfl h.nonneg)) (Eventually.of_forall fun v => ?_)
    rw [e.char_eq, Rho.char_prod, map_add]

end Rational

variable {V : Rho (GalAbs K)}
    (g : GoodQ (FPlace.q : FPlace K → ℕ))

include g

/-- For a trimmed representation (unweighted case). -/
public theorem rate_trim (g' : GoodQ (FPlace.q : FPlace ℚ → ℕ))
    (h : Quality (standard K) ℓ E α V)
    (hs : V.Semisimple) (ht : Trim ℓ α V) :
    Rate (seq σ V) α 0 (base α V) (cost K V.dim (Module.finrank ℚ E) α) := by
  obtain ⟨i, h', hg, hsmall⟩ := induced_compare σ g g' h hs
  have hr := rat σ g' h' (hs.induced i) (ht.induced i)
  have he : cost ℚ (V.induced i).dim (Module.finrank ℚ E) α =
      cost K V.dim (Module.finrank ℚ E) α := by
    simp [cost, V.dim_induced, mul_pow]
  rw [he, base_induced] at hr
  simpa only [add_sub_cancel, add_zero] using hr.add
    (.of_small hr.r_nonneg hr.r_le hr.Z_nonneg hg hsmall)

open scoped BigOperators

/-- Restore any class function. -/
public lemma cheb_aux (g' : GoodQ (FPlace.q : FPlace ℚ → ℕ))
    {D : Type} [Group D] [Fintype D]
    (π : GalAbs K →* D) (hπ : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (GalAbs K)))
    {b : D → ℂ} (hb : ClassFn b) :
    Rate (aggregate FPlace.q (fun v => b (π v.arithFrob))) 0 0 (𝔼 d, b d) 0 := by
  apply hb.induction
  · simp
    exact .zero_aggregate le_rfl le_rfl le_rfl (Eventually.of_forall fun _ => rfl)
  · intro a c ha hc
    simp only [Pi.add_apply, Finset.expect_add_distrib]
    exact g.rate_add ha hc (Eventually.of_forall fun _ => rfl)
  · intro z a ha
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect]
    exact ha.smul_aggregate z (Eventually.of_forall fun _ => rfl)
  · intro θ _ _
    let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
    let := Common.padicComplex ℓ
    have ha := artin_pull ho θ
    have hf : FiniteDimensional ℚ (compositum ⊥ θ) := finite_compositum inferInstance θ
    have hr := rate_trim (.id ℂ) g g'
      (Quality.artin ℓ hf ha (fun x => char_mem_compositum _ θ (π x)))
      ha.semisimple (trim_artin ℓ ha)
    simpa [seq, cost, base, θ.invDim_pull π hπ, Rho.expect_char] using hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl
