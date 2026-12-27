module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Orbit
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Branch evaluations and separation by character tests. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open PowerSeries
open P6
open scoped PowerSeries.WithPiTopology
open Common

variable {p : Primes} {k n : ℕ}

variable {χ : Chars p n} {ev : Λ p →+* ℂ}

theorem tests_fits (h : Tests (j p) (eta p k) χ ev) : Fits (j p) k χ :=
  fun _ ha => by rw [← h.2, eta_tors _ ha, h.1]

private theorem corners_branch {k' : ℕ} (h : Fits (j p) k χ) (h' : Fits (j p) k' χ) :
    (k : Brand.Branch p) = k' := by
  apply Brand.turn_injective
  ext d
  have hf := (h _ (tors_teich d)).symm.trans (h' _ (tors_teich d))
  have he := (scalar (j p)).injective hf
  rw [Brand.turn_nat, Brand.turn_nat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact PadicInt.ext he

theorem tests_unique {ev' : Λ p →+* ℂ}
    (h : Tests (j p) (eta p k) χ ev) (h' : Tests (j p) (eta p k) χ ev') : ev = ev' := by
  have hx : reduce p n (Brand.γ p) ^ p.val ^ n = 1 := by
    have e := pow_orderOf_eq_one (Brand.ρ p (Brand.rad p+n) (Brand.γ p))
    rw [Brand.order_γ] at e
    have e' := congrArg (down (Nat.le_add_left n (Brand.rad p))) e
    change down _ (reduce p _ _ ^ _) = _ at e'
    rwa [map_pow, down_reduce, map_one] at e'
  apply Brand.orbit_ext p (j := n)
  · rw [← eta_gamma k, h.2, ← map_pow, hx, map_one]
  · intro a; rw [h.1,h'.1]
  · rw [← eta_gamma k, h.2,h'.2]

private theorem tests_bundle (χ : Chars p n) :
    ∃ (k : ℕ) (ev : Λ p →+* ℂ), Tests (j p) (eta p k) χ ev ∧
      EC.Test p (Patch.wind k) (warp p) ev ∧ (split p).Paired k (warp p) ev χ := by
  obtain ⟨τ,f,h,t⟩ := (split p).test_label (warp p) χ
  rw [← ZMod.natCast_zmod_val τ] at h t
  exact ⟨τ.val,f,⟨h.comm,t.char⟩,h,t⟩

private theorem tests_of_cast {k' : ℕ} (he : (k : Brand.Branch p) = k')
    (h : Tests (j p) (eta p k) χ ev) : Tests (j p) (eta p k') χ ev := by
  have heta : eta p k = eta p k' := by unfold eta; rw [he]
  exact ⟨h.1, by rw [← heta]; exact h.2⟩

theorem tests_exists (χ : Chars p n) :
    ∃ k ev, Tests (j p) (eta p k) χ ev :=
  let ⟨k,ev,h,_⟩ := tests_bundle χ
  ⟨k,ev,h⟩

theorem tests_of_fits (h : Fits (j p) k χ) : ∃! ev, Tests (j p) (eta p k) χ ev := by
  obtain ⟨_,ev,h'⟩ := tests_exists χ
  have h'' := tests_of_cast (corners_branch (tests_fits h') h) h'
  exact ⟨ev,h'',fun _ hy => tests_unique hy h''⟩

private theorem tests_good (h : Tests (j p) (eta p k) χ ev) :
    EC.Test p (Patch.wind k) (warp p) ev ∧ (split p).Paired k (warp p) ev χ := by
  obtain ⟨k',ev',h',ht⟩ := tests_bundle χ
  have he := corners_branch (tests_fits h) (tests_fits h')
  rw [he, tests_unique (tests_of_cast he h) h']
  exact ht

theorem tests_paired (h : Tests (j p) (eta p k) χ ev) : (split p).Paired k (warp p) ev χ := (tests_good h).2

theorem tests_critical (h : Tests (j p) (eta p k) χ ev) : EC.Test p (Patch.wind k) (warp p) ev := (tests_good h).1

theorem tests_mass (k n : ℕ) (χ : Chars p n) (ev : Λ p →+* ℂ) (h : Tests (j p) (eta p k) χ ev) (x : Ω p) :
    ev (cut k x) = ∑ b, χ b * scalar (j p) (mass n b x) :=
  tests_paired h x

-- As in Comparator.Kato.LawLocal.dual_injective.
private theorem fourier_zero {D : Type} [CommGroup D] [Fintype D] (v : D → ℂ)
    (h : ∀ χ : D →* ℂ, ∑ b, χ b * v b = 0) : ∀ b, v b = 0 := by
  have hi : Function.Injective (fun b : D => (MonoidHom.eval b : (D →* ℂ) →* ℂ)) := by
    intro _ _ he
    exact (CommGroup.forall_apply_eq_apply_iff D (M := ℂ)).mp
      (fun φ => Units.ext (DFunLike.congr_fun he ((Units.coeHom ℂ).comp φ)))
  refine Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom (D →* ℂ) ℂ).comp _ hi) v ?_
  funext χ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ b, v b * χ b = 0
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (h χ)

theorem mass_zero (x : Ω p)
    (h : ∀ k (χ : Chars p n) ev, Tests (j p) (eta p k) χ ev → ev (cut k x) = 0) :
    ∀ b, mass n b x = 0 := by
  suffices hz : ∀ b, scalar (j p) (mass n b x) = 0 by simpa using hz
  refine fourier_zero _ fun χ => ?_
  obtain ⟨k,ev,ht⟩ := tests_exists χ
  rw [← tests_mass _ _ _ _ ht]
  exact h _ _ _ ht

theorem tests_zero (k n : ℕ) (f : Λ p)
    (h : ∀ (χ : Chars p n) ev, Tests (j p) (eta p k) χ ev → ev f = 0) :
    ∀ b, mass n b (fold k f) = 0 := by
  apply mass_zero
  intro k' χ ev ht
  by_cases he : (k' : Brand.Branch p) = k
  · have he' : cut k' = cut k :=
      AlgHom.ext fun x => congrArg (fun τ => (split p).cut τ x) he
    rw [he', cut_fold, map_mul, h _ _ (tests_of_cast he ht), mul_zero]
  · rw [cut_fold_ne _ he, map_zero]

theorem tests_sep (k : ℕ) {f g : Λ p}
    (h : ∀ n (χ : Deck p (n+1) →* ℂ) ev, Tests (j p) (eta p k) χ ev → ev f = ev g) : f = g := by
  have hz : fold k (f-g) = 0 := mass_sep fun n b => by
    rw [map_zero]
    exact tests_zero k _ _ (fun χ ev ht => by rw [map_sub,h _ _ _ ht,sub_self]) b
  have e := congrArg (cut k) hz
  rw [cut_fold,map_zero] at e
  have h2 : (2 : Λ p) ≠ 0 := by
    intro hz
    simpa [map_ofNat] using congrArg constantCoeff hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
