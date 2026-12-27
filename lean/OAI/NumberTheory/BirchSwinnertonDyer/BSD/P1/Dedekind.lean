module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Dedekind series and the Euler product

We identify Mathlib's Dedekind zeta function with the trivial-Artin Euler product
to the right of 1. Rather than expanding finite products into geometric series,
we multiply the Dirichlet series by successive local Euler polynomials. This
amounts to sieving out ideals divisible by the corresponding primes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open NumberField Ideal Filter Topology Complex

variable (K : Type) [Field K] [NumberField K]

theorem dedekind_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
  have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, hx, hxs⟩ := (h.and ((gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds)).exists
  apply LSeriesSummable.of_re_le_re (s := (x : ℂ)) (by exact hxs.le)
  by_contra h'
  have hz : dedekindZeta K x = 0 := tsum_eq_zero_of_not_summable h'
  exact hx (by rw [hz, mul_zero])

theorem dedekind_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (I.absNorm : ℂ)^(-s)) (dedekindZeta K s) := by
  let F (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let myFt (n) : Fintype (F n) := (_root_.Ideal.finite_setOfPred_absNorm_eq n).fintype
  let u (n : ℕ) := (n : ℂ)^(-s)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h : HasSum (fun n => (Fintype.card (F n) : ℂ) * u n) (dedekindZeta K s) := by
    apply (dedekind_summable K hs).hasSum.congr_fun
    intro n
    rw [LSeries.term_def]
    split
    · subst n; simp [u, hs0]
    · simp [u, cpow_neg, div_eq_mul_inv, F, Nat.card_eq_fintype_card]
  apply (Equiv.sigmaFiberEquiv (absNorm (S := 𝓞 K))).hasSum_iff.mp
  suffices hh : HasSum (fun p : Σ n, F n => u p.1) (dedekindZeta K s) from
    hh.congr_fun (fun ⟨_, I, rfl⟩ => rfl)
  apply h.sigma_of_hasSum
  · intro n
    simpa using hasSum_fintype (fun _ : F n => u n)
  · apply Summable.of_norm
    rw [summable_sigma_of_nonneg (by intro; positivity)]
    exact ⟨fun _ => (hasSum_fintype _).summable, h.summable.norm.congr fun n => by simp [tsum_fintype]⟩

variable {K} [Places K]

open IsDedekindDomain

open scoped Classical in
private def sift (f : Ideal (𝓞 K) → ℂ) (s : Finset (FPlace K)) (I : Ideal (𝓞 K)) :=
  if ∀ v ∈ s, ¬ I ≤ v.asIdeal then f I else 0

variable {f : Ideal (𝓞 K) → ℂ}

private lemma sift_mul (hmul : ∀ I J, f (I * J) = f I * f J)
    {s} {v : FPlace K} (hv : v ∉ s) (I : Ideal (𝓞 K)) :
    sift f s (v.asIdeal * I) = f v.asIdeal * sift f s I := by
  have h (w) (hw : w ∈ s) : v.asIdeal * I ≤ w.asIdeal ↔ I ≤ w.asIdeal := by
    have hne : ¬ v.asIdeal ≤ w.asIdeal := by
      intro hle
      have he := v.toPrime.isMaximal.eq_of_le w.toPrime.isPrime.ne_top hle
      have : v = w := FPlace.equivPrime.injective (HeightOneSpectrum.ext he)
      subst w; contradiction
    rw [w.toPrime.isPrime.mul_le, or_iff_right hne]
  unfold sift
  have he : (∀ w ∈ s, ¬ v.asIdeal * I ≤ w.asIdeal) ↔ (∀ w ∈ s, ¬ I ≤ w.asIdeal) :=
    ⟨fun g w hw => mt (h w hw).mpr (g w hw), fun g w hw => mt (h w hw).mp (g w hw)⟩
  by_cases h : ∀ w ∈ s, ¬ I ≤ w.asIdeal
  · rw [_root_.ite_eq_left (he.mpr h), _root_.ite_eq_left h, hmul]
  · rw [_root_.ite_eq_right (mt he.mp h), _root_.ite_eq_right h, mul_zero]

private lemma sift_sum (hmul : ∀ I J, f (I * J) = f I * f J)
    {c} (hf : HasSum f c) (s) :
    HasSum (sift f s) ((∏ v ∈ s, (1 - f v.asIdeal)) * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    exact hf.congr_fun fun _ => by simp [sift]
  | insert v s hv ih =>
    have hinj := mul_right_injective₀ (show v.asIdeal ≠ 0 from v.toPrime.ne_bot)
    rw [Finset.prod_insert hv, mul_assoc, sub_mul, one_mul]
    refine (ih.sub (f := sift f s) (g := fun I => if I ≤ v.asIdeal then sift f s I else 0)
      ?_).congr_fun ?_
    · apply (hinj.hasSum_iff ?_).mp
      · exact (ih.mul_left (f v.asIdeal)).congr_fun fun I => by
          have hle : v.asIdeal * I ≤ v.asIdeal := dvd_iff_le.mp ⟨I,rfl⟩
          simp [hle, sift_mul hmul hv]
      · intro I hI
        refine _root_.ite_eq_right fun h => hI ?_
        obtain ⟨J,rfl⟩ := dvd_iff_le.mpr h
        exact ⟨J,rfl⟩
    · intro I
      by_cases h : I ≤ v.asIdeal <;> simp [sift, h]

private lemma sift_limit (h0 : f 0 = 0) (hf : Summable f) :
    Tendsto (fun s : Finset (FPlace K) => ∑' I, sift f s I) atTop (𝓝 (f 1)) := by
  classical
  have he : f 1 = ∑' I : Ideal (𝓞 K), if I = 1 then f 1 else 0 := by simp
  rw [he]
  refine tendsto_tsum_of_dominated_convergence hf.norm ?_ ?_
  · intro I
    by_cases h1 : I = 1
    · subst I
      have h (v : FPlace K) : v.asIdeal ≠ ⊤ := v.toPrime.isPrime.ne_top
      simp [sift,h]
    rw [_root_.ite_eq_right h1]
    by_cases h : I = 0
    · subst I
      simp [sift, show f ⊥ = 0 by simpa using h0]
    obtain ⟨M,hM,hle⟩ := exists_le_maximal I (by simpa using h1)
    have hm : M ≠ ⊥ := by rintro rfl; exact h (by simpa using bot_unique hle)
    obtain ⟨v,hv⟩ := (FPlace.equivPrime (K := K)).surjective ⟨M,hM.isPrime,hm⟩
    have hv' : v.asIdeal = M := congrArg _ hv
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({v} : Finset (FPlace K))] with s hs
    exact Eq.symm (_root_.ite_eq_right fun hw => hw v (hs (by simp)) (hv'.symm ▸ hle))
  · exact Eventually.of_forall fun s I => by unfold sift; split <;> simp

/-- Sieve argument for the Euler product. -/
theorem hasProd_ideal (hmul : ∀ I J, f (I * J) = f I * f J)
    (h0 : f 0 = 0) (h1 : f 1 = 1) {c} (hf : HasSum f c) :
    HasProd (fun v : FPlace K => (1 - f v.asIdeal)⁻¹) c := by
  have hlim := sift_limit (K := K) h0 hf.summable
  simp_rw [fun s => (sift_sum hmul hf s).tsum_eq, h1] at hlim
  have hc : c ≠ 0 := by
    rintro rfl
    have hl := tendsto_nhds_unique hlim (show Tendsto _ _ (𝓝 0) by simp)
    exact one_ne_zero hl
  have he := (hlim.inv₀ one_ne_zero).mul_const c
  simp_rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one, inv_one, one_mul,
    ← Finset.prod_inv_distrib] at he
  exact he

open Common ArtinRep

/-- Dedekind zeta as an Artin Euler product. -/
theorem triv_L (K : Type) [Field K] [NumberField K] [Places K] {s : ℂ} (hs : 1 < s.re) :
    (triv K).euler.L s = dedekindZeta K s := by
  unfold Euler.L
  simp_rw [triv_D, FPlace.q_eq]
  apply (hasProd_ideal _ _ _ (dedekind_hasSum K hs)).tprod_eq
  · intro I J
    rw [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  · have : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [this]
  · simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
