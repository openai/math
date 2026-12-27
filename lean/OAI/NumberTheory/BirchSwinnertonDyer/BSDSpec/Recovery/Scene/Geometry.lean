module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Newton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.L
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Arithmetic foundations and comparisons

For rational abelian varieties. Euler polynomials, local counts,
and the criterion for isogeny by eventual traces.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Scene

open Abelian Filter BSD BSD.Common Polynomial

/-! ## Rational places -/

private abbrev vmap (p : Nat.Primes) : FinitePrime ℚ :=
  (ratPlace p).toPrime

private theorem onto : Function.Surjective vmap := by
  intro v
  obtain ⟨p,rfl⟩ := FPlace.equivPrime.surjective v
  exact ⟨p,rfl⟩

private theorem oneToOne : Function.Injective vmap :=
  fun _ _ e => FPlace.equivPrime.injective e

private theorem size (p : Nat.Primes) : q (vmap p) = p.val :=
  (ratPlace p).q_eq.symm

/-! ## Rings of coefficients -/

private theorem reverse_integral (P : ℂ[X]) (h : P.coeff 0 = 1)
    (hi : ∀ z ∈ P.reverse.roots, IsIntegral ℤ z) (j : ℕ) :
    IsIntegral ℤ (P.coeff j) := by
  have hz : P.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr (by simp [h]))
  have hl : P.reverse.leadingCoeff = 1 := by
    rw [reverse_leadingCoeff, trailingCoeff, hz, h]
  have hn : P.reverse ≠ 0 := leadingCoeff_ne_zero.mp (by simp [hl])
  have hj := isIntegral_coeff_of_factors _ (hl.symm ▸ isIntegral_one)
    (IsAlgClosed.splits _) (fun z hz => hi z ((mem_roots hn).mpr hz)) (revAt P.natDegree j)
  simpa only [coeff_reverse, revAt_invol] using hj

private theorem lift {A : Points ℚ} (h : A.IsAV) (v : FinitePrime ℚ) :
    ∃ P : ℤ[X], toC P = A.euler v := by
  change A.euler v ∈ Set.range (Polynomial.map (Int.castRingHom ℂ))
  rw [← lifts_iff_set_range, lifts_iff_coeff_lifts]
  intro j
  have hi := reverse_integral _ (h.shape.coeff v)
    (fun z hz => (h.shape.root v z hz).1) j
  obtain ⟨Q,hQ⟩ := h.shape.rational v
  rw [hQ, coeff_map] at hi ⊢
  have hq : IsIntegral ℤ (Q.coeff j) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hi
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨m, by rw [← hm]; simp⟩

private theorem lift_system {A : Points ℚ} (h : A.IsAV) :
    ∃ P : ℕ → ℤ[X], (∀ p : ℕ, ¬p.Prime → P p = 1) ∧ IsEuler A (eulerProduct P) := by
  choose Q hQ using lift h
  let P (p : ℕ) := if hp : p.Prime then Q (vmap ⟨p,hp⟩) else 1
  refine ⟨P, fun p hp => dite_eq_right hp, (h.euler_iff _).mpr ?_⟩
  funext v
  obtain ⟨p,rfl⟩ := onto v
  rw [eulerProduct, size]
  unfold P
  rw [dite_eq_left p.property]
  exact hQ _

/-! ## Spectrum -/

theorem exists_target (A : Points ℚ) (h : A.IsAV) : ∃ T : Target, T.A = A := by
  obtain ⟨P,hP,he⟩ := lift_system h
  obtain ⟨foot,H⟩ := BSDSpec.P5.absolute_thm.1 ℚ A h
  obtain ⟨X⟩ := foot.data
  obtain ⟨v,m,Q,s⟩ := (H X _ he).spectrum
  exact ⟨⟨A,h,X,P,hP,he,v,m,Q,s⟩,rfl⟩

variable (T U : Target)

theorem outcome : BSDSpec.P5.Outcome (BSDSpec.P5.centered T.D) T.A.rank T.X.B :=
  (BSDSpec.P5.absolute_thm.1 ℚ _ T.av).2 _ _ T.euler

theorem B_pos : 0 < T.X.B :=
  (BSDSpec.P5.absolute_thm.1 ℚ _ T.av).1.positive _

/-! ## Intrinsic dimension and Euler system -/

theorem g_eq : T.g = T.A.dim :=
  (T.av.lieBasis_iff _).mp ⟨T.X.b⟩

theorem g_av : T.g = T.av.av.dim :=
  (g_eq T).trans T.av.av.spec_dim

theorem D_eq : T.D = T.A.euler :=
  (T.av.euler_iff _).mp T.euler

private theorem poly (p : Nat.Primes) :
    toC (T.P p) = T.A.euler (vmap p) := by
  rw [← D_eq T, Target.D, eulerProduct, size]

theorem tuned (p : ℕ) : BSD.Sonar.WellTuned (toC (T.P p)) p (2*T.g) := by
  by_cases hp : p.Prime
  · let y : Nat.Primes := ⟨p,hp⟩
    change BSD.Sonar.WellTuned (toC (T.P y)) y _
    rw [poly T y, ← size y, g_eq T]
    exact T.av.wellTuned _
  rw [T.outside p hp, toC, Polynomial.map_one]
  have : BSDSpec.Sonar.reciprocalRoots 1 = 0 := by
    have : (1 : ℂ[X]).reverse = 1 := by simpa using (reverse_C (1:ℂ))
    simp [BSDSpec.Sonar.reciprocalRoots, this]
  constructor <;> simp [this]

private theorem full_degree :
    ∀ᶠ p : Nat.Primes in cofinite, (T.P p).natDegree = 2*T.g := by
  filter_upwards [oneToOne.tendsto_cofinite.eventually T.av.counted.good]
    with p hp
  rw [← natDegree_toC, poly T p, g_eq T]
  exact (T.av.shape.good_iff _).mp hp

theorem bound : ∃ N, T.Bound N := by
  let s := {p : Nat.Primes | ¬ (T.P p).natDegree = 2*T.g}
  have hs : s.Finite := full_degree T
  refine ⟨∏ p ∈ hs.toFinset, p.val, Finset.prod_pos (fun i _ => i.property.pos), ?_⟩
  intro p hp hn
  by_contra h
  let y : Nat.Primes := ⟨p,hp⟩
  have hy : y ∈ hs.toFinset := hs.mem_toFinset.mpr h
  exact hn (Finset.dvd_prod_of_mem _ hy)

/-! ## Count coordinates -/

/-- The normalized point count for the special fibre. All primes,
using the neutral component (ordinary count in good reduction). -/
theorem scale_eq_normalized (v : FinitePrime ℚ) :
    (T.scale (q v) : ℝ) = T.A.normalized v 1 := by
  apply Complex.ofReal_injective
  rw [T.av.normalized_one, ← D_eq T, Target.D, eulerProduct, one_div, Complex.ofReal_ratCast]
  change Rat.castHom ℂ (T.scale _) = _
  rw [Target.scale, hom_eval₂, toC, eval_map]
  simp
  rw [Subsingleton.elim ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]

theorem raw_eq_count (v : FinitePrime ℚ) :
    T.raw (q v) = T.A.count v 1 := by
  have : q v ≠ 0 := by
    obtain ⟨p,rfl⟩ := onto v
    rw [size]
    exact p.property.ne_zero
  apply Rat.cast_injective (α:=ℝ)
  rw [Target.raw, g_eq]
  push_cast
  rw [scale_eq_normalized, Points.normalized, one_mul,
    mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast this))]

/-! ## Covariant Tate convention -/

private theorem covar : T.A.euler = ofCovariant T.av.av.euler :=
  T.av.av.spec_euler

theorem toC_eq (p : Nat.Primes) :
    toC (T.P p) =
      (T.av.av.euler (ratPlace p)).reverse.comp (C (p:ℂ) * Polynomial.X) := by
  rw [poly T p, covar T]
  exact ofCovariant_apply _ (ratPlace p)

theorem degree_av (p : Nat.Primes) :
    (T.P p).natDegree = (T.av.av.euler (ratPlace p)).natDegree := by
  rw [← natDegree_toC, poly T p, covar T]
  exact ofCovariant_degree _ _ (T.av.av.euler_constant_ne _)

theorem powers_eq (p : Nat.Primes) (j : ℕ) :
    powers (T.P p) j = (p:ℂ)^j * T.av.av.euler.tr (ratPlace p) j := by
  rw [powers, eigen, poly T p]
  exact T.av.av.spec_tones (ratPlace p) j

/-! ## Isogeny -/

private theorem isogenous_iff :
    T.A.Isogenous U.A ↔ T.av.av.Isogenous U.av.av :=
  Points.spec_isogenous_iff T.av.av.toGS U.av.av.toGS

theorem P_congr (h : T.A.Isogenous U.A) : T.P = U.P := by
  funext p
  by_cases hp : p.Prime
  · let y : Nat.Primes := ⟨p,hp⟩
    have he : toC (T.P y) = toC (U.P y) := by
      rw [toC_eq T y, toC_eq U y, ((isogenous_iff T U).mp h).euler_eq]
    exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective he
  rw [T.outside p hp, U.outside p hp]

theorem g_congr (h : T.A.Isogenous U.A) : T.g = U.g := by
  obtain ⟨p,hp,hu⟩ := ((full_degree T).and (full_degree U)).exists
  rw [P_congr T U h, hu] at hp
  omega

theorem isogenous_of_powers
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → powers (T.P p) 1 = powers (U.P p) 1) :
    T.A.Isogenous U.A := by
  apply (isogenous_iff T U).mpr
  apply AV.isogenous_of_eventually_tr_eq
  change ∀ᶠ p : Nat.Primes in cofinite,
    T.av.av.euler.tr (ratPlace p) 1 = U.av.av.euler.tr (ratPlace p) 1
  have hn : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [hn.eventually h] with p hp
  specialize hp p.property
  rw [powers_eq T p, powers_eq U p] at hp
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Scene
