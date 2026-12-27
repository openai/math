module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.GramIndex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Non-principal period example: number fields
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing

open Module NumberField Polynomial

structure Quad (F : Type) [Field F] (d : F) where
  T : Type
  [field : Field T]
  [nf : NumberField T]
  [alg : Algebra F T]
  deg : finrank F T = 2
  root : T
  sq : root ^ 2 = algebraMap F T d

private def quad {F : Type} [Field F] [NumberField F] (d : F)
    (h : ∀ x : F, x ^ 2 ≠ d) : Quad F d := by
  let P := X ^ 2 - C d
  have dP : P.natDegree = 2 := by unfold P; compute_degree!
  have iP : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [dP]; decide)
    simp [P, IsRoot, sub_eq_zero, h]
  letI : Fact (Irreducible P) := ⟨iP⟩
  haveI := (AdjoinRoot.powerBasis iP.ne_zero).finite
  haveI := NumberField.of_module_finite F (AdjoinRoot P)
  refine ⟨AdjoinRoot P, ?_, AdjoinRoot.root P, ?_⟩
  · rw [(AdjoinRoot.powerBasis iP.ne_zero).finrank, AdjoinRoot.powerBasis_dim, dP]
  · have h := AdjoinRoot.eval₂_root P
    rw [show P = X ^ 2 - C d from rfl, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    exact sub_eq_zero.mp h

def k0 := quad (-35 : ℚ) (fun x => by nlinarith)
@[expose] def K := k0.T
instance : Field K := k0.field
instance : NumberField K := k0.nf
instance : Places K := Places.canonical K

theorem k_deg : finrank ℚ K = 2 := by
  let : Algebra ℚ K := k0.alg
  have h : finrank ℚ K = 2 := k0.deg
  convert h using 2

instance : Algebra.IsQuadraticExtension ℚ K := ⟨k_deg⟩

def D : K := k0.root

lemma D_sq : D ^ 2 = -35 := by
  let : Algebra ℚ K := k0.alg
  exact Eq.trans (show D ^ 2 = algebraMap ℚ K (-35) from k0.sq) (by simp)

private lemma odd_root {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] {d : F} {x : E} (eq : x ^ 2 = algebraMap F E d)
    (h : ∀ r : F, r ^ 2 ≠ d) : ∃ σ : Gal(E/F), σ ≠ 1 ∧ σ x = -x := by
  have n : x ∉ Set.range (algebraMap F E) := by
    rintro ⟨r, rfl⟩
    rw [← map_pow] at eq
    exact h r ((algebraMap F E).injective eq)
  rw [IsGalois.mem_range_algebraMap_iff_fixed] at n
  obtain ⟨σ, ne⟩ := not_forall.mp n
  refine ⟨σ, ?_, (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left ne⟩
  · rintro rfl
    exact ne rfl
  · rw [← map_pow, eq, AlgEquiv.commutes]

private lemma pair {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (deg : finrank F E = 2) [DecidableEq Gal(E/F)]
    {σ : Gal(E/F)} (ne : σ ≠ 1) :
    Finset.univ = ({1, σ} : Finset _) := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [ne.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, deg]

private def θ := (1 + D) / 2
private def v₀ : Fin 2 → K := ![1, θ]

-- Compare discr41 in [Digits](../VII/Twice/Digits.lean)
private lemma discr_v₀ : Algebra.discr ℚ v₀ = -35 := by
  classical
  obtain ⟨σ, ne, e⟩ := odd_root (show D ^ 2 = algebraMap ℚ K (-35) by simp [D_sq])
    (fun x => by nlinarith)
  have tr (x : K) : algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x := by
    rw [trace_eq_sum_automorphisms, pair k_deg ne]; simp [ne.symm]
  apply (algebraMap ℚ K).injective
  simp only [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    map_sub, map_mul, tr]
  simp [v₀, θ, e, map_ofNat]
  linear_combination D_sq

private lemma basis_v₀ : ∃ b : Basis (Fin 2) ℤ (𝓞 K), ∀ i, (b i : K) = v₀ i := by
  apply integral_test (by simp [k_deg])
  · intro i
    fin_cases i
    · exact isIntegral_one
    · change IsIntegral ℤ θ
      refine ⟨X^2-X+9, ?_, ?_⟩
      · rw [Monic, leadingCoeff, show (X^2-X+9 : ℤ[X]).natDegree = 2 by compute_degree!]
        compute_degree!
      · simp [θ]
        linear_combination D_sq / 4
  · intro m hm
    rw [discr_v₀] at hm
    have sf : Squarefree (-35 : ℤ) := Int.squarefree_natAbs.mp <|
      show Squarefree (5 * 7 : ℕ) from squarefree_mul_iff.mpr
        ⟨Nat.coprime_iff_isRelPrime.mp (by decide), (by decide : Nat.Prime 5).squarefree,
          (by decide : Nat.Prime 7).squarefree⟩
    exact sf m (by rw [← sq]; exact ⟨_, by exact_mod_cast hm⟩)

lemma discr_K : discr K = -35 := by
  obtain ⟨b, hb⟩ := basis_v₀
  apply (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
  rw [← discr_eq_discr K b,
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  rw [show ⇑(b.localizationLocalization ℚ (nonZeroDivisors ℤ) K) = v₀ by
      ext i; rw [Basis.localizationLocalization_apply]; exact hb i, discr_v₀]
  norm_num

lemma complex (v : IPlace K) : ¬ v.IsReal := by
  intro h
  let f := (v.equivReal h).toRingEquiv.toRingHom.comp (algebraMap K v.Completion)
  have : f D ^ 2 = -35 := by rw [← map_pow, D_sq, map_neg, map_ofNat]
  nlinarith

lemma complex_deg (v : IPlace K) : v.localDegree = 2 :=
  v.localDegree_eq_two_iff.mpr (complex v)

lemma unique_complex : Nat.card (IPlace K) = 1 := by
  let := Fintype.ofFinite (IPlace K)
  have h := (IPlace.equivInfinite.sum_comp InfinitePlace.mult).trans
    (InfinitePlace.sum_mult_eq (K := K))
  change ∑ v : IPlace K, v.toInfinite.mult = _ at h
  simp [← IPlace.localDegree_eq_mult, complex_deg, k_deg] at h
  rw [Nat.card_eq_fintype_card]
  omega

instance : Subsingleton (IPlace K) := (Nat.card_eq_one_iff_unique.mp unique_complex).1

def arch : IPlace K := Classical.choice (Nat.card_eq_one_iff_unique.mp unique_complex).2

lemma integral_iff {F : Type} [Field F] [NumberField F] [Places F] (x : F) :
    IsIntegral ℤ x ↔ ∀ v : FPlace F, ‖algebraMap F v.Completion x‖ ≤ 1 := by
  constructor
  · intro h v; exact norm_le_one_of_integral_int (h.map (algebraMap F v.Completion).toIntAlgHom)
  · intro h
    obtain ⟨z, rfl⟩ : ∃ z : 𝓞 F, (z : F) = x :=
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x (by
        intro p
        obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective p
        exact (v.norm_le_one_iff x).mp (h v))
    exact z.2

private lemma impossible (a b : ℤ) (h : a ^ 2 + 35 * b ^ 2 = 20) : False := by
  have : b = 0 := by
    by_contra n
    rcases lt_or_gt_of_ne n with l|l <;> nlinarith
  subst b
  have lo : -5 ≤ a := by nlinarith
  have hi : a ≤ 5 := by nlinarith
  interval_cases a <;> norm_num at h

lemma no_five (x : K) (hx : IsIntegral ℤ x) (f : K →+* ℂ) :
    ‖f x‖ ^ 2 ≠ 5 := by
  intro e
  obtain ⟨u, hu⟩ := basis_v₀
  let y : 𝓞 K := ⟨x, hx⟩
  let b := u.repr y 1
  let a := 2 * u.repr y 0 + b
  have g : (a : K) + b * D = 2 * x := by
    have h := u.sum_repr y
    rw [Fin.sum_univ_two] at h
    have h' := congrArg (fun z : 𝓞 K => (z : K)) h
    simp [hu, v₀, θ] at h'
    rw [show (y : K) = x from rfl] at h'
    unfold a b
    push_cast
    linear_combination 2*h'
  have d : f D ^ 2 = -35 := by rw [← map_pow, D_sq, map_neg, map_ofNat]
  have h := congrArg Complex.re d
  have h' := congrArg Complex.im d
  simp [sq] at h h'
  have hd : (f D).re = 0 := by
    have hi : (f D).im ≠ 0 := by intro n; rw [n] at h; nlinarith
    apply (mul_eq_zero.mp (_ : (f D).re * (f D).im = 0)).resolve_right hi
    linarith
  rw [hd] at h
  have s : ‖f (a + b * D)‖ ^ 2 = 20 := by
    rw [g, map_mul, map_ofNat, norm_mul, mul_pow, e]
    norm_num
  simp [Complex.sq_norm, Complex.normSq_apply, hd] at s
  apply impossible a b
  apply (Int.cast_injective (α := ℝ))
  push_cast
  linear_combination s + (b : ℝ)^2 * h

lemma no_uniformizer (x : K) (nx : x ≠ 0)
    (h : ∀ v : FPlace K, ‖algebraMap K v.Completion x‖ ^ 2 = ‖(5 : v.Completion)‖) :
    False := by
  have int : IsIntegral ℤ x := by
    refine (integral_iff _).mpr (fun v => ?_)
    have hle : ‖(5 : v.Completion)‖ ≤ 1 :=
      norm_le_one_of_integral_int (by simpa using isIntegral_algebraMap (A := v.Completion) (x := (5 : ℤ)))
    nlinarith [h v]
  let z := x ^ 2 / 5
  have p := Place.product_formula (show z ≠ 0 by unfold z; exact div_ne_zero (pow_ne_zero _ nx) (by norm_num))
  rw [finprod_eq_single _ (Place.infinite arch)] at p
  · change ‖algebraMap K arch.Completion z‖ ^ arch.localDegree = 1 at p
    rw [← arch.isometry_complexCompletion.norm_map_of_map_zero (map_zero _),
      pow_eq_one_iff_of_nonneg (norm_nonneg _) arch.localDegree_pos.ne'] at p
    let f := arch.complexCompletion.toRingHom.comp (algebraMap K arch.Completion)
    change ‖f (x ^ 2 / 5)‖ = 1 at p
    rw [map_div₀, map_pow, map_ofNat, norm_div, norm_pow] at p
    norm_num at p
    exact no_five x int f (by linarith)
  · rintro (v|v) n
    · change ‖algebraMap K v.Completion (x ^ 2 / 5)‖ ^ v.localDegree = 1
      rw [map_div₀, map_pow, map_ofNat, norm_div, norm_pow, h,
        div_self (norm_ne_zero_iff.mpr (by norm_num)), one_pow]
    · rw [Subsingleton.elim v arch] at n
      exact (n rfl).elim

private abbrev five : Nat.Primes := ⟨5, by decide⟩

private lemma ram5 : ∃ v : FPlace K, v.p = five ∧ v.ramificationIdx ℚ ≠ 1 := by
  by_contra! h
  apply (not_dvd_discr_iff_ramificationIdx K five).mpr h
  rw [discr_K]; decide

def v5 := ram5.choose

lemma v5_p : (v5.p : ℕ) = 5 := congrArg Subtype.val ram5.choose_spec.1

private lemma v5_all :
    v5.localDegree = 2 ∧ ∀ v : FPlace K, v.p = five → v = v5 := by
  classical
  let S := {v : FPlace K // v.below ℚ = ratPlace five}
  let : Fintype S := Fintype.ofFinite _
  let i : S := ⟨v5, by rw [FPlace.below_rat, show v5.p = five from ram5.choose_spec.1]⟩
  have h : ∑ v : S, v.val.localDegree = 2 :=
    (FPlace.sum_localDegree K _).trans (by rw [FPlace.localDegree_rat, k_deg, one_mul])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have le : 2 ≤ i.val.localDegree := by
    change 2 ≤ v5.localDegree
    have ne : v5.ramificationIdx ℚ ≠ 1 := ram5.choose_spec.2
    rw [FPlace.localDegree_eq]
    have h := v5.ramificationIdx_pos ℚ
    nlinarith [show 2 ≤ v5.ramificationIdx ℚ from by omega, v5.inertiaDeg_pos ℚ]
  refine ⟨show i.val.localDegree = 2 from by omega, ?_⟩
  intro v e
  let j : S := ⟨v, by rw [FPlace.below_rat, e]⟩
  suffices j = i from congrArg Subtype.val this
  by_contra n
  have : 0 < ∑ x ∈ Finset.univ.erase i, x.val.localDegree :=
    Finset.sum_pos (fun x _ => x.val.localDegree_pos)
      ⟨j, Finset.mem_erase.mpr ⟨n, Finset.mem_univ _⟩⟩
  omega

lemma v5_deg : v5.localDegree = 2 := v5_all.1

lemma v5_unique (v : FPlace K) (e : (v.p : ℕ) = 5) : v = v5 :=
  v5_all.2 v (Subtype.ext e)

private lemma norm_one {F : Type} [Field F] [NumberField F] [Places F]
    (v : FPlace F) {n : ℕ} (p : n.Prime) (h : (v.p : ℕ) ≠ n) : ‖(n : v.Completion)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes v.p.2 p).mpr h

lemma v5_norm : ‖(5 : v5.Completion)‖ = (5 : ℝ)⁻¹ := by
  have : ‖((v5.p : ℕ) : v5.Completion)‖ = ((v5.p : ℕ) : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[v5.p] v5.Completion), norm_algebraMap', Padic.norm_p]
  simpa only [v5_p, Nat.cast_ofNat] using this

lemma norm_away (v : FPlace K) (h : v ≠ v5) : ‖(5 : v.Completion)‖ = 1 := by
  simpa using norm_one v (n := 5) (by decide) (fun e => h (v5_unique v e))

private lemma not_sq5 (x : K) : x ^ 2 ≠ 5 := by
  intro e
  have nx : x ≠ 0 := by rintro rfl; norm_num at e
  exact no_uniformizer x nx (fun v => by rw [← norm_pow, ← map_pow, e, map_ofNat])

def h0 := quad (5 : K) not_sq5
@[expose] def H := h0.T
instance : Field H := h0.field
instance : NumberField H := h0.nf
instance : Algebra K H := h0.alg
instance : Places H := Places.canonical H

theorem h_deg : finrank K H = 2 := h0.deg

instance : Algebra.IsQuadraticExtension K H := ⟨h_deg⟩

def t : H := h0.root

private lemma t_sq' : t ^ 2 = algebraMap K H 5 := h0.sq
lemma t_sq : t ^ 2 = 5 := by rw [t_sq', map_ofNat]
lemma t_ne : t ≠ 0 := by intro h; have := t_sq; rw [h] at this; norm_num at this

def τ : Gal(H/K) := (odd_root t_sq' not_sq5).choose
lemma τ_ne : τ ≠ 1 := (odd_root t_sq' not_sq5).choose_spec.1
lemma τ_t : τ t = -t := (odd_root t_sq' not_sq5).choose_spec.2

lemma either (σ : Gal(H/K)) : σ = 1 ∨ σ = τ := by
  classical
  have h := Finset.mem_univ σ
  simpa [pair h_deg τ_ne] using h

private lemma no_inertia (w : FPlace H) : τ ∉ w.inertiaOver K := by
  intro h
  have aux (s : H) (d : ℤ) (hs : s ^ 2 = d) (g : τ s = -s)
      (hi : IsIntegral ℤ ((1+s)/2)) : (d : 𝓞 H) ∈ w.asIdeal := by
    let x : 𝓞 H := ⟨_, hi⟩
    have e : (τ • x - x) ^ 2 = d := by
      apply Subtype.ext
      change (τ ((1+s)/2) - (1+s)/2)^2 = d
      rw [map_div₀, map_add, map_one, map_ofNat, g]
      linear_combination hs
    rw [← e, sq]
    exact w.asIdeal.mul_mem_left _ (h x)
  have a := aux t 5 (by simpa using t_sq) τ_t (by
    refine ⟨X^2-X-1, ?_, ?_⟩
    · rw [Monic, leadingCoeff, show (X^2-X-1 : ℤ[X]).natDegree = 2 by compute_degree!]
      compute_degree!
    · simp
      linear_combination t_sq / 4)
  let s := algebraMap K H D / t
  have sq : s ^ 2 = -7 := by
    unfold s
    rw [div_pow, ← map_pow, D_sq, t_sq, map_neg, map_ofNat]
    norm_num
  have b := aux s (-7) (by simpa using sq) (by simp [s, τ_t, div_neg]) (by
    refine ⟨X^2-X+2, ?_, ?_⟩
    · rw [Monic, leadingCoeff, show (X^2-X+2 : ℤ[X]).natDegree = 2 by compute_degree!]
      compute_degree!
    · simp
      linear_combination sq / 4)
  have o : (1 : 𝓞 H) ∈ w.asIdeal := by
    convert w.asIdeal.add_mem (w.asIdeal.mul_mem_left 3 a) (w.asIdeal.mul_mem_left 2 b)
    norm_num
  exact ((inferInstance : w.asIdeal.IsPrime).ne_top (w.asIdeal.eq_top_iff_one.mpr o))

lemma unram (w : FPlace H) : w.ramificationIdx K = 1 := by
  have e : w.inertiaOver K = ⊥ := by
    rw [eq_bot_iff]
    intro σ h
    exact (either σ).resolve_right (fun e => no_inertia w (e ▸ h))
  rw [← FPlace.card_inertiaOver, e]
  simp

lemma unram389 (v : FPlace K) (h : (v.p : ℕ) = 389) :
    v.ramificationIdx ℚ = 1 :=
  v.ramificationIdx_eq_one_of_not_dvd_discr (by rw [discr_K, h]; decide)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing
