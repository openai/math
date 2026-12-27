module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Integral.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.DetPoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
# H¹ and Euler factors for abelian varieties
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

namespace AVImpl

open Polynomial Integral

variable {K : Type} [Field K] [NumberField K] [Places K] {A : Points K}

theorem rightPoly_exists (ha : A.IsAV) {g} (hd : A.dim = g) (v : FPlace K) :
    ∃ P, Box (2*g) v.q P ∧ P.coeff 0 ≠ 0 ∧ RightPoly (standard K) A v P := by
  subst g
  have s := ha.counted.shape
  have c : (A.euler v.toPrime).coeff 0 ≠ 0 := by rw [s.coeff]; exact one_ne_zero
  have t := natTrailingDegree_eq_zero.mpr (.inr c)
  have hm : (A.euler v.toPrime).reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff, t, s.coeff]
  refine Exists.elim (exists_box (q := v.q) hm
    (reverse_natDegree_le _ |>.trans (s.degree _)) ?_ (fun z h ↦ (s.root _ z h).1) ?_) ?_
  · obtain ⟨Q, h⟩ := s.rational v.toPrime
    refine ⟨Q.reverse, ?_⟩
    ext i
    rw [h, coeff_reverse, natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      coeff_map, coeff_map, coeff_reverse]
  · intro z hz
    have h : 1 ≤ (v.q : ℝ) := by exact_mod_cast v.one_lt_q.le
    rcases (s.root _ z hz).2 with h'|h'
    · rw [h', Prolong.q_eq]
      exact (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ h (by decide))
    · rwa [h']
  · rintro P ⟨box,e⟩
    refine ⟨P, box, fun h ↦ c ?_, e⟩
    have hz : A.euler v.toPrime = 0 := by
      rw [← leadingCoeff_eq_zero, ← coeff_zero_reverse, ← e, toC, coeff_map, h, map_zero]
    rw [hz, coeff_zero]

theorem unram (ha : A.IsAV) (v : FPlace K) (hv : A.Good v.toPrime)
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] (hne : ℓ ≠ v.p) (H : H1 A ℓ) :
    (∀ σ ∈ v.inertia, H.ρ σ = 1) ∧
    (H.ρ ((v.arithFrob)⁻¹)).charpoly = (A.euler v.toPrime).reverse := by
  obtain ⟨r, hr⟩ := exists_matrix ha rfl ℓ
  have h σ (hσ : σ ∈ v.inertia) := (hr.h1 H σ).2 (hr.unram v hv hne hσ)
  refine ⟨h, ?_⟩
  have he : IsEuler A A.euler := Classical.epsilon_spec ha.eulerOk.euler.exists
  have f := (isFactor_iff v H.ρ _).mp (he _ ℓ (mt (dvd_q_iff v ℓ).mp hne) H)
  have t := natTrailingDegree_eq_zero.mpr (.inr (frobPoly_constant_ne true H.ρ v))
  have e := frobPoly_unramified true H.ρ v (fun _ ↦ h _)
  rw [v.frob_true] at e
  rw [← e, f]
  ext i
  rw [coeff_reverse, coeff_reverse, reverse_natDegree, t, Nat.sub_zero, revAt_invol]

variable {g : ℕ} {ℓ : Nat.Primes} {S : Finset (FPlace K)}

theorem not_above (hℓ : Above (standard K) S ℓ) {v : FPlace K} (hv : v ∉ S) : ℓ ≠ v.p :=
  fun e ↦ hv (hℓ v (congrArg Subtype.val e.symm))

variable {r : Galois K →* Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[ℓ]}

theorem descend (hr : MatrixOK A r) (hs : Safe (standard K) S A)
    (hℓ : Above (standard K) S ℓ) {b : ℕ} (h : ℕ) (hb : b = ℓ.val ^ h)
    (ψ : ℤ_[ℓ] →+* ZMod b) {L} (hc : Cover (standard K) S (matrixBound g b) L) :
    ∃ ρ : Gal(L/K) →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod b),
      ∀ σ, ρ (restr L σ) = ψ.mapMatrix (r σ) := by
  refine factor_cover (ψ.mapMatrix.toMonoidHom.comp r) (hr.lc b h hb ψ) ?_ ?_ hc
  · intro v hv σ hσ
    change ψ.mapMatrix (r σ) = 1
    have hx : r σ = 1 := hr.unram v (hs v hv) (not_above hℓ hv) hσ
    rw [hx, map_one]
  · have : NeZero b := ⟨hb.symm ▸ pow_ne_zero _ ℓ.prop.ne_zero⟩
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq ?_
    change Nat.card (Fin (2*g) → Fin (2*g) → ZMod b) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      matrixBound, sq, ← pow_mul]

public theorem fixes3 (ha : A.IsAV) (hs : Safe (standard K) S A)
    (h3 : Above (standard K) S 3) {L} (hc : Cover (standard K) S (matrixBound A.dim 3) L)
    (σ) (hσ : restr L σ = 1) (x : A.geom) (hx : (3 : ℕ) • x = 0) : A.act σ x = x := by
  let p : Nat.Primes := ⟨3, Nat.prime_three⟩
  obtain ⟨r, hr⟩ := exists_matrix ha rfl p
  obtain ⟨ρ, e⟩ := descend hr hs h3 1 (pow_one _).symm PadicInt.toZMod hc
  exact hr.fix _ (by rw [← e, hσ, map_one]) x hx

theorem inj [Algebra ℚ_[ℓ] ℂ] :
    Function.Injective ((algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])) :=
  (algebraMap ℚ_[ℓ] ℂ).injective.comp (FaithfulSMul.algebraMap_injective _ _)

theorem det (ha : A.IsAV) (hr : MatrixOK A r)
    (v : FPlace K) (hv : A.Good v.toPrime) (hne : ℓ ≠ v.p) (j : ℕ) (hj : 0 < j) :
    Matrix.det (1 - r ((v.arithFrob)⁻¹)^j) = (A.count v.toPrime j : ℤ_[ℓ]) := by
  obtain ⟨_⟩ := ha.eulerOk.algebra ℓ
  obtain ⟨H⟩ := ha.eulerOk.h1 ℓ
  have cp := (unram ha v hv hne H).2
  rw [← map_pow]
  have ev (M : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[ℓ]) :
      Matrix.det (1-M) = M.charpoly.eval 1 := by rw [Matrix.eval_charpoly, map_one]
  apply inj
  rw [ev, ← eval_map_apply, map_natCast, map_one, (hr.h1 H _).1, map_pow,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
    roots_charpoly_pow, Multiset.map_map, cp]
  exact det_point ha v hv j hj

public theorem tools (K : Type) [Field K] [NumberField K] [Places K] : AVTools K where
  counted h := h.counted
  eulerOk h := h.eulerOk
  rightPoly_exists := rightPoly_exists
  det_point := det_point
  unram := unram
  exists_good_mod ha _ hd _ hs ℓ hℓ h _ _ hc := by
    obtain ⟨r, hr⟩ := exists_matrix ha hd ℓ
    let ψ := PadicInt.toZModPow (p := ℓ.val) h
    obtain ⟨ρ, e⟩ := descend hr hs hℓ h rfl ψ hc
    refine ⟨ρ, fun v hv j hj ↦ ?_⟩
    change Matrix.det (1 - ρ (restr _ v.arithFrob⁻¹)^j) = _
    rw [e, ← map_pow, ← map_one ψ.mapMatrix, ← map_sub, ← RingHom.map_det,
      det ha hr v (hs v hv) (not_above hℓ hv) j hj, map_natCast]
  exists_mod ha _ hd _ hs ℓ hℓ L hc _ H := by
    obtain ⟨r, hr⟩ := exists_matrix ha hd ℓ
    obtain ⟨ρ, e⟩ := descend hr hs hℓ 1 (pow_one _).symm PadicInt.toZMod hc
    refine ⟨ρ, fun σ ↦ ?_⟩
    have eq : (r σ).charpoly.map PadicInt.toZMod = (ρ (restr L σ)).charpoly := by
      rw [e]
      exact (Matrix.charpoly_map _ _).symm
    refine ⟨⟨_, (hr.h1 H σ).1, eq⟩, fun Q h ↦ ?_⟩
    have cp : (r σ).charpoly = Q.map (Int.castRingHom _) := by
      apply map_injective _ inj
      rw [(hr.h1 H σ).1, ← h, toC, map_map]
      congr 1
      exact Subsingleton.elim ..
    rw [← eq, cp, map_map]
    congr 1
    exact Subsingleton.elim ..

end AVImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
