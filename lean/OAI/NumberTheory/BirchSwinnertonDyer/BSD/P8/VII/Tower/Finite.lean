module

public import OAI.NumberTheory.BirchSwinnertonDyer.SurfaceCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Tower
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Norm.Basic

/-!
# Finite field tests

The quintic is irreducible iff X^(p²)−X maps to a unit in its coordinate ring;
we evaluate a 5 × 5 determinant for the gcd test at small primes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

namespace Tower

open BSDSpec.P8.VII Polynomial Matrix

def companion (R : Type) [Ring R] : Matrix (Fin 5) (Fin 5) R :=
  of fun i j => if j.val + 1 = 5 then (if i.val = 4 then 0 else -1)
    else if i.val = j.val + 1 then 1 else 0

section
variable {R : Type} [CommRing R]
def laplace : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | _+1, A => ∑ j, (-1)^j.val * A 0 j * laplace (A.submatrix Fin.succ j.succAbove)

theorem laplace_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : laplace A = A.det := by
  induction n with
  | zero => simp [laplace]
  | succ n ih =>
    rw [det_succ_row A 0, laplace]
    simp [ih]

abbrev M (R : Type) := Matrix (Fin 5) (Fin 5) R

omit [CommRing R] in
def cache (f : Fin 5 → R) : Fin 5 → R := ![f 0, f 1, f 2, f 3, f 4]

omit [CommRing R] in
theorem cache_eq (f : Fin 5 → R) : cache f = f := by ext i; fin_cases i <;> rfl

def detFast (A : M R) : R := laplace (of (cache fun i => cache fun j => A i j))

theorem detFast_eq (A : M R) : detFast A = A.det := by
  simp only [detFast, cache_eq, laplace_eq_det]
  rfl

end

def test (p : ℕ) : ZMod p :=
  detFast (npowBinRec (p^2) (companion (ZMod p)) - companion (ZMod p))

lemma regular {k L : Type} [Field k] [CommRing L] [Algebra k L] (pb : PowerBasis k L)
    (hg : minpoly k pb.gen = quintic k) :
    ∃ ρ : L →ₐ[k] M k, ρ pb.gen = companion k ∧ ∀ x, Algebra.norm k x = (ρ x).det := by
  have hd : pb.dim = 5 := by rw [← pb.natDegree_minpoly, hg, quintic_natDegree]
  let e := finCongr hd
  refine ⟨(reindexAlgEquiv k k e).toAlgHom.comp (Algebra.leftMulMatrix pb.basis), ?_, fun x => ?_⟩
  · have hc (i : Fin 5) : -(quintic k).coeff i.val = if i.val = 4 then 0 else -1 := by
      fin_cases i <;> simp [quintic, coeff_X_pow, coeff_X, coeff_one]
    rw [AlgHom.comp_apply, pb.leftMulMatrix, pb.minpolyGen_eq, hg]
    ext i j
    change (if j.val + 1 = pb.dim then -(quintic k).coeff i.val else
      if i.val = j.val + 1 then 1 else 0) = _
    rw [hd, hc]; rfl
  · rw [Algebra.norm_eq_matrix_det pb.basis]
    exact (det_reindex_self e _).symm

lemma norm_nz {k L : Type} [Field k] [CommRing L] [Algebra k L] [FiniteDimensional k L]
    (x : L) : Algebra.norm k x ≠ 0 ↔ IsUnit x := by
  refine ⟨fun h => ?_, fun h => (h.map (Algebra.norm k)).ne_zero⟩
  rw [Algebra.norm_apply] at h
  obtain ⟨y, hy⟩ := (LinearMap.equivOfDetNeZero _ h).surjective 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]

open FiniteField IntermediateField in
lemma frob_period {x : L} (h : IsIntegral (ZMod p) x) (n : ℕ) :
    x^(p^n) = x ↔ (minpoly (ZMod p) x).natDegree ∣ n := by
  have := adjoin.finiteDimensional h
  have : Finite ((ZMod p)⟮x⟯) := Module.finite_of_finite (ZMod p)
  rw [← adjoin.finrank h, ← orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
  let pb := adjoin.powerBasis h
  suffices ∀ σ : ((ZMod p)⟮x⟯) →ₐ[ZMod p] ((ZMod p)⟮x⟯), (σ = 1 ↔ (σ pb.gen : L) = x) by
    rw [this, AlgHom.coe_pow, coe_frobeniusAlgHom, ZMod.card, pow_iterate]
    rfl
  intro σ
  exact ⟨by rintro rfl; rfl, fun hx => pb.algHom_ext (Subtype.ext hx)⟩

lemma pow_iff (hir : Irreducible (quintic (ZMod p))) {x : L}
    (h : aeval x (quintic (ZMod p)) = 0) (n : ℕ) :
    x^(p^n) = x ↔ 5 ∣ n := by
  have hi : IsIntegral (ZMod p) x := ⟨_, quintic_monic _, h⟩
  rw [frob_period hi, ← minpoly.eq_of_irreducible_of_monic hir h (quintic_monic _), quintic_natDegree]

lemma irred_of_pow {x : L} (h : aeval x (quintic (ZMod p)) = 0) (h5 : x^(p^5) = x)
    (h1 : x^(p^1) ≠ x) : Irreducible (quintic (ZMod p)) := by
  have hi : IsIntegral (ZMod p) x := ⟨_, quintic_monic _, h⟩
  rw [frob_period hi, Nat.dvd_prime (by decide)] at h5
  rw [Ne, frob_period hi, Nat.dvd_one] at h1
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (quintic_monic _) (minpoly.dvd _ _ h)
    (le_of_eq ((quintic_natDegree _).trans (h5.resolve_left h1).symm))]
  exact minpoly.irreducible hi

end

lemma test_iff (p : ℕ) [Fact p.Prime] :
    Irreducible (quintic (ZMod p)) ↔ test p ≠ 0 := by
  let f := quintic (ZMod p)
  let x := AdjoinRoot.root f
  have hm : f.Monic := quintic_monic _
  have te : test p ≠ 0 ↔ IsUnit (x^(p^2)-x) := by
    obtain ⟨ρ,hρ,hn⟩ := regular (AdjoinRoot.powerBasis hm.ne_zero) (by
      rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff,
        inv_one, map_one, mul_one])
    have pow {R : Type} [Monoid R] (x : R) (n : ℕ) : npowBinRec n x = x^n := by
      induction n with
      | zero => rw [npowBinRec_zero, pow_zero]
      | succ n ih => rw [npowBinRec_succ, ih, pow_succ]
    have := (AdjoinRoot.powerBasis hm.ne_zero).finite
    rw [AdjoinRoot.powerBasis_gen] at hρ
    rw [test, detFast_eq, pow, ← hρ, ← map_pow, ← map_sub, ← hn, norm_nz]
  rw [te]
  constructor
  · intro hir
    have : Fact (Irreducible f) := ⟨hir⟩
    rw [isUnit_iff_ne_zero, sub_ne_zero, Ne, pow_iff (x := x) hir (by
      rw [aeval_def, show algebraMap (ZMod p) (AdjoinRoot f) = AdjoinRoot.of f from
        Subsingleton.elim ..]
      exact AdjoinRoot.eval₂_root f)]
    decide
  intro hu
  rw [irreducible_iff_lt_natDegree_lt hm.ne_zero (not_isUnit_of_natDegree_pos _ (by simp [f]))]
  intro q hq hd hdiv
  rw [Finset.mem_Ioc, show f.natDegree = 5 from quintic_natDegree _] at hd
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) q
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hd.1))
  have hyf : aeval y f = 0 := by simpa [hy] using map_dvd (aeval y) hdiv
  let i : AdjoinRoot f →+* AlgebraicClosure (ZMod p) := AdjoinRoot.lift (algebraMap _ _) y hyf
  have ix : i x = y := AdjoinRoot.lift_root _
  have hi : IsIntegral (ZMod p) y := ⟨_, hq, hy⟩
  apply (hu.map i).ne_zero
  rw [map_sub, map_pow, ix, sub_eq_zero, frob_period hi]
  have hmin := minpoly.natDegree_pos hi
  have hmax := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hq.ne_zero
  rw [Nat.dvd_prime (by decide)]
  omega

theorem mod_two : Irreducible (quintic (ZMod 2)) := (test_iff _).mpr (by decide +kernel)

lemma small_primes : ∀ p : Fin 98, p.val.Prime → p.val % 8 = 1 →
    p.val = 17 ∨ p.val = 41 ∨ p.val = 73 ∨ p.val = 89 ∨ p.val = 97 := by
  decide +kernel

theorem first (p : Nat.Primes) (h : p.val ≤ 97) :
    p ∈ spots ↔ p.val = 41 ∨ p.val = 97 := by
  change p.val % 8 = 1 ∧ _ ↔ _
  rcases p with ⟨p,hp⟩
  dsimp only at h ⊢
  rw [@test_iff p ⟨hp⟩]
  change p % 8 = 1 ∧ test p ≠ 0 ↔ p = 41 ∨ p = 97
  by_cases hm : p % 8 = 1
  · have := small_primes ⟨p,Nat.lt_succ_of_le h⟩ hp hm
    dsimp only at this
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · constructor
    · exact fun hs => (hm hs.1).elim
    · rintro (rfl|rfl) <;> contradiction

section derivative

def slope {R : Type} [Ring R] (x : R) : R := 5*x^4 + 3*x^2 + 2*x + 1

lemma map_slope {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (slope x) = slope (f x) := by simp [slope, map_ofNat]

lemma slope_det : (slope (companion ℤ)).det = 2297 := by
  rw [← detFast_eq]
  decide +kernel

lemma norm_deriv {k L : Type} [Field k] [CommRing L] [Algebra k L] (pb : PowerBasis k L)
    (hg : minpoly k pb.gen = quintic k) :
    Algebra.norm k ((derivative (quintic L)).eval pb.gen) = 2297 := by
  have eval : (derivative (quintic L)).eval pb.gen = slope pb.gen := by
    simp [quintic_derivative, slope]
  obtain ⟨ρ,hρ,hn⟩ := regular pb hg
  have map : ρ (slope pb.gen) = slope (ρ pb.gen) := map_slope ρ.toRingHom _
  let i := Int.castRingHom k
  have cast : i.mapMatrix (companion ℤ) = companion k := by
    ext a b
    change i (companion ℤ a b) = _
    simp [companion, apply_ite i]
  rw [eval, hn, map, hρ, ← cast, ← map_slope, ← RingHom.map_det, slope_det, map_ofNat]

end derivative

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
