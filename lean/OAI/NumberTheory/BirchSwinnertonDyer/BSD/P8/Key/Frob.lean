module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calc.ModImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ResidualImageAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Counts.Counts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Halves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Line
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Moving a line

Frobenius characteristic polynomials on torsion.

To move a given line at odd p on E, we take the line to be cyclotomic on inertia
at 389 and use the counts at two and three.
For F₁ at five, we can also simply use Frobenius at eleven.
At two on E we use absence of rational two-torsion (irreducible cubic).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P6.Three89 Function

namespace BSD.P8.Key

open Module Bore

section Arithmetic
open Polynomial

private theorem geo (A : EC ℚ) {p q : Nat.Primes}
    (ne : p ≠ q) (hd : A.degree q = 2) :
    (A.ρV p (Fr q)⁻¹).charpoly =
      X ^ 2 - Polynomial.C (A.ap q / (q.val : ℚ_[p])) * X +
        Polynomial.C ((q.val : ℚ_[p])⁻¹) := by
  let := padicComplex p
  have e := EC.Factors.euler_of_two A hd
  rw [A.eulerCompatible.eq_map_frobPoly _ p ne, frobPoly_unramified _ _ _
    ((EC.Factors.full_iff A ne).mp hd), FPlace.frob_true] at e
  apply Polynomial.map_injective (algebraMap ℚ_[p] ℂ) (algebraMap ℚ_[p] ℂ).injective
  simpa [Fr] using e

private lemma inverseTest {k B : Type} [Field k] [Ring B] [Algebra k B]
    {f g : B} (h : f * g = 1) {x : k} (hx : x ≠ 0) :
    algebraMap _ _ x - f = f * ((-x) • (algebraMap _ _ x⁻¹ - g)) := by
  rw [mul_smul_comm, mul_sub, h, ← Algebra.commutes, ← Algebra.smul_def, neg_smul, smul_sub,
    smul_inv_smul₀ hx, neg_sub, Algebra.algebraMap_eq_smul_one]

private theorem arith (A : EC ℚ) {p q : Nat.Primes}
    (ne : p ≠ q) (hd : A.degree q = 2) :
    (A.ρV p (Fr q)).charpoly = X ^ 2 - (A.ap q : ℚ_[p][X]) * X + (q.val : ℚ_[p][X]) := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono ?_
  rintro x ⟨-, hx⟩
  change x ≠ 0 at hx
  have h : A.ρV p (Fr q) * A.ρV p (Fr q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [_root_.Set.mem_ofPred_eq, LinearMap.eval_charpoly, inverseTest h hx, map_mul, LinearMap.det_smul,
    ← LinearMap.eval_charpoly, geo A ne hd, EC.Factors.det_F A ne,
    A.finrank_Vp, A.dim_eq_one]
  have nq : (q.val : ℚ_[p]) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_intCast, eval_natCast]
  field_simp
  ring

private theorem residue_poly (A : EC ℚ) {p q : Nat.Primes}
    (ne : p ≠ q) (hd : A.degree q = 2) :
    (A.ρₙ p (Fr q)).toLinearMap.charpoly =
      X ^ 2 - (A.ap q : Polynomial (ZMod p)) * X + (q.val : Polynomial (ZMod p)) := by
  have eq : (A.ρT p (Fr q)).charpoly =
      X ^ 2 - (A.ap q : ℤ_[p][X]) * X + (q.val : ℤ_[p][X]) := by
    apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective
    rw [← LinearMap.charpoly_baseChange]
    change (A.ρV p _).charpoly = _
    rw [arith _ ne hd]
    simp
  rw [← A.charpoly_ρₙ, eq]
  simp

private theorem sample {p q : Nat.Primes} (hq : q.val = 2 ∨ q.val = 3) (ne : p ≠ q) :
    (E.ρₙ p (Fr q)).toLinearMap.charpoly =
      X ^ 2 + 2 * X + (q.val : Polynomial (ZMod p)) := by
  have deg : E.degree q = 2 := degree_two_of_good _ _ (goodE _ (by omega))
  have ap := Counts.ap_small q hq
  rw [residue_poly E ne deg, ap]
  simp

/-- Irreducibility for F₁, at five using the count at eleven. -/
public theorem displace (x : F1.Short 5) (hx : x ≠ 0) :
    ∃ σ, F1.ρₙ 5 σ x ∉ Submodule.span (ZMod 5) {x} := by
  let p : Nat.Primes := ⟨5, by decide⟩
  let q : Nat.Primes := ⟨11, by decide⟩
  have deg : F1.degree q = 2 := degree_two_of_good _ _ (good _ _ (by decide) (by decide))
  have ap : F1.ap q = 4 := by
    have h := AV.card_special (F1.locAV (ratPlace q))
    rw [show Nat.card _ = 8 from Calc.counts.1,
      show (F1.locAV _).localTamagawa = _ from tamagawa _ _, one_mul] at h
    rw [EC.ap, _root_.ite_eq_left deg, AV.euler_eval_one, ← h, EC.dim_eq_one, pow_one,
      show (ratPlace q).q = 11 from rfl]
    norm_num [q, Complex.div_re]
  refine ⟨Fr q, fun h => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have eig : End.HasEigenvalue (F1.ρₙ p (Fr q)).toLinearMap a :=
    End.hasEigenvalue_of_hasEigenvector (x := x) ⟨End.mem_eigenspace_iff.mpr ha.symm, hx⟩
  have no : ∀ z : ZMod p, z ^ 2 - 4 * z + 11 ≠ 0 := by decide
  have : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  rw [End.hasEigenvalue_iff_isRoot_charpoly, residue_poly _ (by decide) deg, ap, IsRoot] at eig
  apply no a
  simpa [q] using eig

end Arithmetic

section Line
open Filter
variable (A : EC ℚ) (p : Nat.Primes)

private lemma eigenline (x : A.Short p) (hx : x ≠ 0)
    (line : ∀ σ, A.ρₙ p σ x ∈ Submodule.span (ZMod p) {x}) :
    ∃ χ : GalAbs ℚ →* (ZMod p)ˣ, IsLocallyConstant χ ∧
      ∀ σ, (χ σ).val • x = A.ρₙ p σ x := by
  choose c hc using fun σ => Submodule.mem_span_singleton.mp (line σ)
  let χ : GalAbs ℚ →* ZMod p :=
    { toFun := c
      map_one' := smul_left_injective _ hx <| (hc 1).trans (by simp)
      map_mul' := fun σ τ => smul_left_injective _ hx <|
        (hc _).trans (by rw [map_mul, LinearEquiv.mul_apply, ← hc, map_smul,
          ← hc, ← mul_smul, mul_comm]) }
  refine ⟨χ.toHomUnits, (IsLocallyConstant.iff_eventually_eq _).mpr (fun σ => ?_), hc⟩
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (A.lc_ρₙ p) σ] with τ h
  exact Units.ext (smul_left_injective _ hx ((hc _).trans (by rw [h, ← hc]; rfl)))

private lemma not_dvd {q p : Nat.Primes} (h : q ≠ p) : ¬ q.val ∣ p.val :=
  fun hd => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hd))

private theorem eigen_frob (s : Nat.Primes)
    (good : ∀ r : Nat.Primes, r ≠ s → A.GoodAt (ratPlace r))
    (x : A.Short p) (hx : x ≠ 0)
    (u : ∀ σ ∈ Iner s, A.ρₙ p σ x = (cycMod ℚ p σ).val • x)
    (χ : GalAbs ℚ →* (ZMod p)ˣ) (lc : IsLocallyConstant χ)
    (hχ : ∀ σ, (χ σ).val • x = A.ρₙ p σ x)
    (q : Nat.Primes) (ne : q ≠ p) :
    (χ (Fr q)).val = 1 ∨ (χ (Fr q)).val = q.val := by
  have cyc (σ) (hσ : σ ∈ Iner s) : χ σ = cycMod ℚ p σ :=
    Units.ext (smul_left_injective _ hx ((hχ σ).trans (u _ hσ)))
  have away (r : Nat.Primes) (hr : r ≠ p) (σ) (hσ : σ ∈ Iner r) : χ σ = 1 := by
    rcases eq_or_ne r s with rfl | h
    · exact (cyc σ hσ).trans (cycMod_inertia _ (not_dvd hr) hσ)
    have unr : A.ρT p σ = 1 := A.unram_ρT _ (good r h) p hr.symm hσ
    apply Units.ext
    apply smul_left_injective _ hx
    dsimp only
    rw [Units.val_one, one_smul, hχ]
    obtain ⟨y, rfl⟩ := A.firstLayer_surjective p x
    rw [← A.firstLayer_ρT, unr]; rfl
  have closed (ψ : GalAbs ℚ →* (ZMod p)ˣ) (lc : IsLocallyConstant ψ) :
      IsClosed (ψ.ker : Set (GalAbs ℚ)) := by
    constructor
    exact lc {1}ᶜ
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have act (σ : GalAbs ℚ) : σ • x.val = (χ σ).val.val • x.val := by
    have eq : A.ρₙ p σ x = (χ σ).val.val • x := by
      rw [← hχ, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    exact congrArg Subtype.val eq
  have dich : (∀ σ ∈ Iner p, χ σ = 1) ∨ (∀ σ ∈ Iner p, χ σ = cycMod ℚ p σ) := by
    rcases eq_or_ne p s with rfl | hp
    · exact .inr cyc
    · exact (good p hp).inertia_eigenline x.val (ntors.smul_val x) hx' χ act
  rcases dich with h | h
  · left
    rw [fr_unram χ (closed χ lc)]
    · rfl
    · intro r
      rcases eq_or_ne r p with rfl | hr
      · exact fun σ => h σ
      · exact fun σ => away r hr σ
  right
  let c := cycMod ℚ p
  have hc : IsLocallyConstant c := by
    have e : LinearEquiv.det ∘ A.ρₙ p = ⇑c := funext fun σ =>
      A.det_ρₙ A.dim_eq_one _ p 1 (by simp) _
    exact e ▸ (A.lc_ρₙ p).comp _
  have inert (r) : Iner r ≤ (χ / c).ker := by
    intro σ hσ
    apply div_eq_one.mpr
    rcases eq_or_ne r p with rfl | hr
    · exact h σ hσ
    · exact (away _ hr σ hσ).trans (cycMod_inertia _ (not_dvd hr) hσ).symm
  have eq : χ (Fr q) = c (Fr q) := div_eq_one.mp (fr_unram
    (χ / c) (closed _ (lc.div hc)) inert q)
  rw [eq]
  exact cycMod_arithFrob _ (not_dvd ne)

end Line

private def two : Nat.Primes := ⟨2, by decide⟩
private def three : Nat.Primes := ⟨3, by decide⟩

attribute [-instance] DivisionRing.toRatAlgebra in
private theorem no_two_line (x : E.Short two) (hx : x ≠ 0)
    (χ : GalAbs ℚ →* (ZMod two)ˣ)
    (hχ : ∀ σ, (χ σ).val • x = E.ρₙ two σ x) :
    False := by
  have fix (σ) : E.ρₙ two σ x = x := by
    rw [← hχ, (show ∀ a : ZMod two, a ≠ 0 → a = 1 by decide) _ (χ σ).ne_zero, one_smul]
  obtain ⟨y, hy⟩ := E.gal_descend x.val fun σ => congrArg Subtype.val (fix σ)
  have h : 2 • y = 0 := by
    apply E.extend_injective ℚ (AlgebraicClosure ℚ)
    rw [map_nsmul, hy, map_zero]
    exact ntors.smul_val x
  rw [Descent.no_two _ h, map_zero] at hy
  exact hx (Subtype.ext hy.symm)

open Polynomial in
public theorem displace_odd (p : Nat.Primes) (hp : p.val ≠ 2) (s : Nat.Primes) (hs : s.val = 389)
    (x : E.Short p) (hx : x ≠ 0)
    (u : ∀ σ ∈ (ratPlace s).inertia, E.ρₙ p σ x = (cycMod ℚ p σ).val • x) :
    ∃ σ, E.ρₙ p σ x ∉ Submodule.span (ZMod p) {x} := by
  by_contra! line
  obtain ⟨χ, lc, hχ⟩ := eigenline E p x hx line
  have good (r) (hr : r ≠ s) := goodE r (fun e => hr (Subtype.ext (e.trans hs.symm)))
  have odd : p ≠ two := fun e => hp (congrArg Subtype.val e)
  have test (q : Nat.Primes) (hq : q.val = 2 ∨ q.val = 3) (ne : q ≠ p) :
      p.val ∣ q.val + 3 := by
    have eig : End.HasEigenvalue (E.ρₙ p (Fr q)).toLinearMap (χ (Fr q)).val :=
      End.hasEigenvalue_of_hasEigenvector (x := x) ⟨End.mem_eigenspace_iff.mpr (hχ _).symm, hx⟩
    rw [End.hasEigenvalue_iff_isRoot_charpoly, sample hq ne.symm, IsRoot] at eig
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_ofNat, eval_natCast] at eig
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_ofNat]
    have nz : (q.val : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp (not_dvd ne.symm)
    rcases eigen_frob E p s good x hx u χ lc hχ q ne with h | h <;> rw [h] at eig
    · linear_combination eig
    · apply (mul_eq_zero.mp (show (q.val : ZMod p) * (q.val + 3) = 0 by
        linear_combination eig)).resolve_left nz
  have hp : p.val = 5 := (Nat.prime_dvd_prime_iff_eq p.prop (by decide : Nat.Prime 5)).mp
    (test two (.inl rfl) odd.symm)
  have ne : three ≠ p := by rintro rfl; exact (by decide : three.val ≠ 5) hp
  have bad := test three (.inr rfl) ne
  rw [hp] at bad
  exact (by decide : ¬ 5 ∣ three.val + 3) bad

public theorem displace_two (x : E.Short 2) (hx : x ≠ 0) :
    ∃ σ, E.ρₙ 2 σ x ∉ Submodule.span (ZMod 2) {x} := by
  by_contra! line
  obtain ⟨χ, _, hχ⟩ := eigenline E two x hx line
  exact no_two_line x hx χ hχ

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
