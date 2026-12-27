module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Wild.Wild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.InertiaLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Local factors in elliptic frames

Read off arithmetic Frobenius traces by comparing the Euler polynomial,
a divisor of the full geometric Frobenius characteristic polynomial.
For positive depth, read off codimension using residual traces, since
triviality on a wild subgroup can be detected that way.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameLocal

open Common EC Polynomial
open Nat (Primes)

variable {E : EC ℚ} {p q : Primes} {ρ : GRep Gℚ ℤ_[p]} (h : Framed E p ρ)
include h

theorem cyclo : ρ.Cyclo p := by
  obtain ⟨b,hb⟩ := h
  intro g
  rw [← hb, LinearMap.det_toMatrix, E.det_ρT]; rfl

private theorem one_iff (g : Gℚ) : E.ρV p g = 1 ↔ ρ g = 1 := by
  obtain ⟨b,hb⟩ := h.rational
  rw [← (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.toMatrix_one, hb]
  refine map_eq_one_iff (algebraMap ℤ_[p] ℚ_[p]).mapMatrix ?_
  intro A B he
  ext i j
  exact IsFractionRing.injective _ _ (congrArg (fun M => M i j) he)

private theorem trace (g : Gℚ) :
    LinearMap.trace ℚ_[p] _ (E.ρV p g) = algebraMap ℤ_[p] ℚ_[p] (ρ.tr g) := by
  obtain ⟨b,hb⟩ := h.rational
  rw [LinearMap.trace_eq_matrix_trace _ b, hb, GRep.tr]
  simp [Matrix.trace_fin_two]

theorem degree_two (hq : q ≠ p) : E.degree q = 2 ↔ ρ.UnramAt q := by
  rw [Factors.full_iff E hq.symm, ρ.unramAt_iff]
  exact ⟨fun t g hg => (one_iff h g).mp (t hg),
    fun t g hg => (one_iff h g).mpr (t g hg)⟩

theorem degree_pos (hq : q ≠ p) :
    0 < E.degree q ↔ ∀ i ∈ Iq q, (ρ.loc q).tr i = 2 := by
  rw [Factors.degree_eq_finrank E hq.symm, Wild.trace_test (E.finrank_Vp_eq_two p)
    (Wild.det_inertia E hq.symm)]
  constructor
  · intro t i hi
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [GRep.loc_tr, ← trace h, t (loc q i) ⟨i,hi,rfl⟩, map_ofNat]
  · rintro t _ ⟨i,hi,rfl⟩
    change LinearMap.trace _ _ (E.ρV p (loc q i)) = _
    rw [trace h, ← GRep.loc_tr, t _ hi, map_ofNat]

omit h in
private lemma adj {R : Type*} [CommRing R] (A B : Mat R) (he : A * B = 1) :
    A.trace = A.det * B.trace := by
  have et : A.trace = A.adjugate.trace := by
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]
  rw [et, ← mul_one A.adjugate, ← he, ← mul_assoc, Matrix.adjugate_mul,
    smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]

private theorem full (hq : q ≠ p) :
    (E.ρV p ((ratPlace q).frob true)).charpoly =
    X^2 - C (algebraMap ℤ_[p] ℚ_[p] (ρ.tr (Frob q)) / q.val) * X +
      C ((q.val : ℚ_[p])⁻¹) := by
  obtain ⟨b,-⟩ := h.rational
  rw [← trace h, LinearMap.trace_eq_matrix_trace _ b, ← LinearMap.charpoly_toMatrix _ b,
    Matrix.charpoly_fin_two, adj _ (LinearMap.toMatrix b b (E.ρV p (Frob q))),
    LinearMap.det_toMatrix, Factors.det_geo E hq.symm, div_eq_inv_mul]
  rw [← LinearMap.toMatrix_mul, ← map_mul, Frob_eq, FPlace.frob_true, inv_mul_cancel, map_one,
    LinearMap.toMatrix_one]

theorem tr_of_two (hq : q ≠ p) (hd : E.degree q = 2) :
    ρ.tr (Frob q) = E.ap q := by
  let := padicComplex p
  have he : frobPoly true (E.ρV p) (ratPlace q) =
      X^2 - C (E.ap q / (q.val : ℚ_[p])) * X + C ((q.val : ℚ_[p])⁻¹) := by
    apply map_injective _ (algebraMap ℚ_[p] ℂ).injective
    rw [← E.eulerCompatible.eq_map_frobPoly _ p hq.symm, Factors.euler_of_two E hd]
    simp
  rw [frobPoly_unramified _ _ _ ((Factors.full_iff E hq.symm).mp hd), full h hq,
    add_left_inj, sub_right_inj, mul_left_inj' X_ne_zero, C_inj,
    div_left_inj' (by exact_mod_cast q.prop.ne_zero : (q.val : ℚ_[p]) ≠ 0)] at he
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [he, map_intCast]

open Module.End in
omit h in
private theorem full_root (x : ℚ_[p]) (hx : (frobPoly true (E.ρV p) (ratPlace q)).IsRoot x) :
    (E.ρV p ((ratPlace q).frob true)).charpoly.IsRoot x := by
  rw [frobPoly_eq, ← hasEigenvalue_iff_isRoot_charpoly] at hx
  obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
  rw [← hasEigenvalue_iff_isRoot_charpoly]
  exact hasEigenvalue_of_hasEigenvector (x := v.val)
    ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
      fun he => hv.2 (Subtype.ext he)⟩

theorem tr_of_one (hq : q ≠ p) (hd : E.degree q = 1) :
    ρ.tr (Frob q) = (q.val + 1 : ℤ_[p]) * E.ap q := by
  let := padicComplex p
  have he : frobPoly true (E.ρV p) (ratPlace q) = X - C (E.ap q / (q.val : ℚ_[p])) := by
    apply map_injective _ (algebraMap ℚ_[p] ℂ).injective
    rw [← E.eulerCompatible.eq_map_frobPoly _ p hq.symm, Factors.euler_of_one E hd]
    simp
  have e := full_root (E := E) (q := q) (p := p) (E.ap q / (q.val : ℚ_[p]))
    (by rw [he, IsRoot.def]; simp)
  rw [full h hq, IsRoot.def] at e
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at e
  have : (q.val : ℚ_[p]) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  field_simp at e
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [map_mul, map_add, map_natCast, map_one, map_intCast]
  rcases Factors.ap_of_one E hd with ha|ha <;> rw [ha] at e ⊢ <;> push_cast at e ⊢
  · linear_combination -e
  · linear_combination e

omit h in
private lemma wild {σ : GRep (Gq q) ℤ_[p]} (hc : σ.Cyclo p) (hq : q ≠ p)
    {w : Gq q} (hw : w ∈ Wq q) :
    σ w = 1 ↔ (σ.extend (ZMod p)).tr w = 2 := by
  constructor
  · intro e
    rw [GRep.extend_tr, GRep.tr, e, Mat.trace_one, map_ofNat]
  intro ht
  obtain ⟨n,hn⟩ := Wq_pow_discrete (σ.extend (ZMod p)) hw
  have ne : (↑(q.val ^ n) : ZMod p) ≠ 0 := by
    rw [Nat.cast_pow]
    refine pow_ne_zero _ ?_
    rw [Ne, CharP.cast_eq_zero_iff _ p, Nat.prime_dvd_prime_iff_eq p.prop q.prop]
    exact fun h => hq (Subtype.ext h.symm)
  have he := Mat.unip_eq ((hc.extend (ZMod p)).Iq hq (Wq_le _ hw)) ht ne hn
  have hσ : LocalRestore (σ.extend (ZMod p)) σ := ⟨hc, rfl⟩
  apply zcp_mat_injective p
  rw [map_one]
  exact hσ.lift.wild_ker hq hw he

theorem codim_eq (hq : q ≠ p) {r : ℝ} (hr : 0 < r) :
    open scoped Classical in
    E.codim q r = if ∀ g ∈ (ratPlace q).absUpper r, (ρ.extend (ZMod p)).tr g = 2 then 0 else 2 := by
  classical
  have hw {g : Gℚ} (hg : g ∈ (ratPlace q).absUpper r) :
      g ∈ (E.ρV p).ker ↔ (ρ.extend (ZMod p)).tr g = 2 := by
    rw [MonoidHom.mem_ker, one_iff h]
    obtain ⟨w,hw,rfl⟩ := hg
    exact wild ((cyclo h).loc q) hq (localUpper_le_wild _ hr hw)
  rw [Wild.codim_high E hq.symm hr]
  exact if_congr
    ⟨fun he _ hg => (hw hg).mp (he hg), fun he g hg => (hw hg).mpr (he g hg)⟩ rfl rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameLocal
