module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw

/-!
# Fare factors and dual exponential matrix

In deck coordinates. First the Euler polynomial evaluations in
the rational group ring; then the algebraic matrix and its action
on the primitive eigenspaces.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 64000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Patch _root_.Matrix Matrix Comparator.Kato
open Module hiding Finite
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {e : ℤ} {y : E.cofShape → ℤ}
variable {T O I : Type} [CommRing O] [Algebra ℤ_[p] O] [Fintype I] [DecidableEq I]

local notation "Z" => ℤ_[p]

open BirchSwinnertonDyer.BSDSpec.Kato (Deck Tower Ratio Qbar)
open Compass

variable {n : ℕ}

namespace Ferry

section
open MonoidAlgebra Polynomial

/-- Support factor as a rational group-ring element. -/
def factor (E : EC ℚ) (p : Primes) (S : Finset Primes) (n : ℕ) :
    MonoidAlgebra ℚ (Deck p n) :=
  ∏ q ∈ S.erase p, aeval
    (Ring.inverse (q.val : MonoidAlgebra ℚ (Deck p n)) * single (index p n (ratPlace q).arithFrob) 1)
    (E.eulerPoly q)

private lemma map_factor {A : Type} [CommRing A] (f : MonoidAlgebra ℚ (Deck p n) →+* A) :
    f (factor E p S n) =
      ∏ q ∈ S.erase p, aeval
        (Ring.inverse (q.val : A) * f (single (index p n (ratPlace q).arithFrob) 1))
        (E.eulerPoly q) := by
  rw [factor,map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have u : IsUnit (q.val : MonoidAlgebra ℚ (Deck p n)) := by
    rw [← map_natCast (algebraMap ℚ _)]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr q.prop.ne_zero))
  have v : f (Ring.inverse q.val) = Ring.inverse (q.val : A) := by
    rw [← map_natCast f]
    refine left_inv_eq_right_inv ?_ (Ring.mul_inverse_cancel _ (u.map f))
    rw [← map_mul,Ring.inverse_mul_cancel _ u,map_one]
  rw [← v,← map_mul]
  exact (DFunLike.congr_fun (aeval_algHom f.toIntAlgHom _) _).symm

lemma factor_label (T : Tower p) (a : Deck p n) :
    ((factor E p S n).coeff a : ℚ_[p]) =
      (T.evalLabel n (E.fare p (twist T) S)).coeff a := by
  let f := (mapRingHom (Deck p n) (algebraMap Z ℚ_[p])).comp (T.evalLabel n).toRingHom
  have h : mapRingHom _ (algebraMap ℚ ℚ_[p]) (factor E p S n) =
      f (E.fare p (twist T) S) := by
    rw [map_factor, E.fare_def,map_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [E.map_token_ring _ (Finset.mem_erase.mp hq).1]
    simp [f,twist,T.evalLabel_ψ,index]
  have := congrArg (fun x => x.coeff a) h
  simpa [f] using this

/-- Action on a character. -/
def scale (E : EC ℚ) (S : Finset Primes) (χ : Deck p n →* ℂ) : ℂ :=
  ∑ a, (factor E p S n).coeff a * χ a

lemma scale_eq (hp : p ∈ S) (χ : Deck p n →* ℂ) :
    scale E S χ * E.twS {p} (fun q => χ (index p n (ratPlace q).arithFrob)) =
      E.twS S (fun q => χ (index p n (ratPlace q).arithFrob)) := by
  have hs : scale E S χ = (lift ℚ _ _ χ).toRingHom (factor E p S n) := by
    simp [scale,lift_apply',Finsupp.sum_fintype]
  have b (a) : ‖χ a‖ ≤ 1 :=
    (χ.isOfFinOrder (isOfFinOrder_of_finite a)).norm_eq_one.le
  conv_rhs => rw [E.twS_mono (Finset.singleton_subset_iff.mpr hp) (fun _ _ => b _)]
  rw [hs,map_factor]
  simp [lift_single,Finset.sdiff_singleton_eq_erase,div_eq_inv_mul]

end

section
variable (E S) (r : Deck p n →* Matrix I I ℤ)

/-- Matrix of support operator, right of the raw tower matrix. -/
def cargo (K : Type) [Field K] [CharZero K] : Matrix I I K :=
  ∑ a, ((factor E p S n).coeff a : K) • (r a).castInt K

lemma cargo_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) :
    (cargo E S r K).map f = cargo E S r L := by
  ext
  simp [cargo,Matrix.sum_apply,castInt_apply]

/-- The de Rham matrix (in Lie coordinates). We divide by two since
d is for the doubled input X. -/
def manifest (d : Deck p n → Qbar) : Matrix I I Qbar :=
  (∑ b, (d b / 2) • (r b).castInt Qbar) * cargo E S r Qbar

lemma manifest_map {K : Type} [Field K] [CharZero K]
    (f : Qbar →+* K) (d) :
    (manifest E S r d).map f =
      (∑ b, (f (d b) / 2) • (r b).castInt K) * cargo E S r K := by
  rw [manifest,Matrix.map_mul,cargo_map]
  congr 1
  ext
  simp [Matrix.sum_apply,castInt_apply,map_ofNat]

end

variable {r : Deck p n →* Matrix I I ℤ}
variable {W : WeierstrassCurve ℤ} (R : Rig E W p)
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Deck p n →* ℂ}

private lemma cargo_action (s : Scene E S y e r v ν) (i) :
    cargo E S r ℂ *ᵥ v i = scale E S (ν i) • v i := by
  rw [cargo,sum_mulVec,scale]
  simp_rw [smul_mulVec,s.eigen,smul_smul,← Finset.sum_smul]

lemma pair_two (he : e = 1 ∨ e = -1) :
    R.F.pair (R.F.y e) (R.F.X e) = 2 :=
  (R.F.signs _ he).2.2.1

/-- Period equation on every eigenspace. -/
lemma manifest_eigen {d} (h : Ratio R.F (R.F.X e) n d)
    (s : Scene E S (R.F.y e) e r v ν) (he : e = 1 ∨ e = -1) (i) :
    E.readingPeriod (R.F.y e) • ((manifest E S r d).map placesQ.ιInf *ᵥ v i) =
      E.twS S (fun q => ν i (index p n (ratPlace q).arithFrob)) • v i := by
  rw [manifest_map,← mulVec_mulVec,cargo_action s,mulVec_smul,sum_mulVec]
  simp_rw [smul_mulVec,s.eigen,smul_smul,← Finset.sum_smul]
  simp_rw [mul_comm (_ / 2 : ℂ),← mul_div_assoc,← Finset.sum_div]
  rw [smul_smul, mul_comm _ (scale ..),_root_.mul_assoc, ← mul_div_assoc, ← R.period,
    h.fourier (ν i) e (s.sign i), pair_two R he, Int.cast_ofNat,R.L]
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
  exact congrArg (· • v i) (scale_eq s.loom.eligible.mem _)

end Ferry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
