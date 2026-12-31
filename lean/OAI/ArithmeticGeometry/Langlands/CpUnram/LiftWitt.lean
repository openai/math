module

public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
public import OAI.ArithmeticGeometry.Langlands.UnramifiedConstants
import OAI.ArithmeticGeometry.Langlands.UnramLift
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Lift of unramified constants to the Witt field
-/

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.CpUnram

open NumberTheory.Langlands

open NumberTheory.Langlands.Witt
open scoped Witt.Laurent.PAdic

variable (p : ℕ) [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "k" => resField K

private theorem sharp_root {n : ℕ} (hn : p.Coprime n) {x : Cp p} (hx : x ^ n = 1) :
    ∃ y : unitBall K, y ^ n = 1 ∧ Tilt.sharp y.val = x := by
  have hn' := periodUnram.pos hn
  rcases (Nat.succ_le_of_lt hn').eq_or_lt with he | he
  · have : n = 1 := he.symm
    subst n
    rw [pow_one] at hx
    subst x
    exact ⟨1, one_pow _, map_one _⟩
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hn he
  have hi : (x ^ m) ^ p = x := by
    rw [← pow_mul, mul_comm m p, ← Nat.mod_add_div (p*m) n, hm, pow_add, pow_mul, hx,
      one_pow, mul_one, pow_one]
  let y : K := {
    val := fun i => x ^ m ^ i
    val_pow_p := fun i => by rw [pow_succ', pow_mul, pow_right_comm, hi]
  }
  have hy : y ^ n = 1 := by
    ext i
    rw [Tilt.val_pow]
    exact (pow_right_comm x _ n).trans (by rw [hx, one_pow, Tilt.val_one])
  have hy' : y ∈ unitBall K := by
    rw [mem_unitBall]
    apply le_of_eq
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn'.ne' |>.mp
    rw [← norm_pow, hy, norm_one, one_pow]
  refine ⟨⟨y, hy'⟩, Subtype.ext hy, ?_⟩
  change x ^ m ^ 0 = x
  rw [pow_zero, pow_one]

public theorem resLift_root {n : ℕ} (hn : p.Coprime n) {x : unitBall K} (hx : x ^ n = 1) :
    resLift p (unitBall.residue K x) = x := by
  let r := unitBall.residue K
  let y := resLift p (r x)
  have hr : r y = r x := residue_resLift _ _
  have hx' : (r x) ^ n = 1 := by rw [← map_pow, hx, map_one]
  have hy : y ^ n = 1 := by unfold y; rw [← map_pow, hx', map_one]
  have h := geom_sum₂_mul y x n
  rw [hy, hx, sub_self] at h
  refine sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ?_)
  apply ne_zero_of_map (f := r)
  simp only [map_sum, map_mul, map_pow, hr, geom_sum₂_self]
  apply mul_ne_zero
  · rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun hd => (Fact.out (p := p.Prime)).ne_one (Nat.eq_one_of_dvd_coprimes hn dvd_rfl hd)
  · apply pow_ne_zero
    intro h
    rw [h, zero_pow (periodUnram.pos hn).ne'] at hx'
    exact zero_ne_one hx'

private def phi : CpUnram p →ₐ[ℚ_[p]] CpUnram p :=
  ⟨Laurent.frob.toRingHom, Laurent.frob_algebraMap⟩

private theorem supports : periodUnram.SupportsRoots (phi p) := by
  intro n hn
  have : NeZero n := ⟨(periodUnram.pos hn).ne'⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cp p) n
  obtain ⟨y, hy, hxy⟩ := sharp_root p hn hx.pow_eq_one
  let a := unitBall.residue K y
  let z := Laurent.teich p a
  have hz : theta p z = x := by
    unfold z a
    rw [theta_teich, resLift_root p hn hy, hxy]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · apply (show Function.Injective (theta p) from (theta p).injective)
    rw [map_pow, hz, hx.pow_eq_one, map_one]
  · intro i hi
    apply hx.dvd_of_pow_eq_one
    rw [← hz, ← map_pow, hi, map_one]
  · change Laurent.frob (Laurent.teich p a) = _
    rw [Laurent.frob_teich, map_pow]

/-- Canonical lift of the unramified subfield to the Witt field. -/
public def lift : periodUnram p →ₐ[ℚ_[p]] CpUnram p :=
  periodUnram.lift (supports p) (theta p) (theta p).injective

@[simp] public theorem theta_lift (x : periodUnram p) :
    theta p (lift p x) = algebraMap (QpBar p) (Cp p) x :=
  periodUnram.map_lift _ _ _ x

public theorem frob_lift {g : Gp p} (hg : periodUnram.IsFrob g) (x : periodUnram p) :
    Laurent.frob (lift p x) = lift p (periodUnram.restrict g x) :=
  periodUnram.phi_lift (supports p) _ _ hg x

private theorem theta_bound_unit (x : CpUnram p) (hx : ‖x‖ ≤ 1) :
    ‖theta p x‖ ≤ 1 := by
  have h : (toAinfQ p x).Fil 0 := by
    rw [Laurent.fil_iff_norm_le, Laurent.radius_coe, neg_zero, zpow_zero]
    exact (Laurent.norm_map_le _ _).trans hx
  obtain ⟨w, hw⟩ := Laurent.fil_zero_iff.mp h
  rw [theta_def, ← hw, Ainf.thetaQ_of]
  exact unitBall.norm_le_one (Ainf.theta p (Cp p) w)

private theorem theta_bound (x : CpUnram p) : ‖theta p x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero]
  obtain ⟨i, hi⟩ := Laurent.exists_ord_eq hx
  let c : ℚ_[p] := (p : ℚ_[p]) ^ i
  have hc : ‖c‖ = ‖x‖ := by
    unfold c
    rw [norm_zpow, Padic.norm_p, Laurent.norm_eq_zpow hi, inv_zpow, zpow_neg]
  have : ‖c⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have h := theta_bound_unit p _ this
  rw [AlgHom.map_smul_of_tower, norm_smul, norm_inv, hc, inv_mul_le_one₀ (norm_pos_iff.mpr hx)] at h
  exact h

@[simp] public theorem norm_theta (x : CpUnram p) : ‖theta p x‖ = ‖x‖ := by
  refine (theta_bound p x).antisymm ?_
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero]
  have h := theta_bound p (x⁻¹)
  rwa [map_inv₀, norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero (theta p)).mpr hx))
    (norm_pos_iff.mpr hx)] at h

public theorem isometry_theta : Isometry (theta p) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_theta p)

@[simp] public theorem norm_lift (x : periodUnram p) : ‖lift p x‖ = ‖x‖ := by
  rw [← norm_theta p, theta_lift, norm_algebraMap, norm_one, mul_one]
  rfl

public theorem isometry_lift : Isometry (lift p) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_lift p)

end OAI.ArithmeticGeometry.Langlands.CpUnram
