module

public import OAI.NumberTheory.Langlands.TwistBasic
public import OAI.NumberTheory.Langlands.BZ.RankOne
public import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Letters as cuspidal irreducibles

Results using duals or constructing a letter out of a cuspidal
use `[BasicTheory K]`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace UPCusp

variable (x : UPCusp K)

omit [IsUltrametricDist K] in
@[simp] lemma slope_toIrr : x.toIrr.slope = 0 :=
  x.slope_of_unitary x.unitary

@[simp] lemma toIrr_toLetter : x.toLetter.toIrr = x.toIrr := by
  simp [Letter.toIrr]

lemma toIrr_twist {χ : LocalChar K} (hχ : χ.IsUnitary) :
    (x.twist χ).toIrr = x.toIrr.twist χ :=
  x.toIrr_update _ ((x.toIrr.cuspidal_twist_iff χ).mpr x.cuspidal)
    (x.toIrr.unitary_twist x.unitary hχ)

@[simp] lemma twist_one : x.twist 1 = x := by
  apply ext
  rw [toIrr_twist x .one, Irr.twist_one]

lemma twist_twist {χ η : LocalChar K} (hχ : χ.IsUnitary) (hη : η.IsUnitary) :
    (x.twist χ).twist η = x.twist (χ * η) := by
  apply ext
  rw [toIrr_twist _ hη, toIrr_twist _ hχ, Irr.twist_twist, toIrr_twist _ (hχ.mul hη)]

variable [BasicTheory K]

lemma toIrr_dual : x.dual.toIrr = x.toIrr.dual := by
  apply x.toIrr_update
  · change Cuspidal x.toIrr.dual.rep
    rw [x.toIrr.dual_eq_conjugate x.unitary, Irr.cuspidal_conjugate_iff]
    exact x.cuspidal
  · change x.toIrr.dual.rep.Unitarizable
    rw [x.toIrr.dual_eq_conjugate x.unitary]
    exact x.toIrr.unitary_conjugate x.unitary

lemma dual_dual : x.dual.dual = x := by
  apply ext
  rw [toIrr_dual, toIrr_dual, Irr.dual_dual]

lemma dual_twist {χ : LocalChar K} (hχ : χ.IsUnitary) :
    (x.twist χ).dual = x.dual.twist χ⁻¹ := by
  apply ext
  rw [toIrr_dual, toIrr_twist _ hχ, toIrr_twist _ hχ.inv, toIrr_dual, Irr.dual_twist]

end UPCusp

namespace Letter

variable (x : Letter K)

lemma cuspidal : Cuspidal x.toIrr.rep :=
  (x.base.toIrr.cuspidal_nu_iff _).mpr x.base.cuspidal

@[simp] lemma slope_toIrr : x.toIrr.slope = x.exp := by
  simp [toIrr, Irr.slope_nu _ x.base.pos]

lemma toIrr_injective : Function.Injective (toIrr (K := K)) := by
  intro x y h
  have e : x.exp = y.exp := by rw [← slope_toIrr, ← slope_toIrr, h]
  rw [toIrr, toIrr, e] at h
  exact Letter.ext (UPCusp.ext (Irr.nu_injective _ h)) e

lemma toIrr_shift (r : ℝ) : (x.shift r).toIrr = x.toIrr.nu r := by
  rw [toIrr, toIrr, base_shift, exp_shift, Complex.ofReal_add, Irr.nu_nu]

lemma toIrr_twist (χ : LocalChar K) : (x.twist χ).toIrr = x.toIrr.twist χ := by
  rw [toIrr, toIrr, base_twist, exp_twist,
    UPCusp.toIrr_twist _ χ.unitaryPart_isUnitary,
    Irr.nu, Irr.nu, Irr.twist_twist, Irr.twist_twist,
    Complex.ofReal_add, LocalChar.normPow_add, LocalChar.unitaryPart,
    mul_left_comm, div_mul_cancel]

@[simp] lemma twist_normPow_real (r : ℝ) : x.twist (.normPow K r) = x.shift r := by
  apply toIrr_injective
  rw [toIrr_twist, toIrr_shift, Irr.nu]

@[simp] lemma twist_one : x.twist 1 = x := by
  apply toIrr_injective
  rw [toIrr_twist, Irr.twist_one]

lemma twist_twist (χ η : LocalChar K) : (x.twist χ).twist η = x.twist (χ * η) := by
  apply toIrr_injective
  rw [toIrr_twist, toIrr_twist, Irr.twist_twist, toIrr_twist]

lemma twist_injective (χ : LocalChar K) : Function.Injective (fun x : Letter K => x.twist χ) := by
  intro x y h
  apply toIrr_injective
  apply Irr.twist_injective χ
  simpa only [toIrr_twist] using congrArg toIrr h

lemma unitary_iff : x.toIrr.rep.Unitarizable ↔ x.exp = 0 := by
  constructor
  · intro h
    rw [← slope_toIrr]
    exact x.toIrr.slope_of_unitary h
  · intro h
    rw [toIrr, h, Complex.ofReal_zero, Irr.nu_zero]
    exact x.base.unitary

variable [BasicTheory K]

lemma toIrr_dual : x.dual.toIrr = x.toIrr.dual := by
  rw [toIrr, toIrr, base_dual, exp_dual, UPCusp.toIrr_dual, Irr.dual_nu, Complex.ofReal_neg]

lemma toIrr_conjugate : x.conjugate.toIrr = x.toIrr.conjugate := by
  rw [toIrr, toIrr, base_conjugate, exp_conjugate, UPCusp.toIrr_dual,
    x.base.toIrr.dual_eq_conjugate x.base.unitary, Irr.conjugate_nu, Complex.conj_ofReal]

lemma toIrr_hermDual : x.hermDual.toIrr = x.toIrr.hermDual := by
  rw [toIrr, toIrr, base_hermDual, exp_hermDual, Irr.hermDual_nu, Complex.conj_ofReal,
    x.base.toIrr.hermDual_eq x.base.unitary, Complex.ofReal_neg]

lemma dual_dual : x.dual.dual = x :=
  Letter.ext x.base.dual_dual (neg_neg _)

lemma conjugate_conjugate : x.conjugate.conjugate = x :=
  Letter.ext x.base.dual_dual rfl

lemma conjugate_dual : x.dual.conjugate = x.hermDual :=
  Letter.ext x.base.dual_dual rfl

lemma dual_twist (χ : LocalChar K) : (x.twist χ).dual = x.dual.twist χ⁻¹ := by
  apply toIrr_injective
  rw [toIrr_dual, toIrr_twist, Irr.dual_twist, toIrr_twist, toIrr_dual]

end Letter

lemma Irr.exists_letter [BasicTheory K] (x : Irr K) (hp : 0 < x.rank)
    (hc : Cuspidal x.rep) : ∃ y : Letter K, y.toIrr = x := by
  let b := x.nu (-x.slope)
  have hc' : Cuspidal b.rep := (x.cuspidal_nu_iff _).mpr hc
  have hu : b.central.IsUnitary := by
    rw [b.central_unitary_iff]
    simp [b, slope_nu _ hp]
  have hu' : b.rep.Unitarizable := BasicTheory.cuspidal_unitary b.irred hc' hu
  refine ⟨⟨⟨b, hp, hc', hu'⟩, x.slope⟩, ?_⟩
  change (x.nu (-x.slope)).nu x.slope = x
  rw [nu_nu, neg_add_cancel, nu_zero]

lemma Irr.cuspidal_dual [BasicTheory K] (x : Irr K) (hc : Cuspidal x.rep) :
    Cuspidal x.dual.rep := by
  rcases Nat.eq_zero_or_pos x.rank with h|h
  · exact cuspidal_of_le_one _ (by simp [h])
  · obtain ⟨y, rfl⟩ := x.exists_letter h hc
    rw [← y.toIrr_dual]
    exact y.dual.cuspidal

namespace Seg

variable (s : Seg K)

@[simp] lemma twist_one : s.twist 1 = s :=
  ext s.toLetter.twist_one rfl

lemma twist_twist (χ η : LocalChar K) : (s.twist χ).twist η = s.twist (χ * η) :=
  ext (s.toLetter.twist_twist _ _) rfl

@[simp] lemma twist_normPow_real (r : ℝ) : s.twist (.normPow K r) = s.shift r :=
  ext (s.toLetter.twist_normPow_real r) rfl

variable [BasicTheory K]

lemma dual_dual : s.dual.dual = s :=
  ext s.toLetter.dual_dual rfl

lemma conjugate_conjugate : s.conjugate.conjugate = s :=
  ext s.toLetter.conjugate_conjugate rfl

lemma conjugate_dual : s.dual.conjugate = s.hermDual :=
  ext s.toLetter.conjugate_dual rfl

lemma dual_twist (χ : LocalChar K) : (s.twist χ).dual = s.dual.twist χ⁻¹ :=
  ext (s.toLetter.dual_twist _) rfl

end Seg

/-! ### Rank one -/

variable (χ η : LocalChar K)

lemma Irr.twist_ofChar : (ofChar χ).twist η = ofChar (χ * η) := by
  simp [eq_ofChar_iff]

lemma Irr.nu_ofChar (s : ℂ) : (ofChar χ).nu s = ofChar (χ * .normPow K s) :=
  twist_ofChar _ _

lemma Irr.dual_ofChar [BasicTheory K] : (ofChar χ).dual = ofChar χ⁻¹ := by
  simp [eq_ofChar_iff, central_dual]

lemma UPCusp.ofChar_central {x : UPCusp K} (h : x.rank = 1) :
    ofChar x.central (x.central_isUnitary x.unitary) = x :=
  ext (Irr.ofChar_central h)

lemma UPCusp.twist_ofChar (hχ : χ.IsUnitary) (hη : η.IsUnitary) :
    (ofChar χ hχ).twist η = ofChar (χ * η) (hχ.mul hη) := by
  apply ext
  rw [toIrr_twist _ hη, toIrr_ofChar, toIrr_ofChar, Irr.twist_ofChar]

lemma UPCusp.dual_ofChar [BasicTheory K] (h : χ.IsUnitary) :
    (ofChar χ h).dual = ofChar χ⁻¹ h.inv := by
  apply ext
  rw [toIrr_dual, toIrr_ofChar, toIrr_ofChar, Irr.dual_ofChar]

@[simp] lemma UPCusp.ofChar_one (h : (1 : LocalChar K).IsUnitary) :
    ofChar 1 h = triv K :=
  ext Irr.ofChar_one

namespace Letter

@[simp] lemma toIrr_ofChar : (ofChar χ).toIrr = .ofChar χ := by
  rw [toIrr, base_ofChar, exp_ofChar, UPCusp.toIrr_ofChar, Irr.nu_ofChar, LocalChar.unitaryPart,
    div_mul_cancel]

lemma ofChar_central {x : Letter K} (h : x.rank = 1) : ofChar x.toIrr.central = x := by
  apply toIrr_injective
  rw [toIrr_ofChar, Irr.ofChar_central (x := x.toIrr) h]

lemma ofChar_injective : Function.Injective (ofChar (K := K)) := by
  intro χ η h
  apply Irr.ofChar_injective
  rw [← toIrr_ofChar, ← toIrr_ofChar, h]

lemma twist_ofChar : (ofChar χ).twist η = ofChar (χ * η) := by
  apply toIrr_injective
  rw [toIrr_twist, toIrr_ofChar, toIrr_ofChar, Irr.twist_ofChar]

lemma dual_ofChar [BasicTheory K] : (ofChar χ).dual = ofChar χ⁻¹ := by
  apply toIrr_injective
  rw [toIrr_dual, toIrr_ofChar, toIrr_ofChar, Irr.dual_ofChar]

@[simp] lemma ofChar_one : ofChar 1 = (UPCusp.triv K).toLetter := by
  apply toIrr_injective
  simp

end Letter

lemma UPCusp.toLetter_ofChar (h : χ.IsUnitary) :
    (ofChar χ h).toLetter = .ofChar χ := by
  apply Letter.toIrr_injective
  rw [toIrr_toLetter, toIrr_ofChar, Letter.toIrr_ofChar]

end OAI.NumberTheory.Langlands.BZ
