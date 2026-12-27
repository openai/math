module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive
public import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.STConstant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge

/-!
# Crystalline periods on the circle

One-dimensional with the expected Frobenius for odd primes.
Zero at 2, as i cannot lie in the semistable period ring there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open Common Hodge

variable (p : Nat.Primes)

/-- Predicted root in odd characteristic (coefficient prime). -/
def root : ℚ := (ZMod.χ₄ p.val : ℚ) / p.val

lemma ε_ramified :
    ∃ g ∈ localInertia ℚ_[two], ε two g = -1 := by
  have h : (ratPlace two).inertia.map (cycMod ℚ 4) = ⊤ :=
    inertia_cycMod_prime_pow (ratPlace two) 2
  obtain ⟨_,⟨g,hg,rfl⟩, he⟩ : (-1 : (ZMod 4)ˣ) ∈ (ratPlace two).inertia.map (cycMod ℚ 4) := by
    rw [h]; trivial
  change cycMod ℚ 4 ((ratPlace two).loc g) = -1 at he
  refine ⟨g,hg,?_⟩
  change (gaussChar ((ratPlace two).loc g)).val = _
  rw [val_gaussChar, he]
  decide

lemma iota_unr_iff : iota p ∈ maxUnr p ↔ p.val ≠ 2 := by
  constructor
  · intro hi hp
    obtain rfl : p = two := Subtype.ext hp
    obtain ⟨g,hg,he⟩ := ε_ramified
    have h : g (iota two) = iota two := hi ⟨g,hg⟩
    rw [iota_gal, he, neg_one_smul] at h
    exact iota_ne_zero two (neg_eq_self.mp h)
  · rintro hp ⟨g,hg⟩
    change g (iota p) = _
    rw [iota_gal, ε_inertia p hp hg, one_smul]

abbrev Crys := Cris (base p) (Y.obj.localRep p).V
abbrev phi : Module.End ℚ_[p] (Crys p) := Cris.phi (base p) _

private def val (x : Crys p) := Periods.col p x.val ()

private lemma val_injective : Function.Injective (val p) :=
  fun _ _ h => D.ext ((Periods.col_injective ..) (funext fun | ⟨⟩ => h))

private lemma val_smul (a : ℚ_[p]) (x : Crys p) :
    val p (a • x) = algebraMap _ (BDR p) a * val p x :=
  Algebra.smul_def _ _

private lemma val_mem (x : Crys p) : val p x ∈ BDR.st p :=
  BDR.cris_le_st p (x.property.2 _)

private lemma val_phi (x : Crys p) :
    val p (phi p x) = BDR.phi (val p x) := rfl

private lemma val_shape (x : Crys p) :
    ∃ c : ℚ_[p], val p x * BDR.t p = iotaD p * algebraMap _ (BDR p) c := by
  let y : Y.dR p := ⟨x.val, D_DR _ _ _ x.property⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (show y ∈ Submodule.span ℚ_[p] {u p} by
    rw [(finrank_eq_one_iff_of_nonzero _ (u_ne_zero p)).mp (finrank_dR p)]
    trivial)
  refine ⟨-a,?_⟩
  change Periods.col p y.val () * _ = _
  rw [← ha, D.val_smul, LinearMap.map_smul_of_tower, col_u, Pi.smul_apply, Algebra.smul_def,
    mul_assoc, div_mul_cancel₀ _ (BDR.t_ne_zero p), map_neg]
  ring

lemma subsingleton_two (hp : p.val = 2) : Subsingleton (Crys p) := by
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  obtain ⟨c, hc⟩ := val_shape p x
  by_cases h : c = 0
  · apply val_injective p
    rw [h, map_zero, mul_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_right (BDR.t_ne_zero p)
  · have hm : iota p ∈ maxUnr p :=
      BDR.mem_maxUnr_of_st_fraction ((BDR.st p).algebraMap_mem c) ((map_ne_zero _).mpr h)
        (hc ▸ (BDR.st p).mul_mem (val_mem p x) (BDR.t_mem_st p))
    exact ((iota_unr_iff p).mp hm hp).elim

-- Odd-prime calculation follows the original calculation
-- for the Gaussian opening increment.
private lemma phi_unr {x : PadicAlgCl p} (hx : x ∈ maxUnr p) :
    BDR.phi (algebraMap _ (BDR p) x) =
      algebraMap _ (BDR p) (localFrob ℚ_[p] x) := by
  obtain ⟨K,y,rfl⟩ := exists_unr hx
  rw [← IsScalarTower.algebraMap_apply, BDR.phi_unr, ← K.algebraMap_sigma,
    ← IsScalarTower.algebraMap_apply]

private lemma phi_iotaD (hp : p.val ≠ 2) :
    BDR.phi (iotaD p) = ZMod.χ₄ p.val * iotaD p := by
  rw [iotaD, phi_unr p ((iota_unr_iff p).mpr hp), iota_gal, ε_localFrob p hp,
    map_zsmul, zsmul_eq_mul]

lemma phi_eq : phi p = (root p : ℚ_[p]) • 1 := by
  refine LinearMap.ext fun x => ?_
  by_cases hp : p.val = 2
  · exact (subsingleton_two p hp).allEq _ _
  apply val_injective p
  have hp₀ : (p.val : BDR p) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  apply mul_right_cancel₀ (mul_ne_zero hp₀ (BDR.t_ne_zero p))
  obtain ⟨c,hc⟩ := val_shape p x
  have hi : iotaD p ∈ BDR.st p :=
    BDR.cris_le_st p (BDR.crisPlus_le_cris p (BDR.maxUnr_crisPlus ((iota_unr_iff p).mpr hp)))
  conv_lhs => rw [val_phi, ← BDR.phi_t, ← BDR.phi_mul (val_mem p x) (BDR.t_mem_st p),
      hc, BDR.phi_mul hi ((BDR.st p).algebraMap_mem c), phi_iotaD p hp,
      BDR.phi_padic, mul_assoc, ← hc]
  rw [LinearMap.smul_apply, Module.End.one_apply, val_smul, map_ratCast, root,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  field_simp

lemma finrank_crys (hp : p.val ≠ 2) : Module.finrank ℚ_[p] (Crys p) = 1 := by
  refine ((MatRep.isCris_iff _).mp (Y_goodAt p hp).isCris).finrank_eq.trans ?_
  change Module.finrank ℚ_[p] (Unit → ℚ_[p]) = _
  simp

lemma trace (hp : p.val ≠ 2) (n : ℕ) :
    LinearMap.trace _ _ (phi p ^ n) = (root p : ℚ_[p]) ^ n := by
  rw [phi_eq, smul_pow, one_pow, map_smul, LinearMap.trace_one,
    finrank_crys p hp, Nat.cast_one, smul_eq_mul, mul_one]

lemma one_sub_phi : 1 - phi p = (euler p : ℚ_[p]) • 1 := by
  rw [phi_eq, show euler p = 1 - root p from rfl, Rat.cast_sub, Rat.cast_one, sub_smul, one_smul]

lemma det_one_sub_phi : LinearMap.det (1 - phi p) = (euler p : ℚ_[p]) := by
  rw [one_sub_phi, LinearMap.det_smul, map_one, mul_one]
  by_cases hp : p.val = 2
  · rw [show euler p = 1 from (Subtype.ext hp : p = two) ▸ euler_two, Rat.cast_one, one_pow]
  · rw [finrank_crys p hp, pow_one]

lemma noCrisFixed : NoCrisFixed (base p) (Y.obj.localRep p).V := by
  intro x hx
  have he : (euler p : ℚ_[p]) ≠ 0 := by exact_mod_cast (euler_pos p).ne'
  have hh : (1 - phi p) x = 0 := sub_eq_zero.mpr hx.symm
  rw [one_sub_phi, LinearMap.smul_apply, Module.End.one_apply] at hh
  exact (smul_eq_zero.mp hh).resolve_left he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
