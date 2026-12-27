module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Frequency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Residue fields

Equivariant algebra over `k0 p` on the tilt, and over its Witt vectors on A_inf.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open IsLocalRing
open scoped LocalNorm

variable {p : Nat.Primes}

/-! ## The field `k0` -/

instance : CharP (k0 p) p := charP_localRes _ _

instance : MulSemiringAction (Gp p) (k0 p) := inferInstance

namespace k0

instance [Algebra (ZMod p) (k0 p)] : Algebra.IsAlgebraic (ZMod p) (k0 p) := by
  have := charP_localRes ℚ_[p] (p : ℕ)
  let := ZMod.algebra (LocalRes ℚ_[p]) p
  have : IsScalarTower (ZMod p) (LocalRes ℚ_[p]) (k0 p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.trans _ (LocalRes ℚ_[p]) _

instance [Algebra (ZMod p) (k0 p)] : IsAlgClosure (ZMod p) (k0 p) :=
  ⟨inferInstance, inferInstance⟩

lemma periodic (x : k0 p) : ∃ n : ℕ, 0 < n ∧ x ^ ((p : ℕ) ^ n) = x := by
  let := ZMod.algebra (k0 p) p
  let E := IntermediateField.adjoin (ZMod p) ({x} : Set (k0 p))
  have : Module.Finite (ZMod p) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite E
  obtain ⟨n,-,h⟩ := FiniteField.card E p
  refine ⟨n, n.2, ?_⟩
  rw [← h]
  exact congrArg Subtype.val
    (FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) _⟩ : E))

lemma smul_localFrob (x : k0 p) : localFrob ℚ_[p] • x = x ^ (p : ℕ) := by
  simpa [card_localRes_padic] using
    (isLocalArithFrob_iff_residue ℚ_[p] _).mp (localFrob_spec _) x

lemma smul_eq (g : Gp p) (n : ℤ) (h : localDegreeMap ℚ_[p] g = ZHat.gen ^ n)
    (x : k0 p) : g • x = (frobeniusEquiv (k0 p) p ^ n) x := by
  let f : Gp p →* (k0 p ≃+* k0 p) := MulSemiringAction.toRingEquiv _ _
  have hf : f (localFrob ℚ_[p]) = frobeniusEquiv _ p := DFunLike.ext _ _ smul_localFrob
  rw [← hf, ← map_zpow]
  have h₁ : g / localFrob ℚ_[p] ^ n ∈ localInertia ℚ_[p] :=
    localDegreeMap_eq_one_iff.mp (by rw [map_div, map_zpow, localDegreeMap_frob, h, div_self'])
  rw [← ker_residueGal, MonoidHom.mem_ker, map_div, div_eq_one] at h₁
  exact DFunLike.congr_fun h₁ x

lemma invariant (x : k0 p) (h : ∀ g : Gp p, g • x = x) : ∃ n : ℕ, x = n := by
  have hx : x ^ (p : ℕ) = x := by rw [← smul_localFrob, h]
  rw [← Subfield.mem_bot_iff_pow_eq_self, ← ZMod.fieldRange_castHom_eq_bot p] at hx
  obtain ⟨x,rfl⟩ := hx
  exact ⟨x.val, ZMod.cast_eq_val _⟩

end k0

/-! ## Residue maps -/

namespace CpInt

open scoped LocalIntAlgebra

lemma exists_residue (x : CpInt p) :
    ∃ y : LocalInt (PadicAlgCl p), residue _ (algebraMap _ (CpInt p) y) = residue _ x := by
  obtain ⟨a, ha⟩ := (Cp.denseRange p).exists_dist_lt x.val one_pos
  rw [dist_comm, dist_eq_norm] at ha
  have h := IsUltrametricDist.norm_add_le_max
    (algebraMap _ (Cp p) a - x.val) x.val
  rw [sub_add_cancel, norm_algebraMap'] at h
  exact ⟨⟨a, h.trans (max_le ha.le x.property)⟩, LocalInt.residue_eq.mpr ha⟩

def residueEquiv : LocalRes (Cp p) ≃+* k0 p :=
  (RingEquiv.ofBijective (algebraMap _ _) (by
    refine ⟨(algebraMap (k0 p) (LocalRes (Cp p))).injective, fun z => ?_⟩
    obtain ⟨x,rfl⟩ := residue_surjective z
    obtain ⟨y,hy⟩ := exists_residue x
    exact ⟨residue _ y, hy⟩)).symm

def res : CpInt p →+* k0 p := (residueEquiv (p := p)).toRingHom.comp (residue _)

lemma res_algebraMap (x : LocalInt (PadicAlgCl p)) :
    res (algebraMap _ (CpInt p) x) = residue _ x :=
  residueEquiv.apply_symm_apply (residue _ x)

lemma res_eq {x y : CpInt p} : res x = res y ↔ ‖x - y‖ < 1 :=
  (residueEquiv.injective.eq_iff).trans LocalInt.residue_eq

lemma res_surjective : Function.Surjective (res (p := p)) :=
  residueEquiv.surjective.comp residue_surjective

lemma res_smul (g : Gp p) (x : CpInt p) : res (g • x) = g • res x := by
  obtain ⟨y,hy⟩ := exists_residue x
  have h : ∀ z : LocalInt (PadicAlgCl p),
      res (g • algebraMap _ (CpInt p) z) = g • res (algebraMap _ (CpInt p) z) := by
    intro z
    rw [show g • algebraMap _ (CpInt p) z = algebraMap _ (CpInt p) (g • z) from
          Subtype.ext (Cp.smul_algebraMap g z), res_algebraMap, res_algebraMap]
    rfl
  change residueEquiv (g • residue _ x) = g • residueEquiv (residue _ x)
  rw [← hy]
  exact h _

lemma residue_invariant (x : CpInt p) (h : ∀ g : Gp p, ‖g • x - x‖ < 1) :
    ∃ n : ℕ, ‖x - n‖ < 1 := by
  obtain ⟨n,hn⟩ := k0.invariant (res x) fun g =>
    (res_smul g x).symm.trans (res_eq.mpr (h g))
  exact ⟨n, res_eq.mp (hn.trans (map_natCast _ _).symm)⟩

end CpInt

namespace TiltInt

def res : TiltInt p →+* k0 p where
  toFun x := CpInt.res (sharp x)
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by simp
  map_add' x y := by
    have h := map_dvd CpInt.res (sharp_add_mod x y)
    rwa [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero, map_add CpInt.res] at h

lemma res_def (x : TiltInt p) : res x = CpInt.res (sharp x) := rfl

lemma res_eq_zero {x : TiltInt p} : res x = 0 ↔ ‖x‖ < 1 := by
  rw [← map_zero res, res_def, res_def, CpInt.res_eq, map_zero, sub_zero]
  change ‖Tilt.sharp x.val‖ < 1 ↔ _
  rw [Tilt.norm_sharp]
  rfl

lemma res_eq {x y : TiltInt p} : res x = res y ↔ ‖x - y‖ < 1 := by
  rw [← res_eq_zero, map_sub, sub_eq_zero]

lemma res_smul (g : Gp p) (x : TiltInt p) : res (g • x) = g • res x := by
  rw [res_def, res_def, sharp_smul, CpInt.res_smul]

lemma exists_section : ∃ f : k0 p →+* TiltInt p, ∀ x, res (f x) = x := by
  let := ZMod.algebra (k0 p) p
  let := ZMod.algebra (Tilt p) p
  let f : k0 p →ₐ[ZMod p] Tilt p := IsAlgClosed.lift
  let g : k0 p →+* TiltInt p := f.toRingHom.codRestrict _ (fun x => by
    change ‖f x‖ ≤ 1
    obtain ⟨n,hn,hx⟩ := k0.periodic x
    by_contra! h
    have := lt_self_pow₀ h (one_lt_pow₀ p.2.one_lt hn.ne')
    rw [← norm_pow, ← map_pow, hx] at this
    exact (lt_irrefl _ this))
  let e : k0 p →ₐ[ZMod p] k0 p :=
    { (res.comp g) with
      commutes' := RingHom.congr_fun
        (Subsingleton.elim ((res.comp g).comp (algebraMap _ _)) _) }
  let e' := AlgEquiv.ofBijective e (Algebra.IsAlgebraic.algHom_bijective e)
  exact ⟨g.comp e'.symm.toRingEquiv.toRingHom, e'.apply_symm_apply⟩

instance : Algebra (k0 p) (TiltInt p) := exists_section.choose.toAlgebra

instance : Algebra (k0 p) (Tilt p) :=
  ((algebraMap (TiltInt p) (Tilt p)).comp (algebraMap _ _)).toAlgebra

instance : IsScalarTower (k0 p) (TiltInt p) (Tilt p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma res_algebraMap (x : k0 p) : res (algebraMap _ (TiltInt p) x) = x :=
  exists_section.choose_spec _

lemma algebraMap_res {x : TiltInt p} {n : ℕ} (hn : 0 < n)
    (hx : x ^ ((p : ℕ) ^ n) = x) : algebraMap _ _ (res x) = x := by
  by_contra h
  have := pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    (res_eq.mp (res_algebraMap (res x))) (one_lt_pow₀ p.2.one_lt hn.ne')
  rw [← norm_pow, pow_one, sub_pow_char_pow, ← map_pow, ← map_pow, hx] at this
  exact (lt_irrefl _ this)

lemma smul_algebraMap (g : Gp p) (x : k0 p) :
    g • algebraMap _ (TiltInt p) x = algebraMap _ _ (g • x) := by
  obtain ⟨n,hn,hx⟩ := k0.periodic x
  have h : (g • algebraMap _ (TiltInt p) x) ^ ((p : ℕ) ^ n)
      = g • algebraMap _ (TiltInt p) x := by rw [← smul_pow', ← map_pow, hx]
  simpa only [res_smul, res_algebraMap] using (algebraMap_res hn h).symm

end TiltInt

/-! ## Witt vectors -/

abbrev Wk0 (p : Nat.Primes) := WittVector p (k0 p)

instance : MulSemiringAction (Gp p) (Wk0 p) where
  smul g x := WittVector.map (MulSemiringAction.toRingHom _ _ g) x
  one_smul _ := WittVector.ext fun _ => one_smul _ _
  mul_smul _ _ _ := WittVector.ext fun _ => mul_smul _ _ _
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _
  smul_mul _ _ _ := map_mul _ _ _

lemma Wk0.smul_coeff (g : Gp p) (x : Wk0 p) (n : ℕ) :
    (g • x).coeff n = g • x.coeff n := rfl

namespace AInf

instance : Algebra (Wk0 p) (AInf p) :=
  (toWitt.symm.toRingHom.comp (WittVector.map (algebraMap (k0 p) (TiltInt p)))).toAlgebra

lemma toWitt_wk0 (x : Wk0 p) :
    toWitt (algebraMap _ (AInf p) x) =
      WittVector.map (algebraMap (k0 p) (TiltInt p)) x :=
  toWitt.apply_symm_apply _

instance : FaithfulSMul (Wk0 p) (AInf p) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (toWitt.symm.injective.comp
      (WittVector.map_injective _ (algebraMap (k0 p) (TiltInt p)).injective))

lemma smul_wk0 (g : Gp p) (x : Wk0 p) :
    g • algebraMap _ (AInf p) x = algebraMap _ _ (g • x) := by
  apply toWitt.injective
  rw [toWitt_smul, toWitt_wk0, toWitt_wk0]
  exact WittVector.ext fun _ => TiltInt.smul_algebraMap g _

lemma teich_wk0 (x : k0 p) :
    teich (algebraMap _ _ x) = algebraMap (Wk0 p) (AInf p) (WittVector.teichmuller p x) := by
  apply toWitt.injective
  rw [toWitt_teich, toWitt_wk0, WittVector.map_teichmuller]

lemma red_wk0 (x : Wk0 p) :
    red (algebraMap _ (AInf p) x) = algebraMap _ _ (x.coeff 0) := by
  rw [← constantCoeff_toWitt, toWitt_wk0]
  rfl

lemma phi_wk0 (x : Wk0 p) :
    phi (algebraMap _ (AInf p) x) =
      algebraMap _ _ (WittVector.frobeniusEquiv p _ x) := by
  apply toWitt.injective
  rw [toWitt_phi, toWitt_wk0, toWitt_wk0, WittVector.frobeniusEquiv_apply,
    WittVector.frobeniusEquiv_apply]
  ext n
  rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.coeff_frobenius_charP, map_pow]

lemma phi_zpow_wk0 (n : ℤ) (x : Wk0 p) :
    (phi ^ n) (algebraMap _ (AInf p) x) =
      algebraMap _ _ ((WittVector.frobeniusEquiv p _ ^ n) x) :=
  (ringAut_intertwine _ phi (algebraMap _ _) (fun x => (phi_wk0 x).symm) n x).symm

end AInf

lemma TiltInt.phi_zpow_k0 (n : ℤ) (x : k0 p) :
    (phi ^ n) (algebraMap _ (TiltInt p) x) =
      algebraMap _ _ ((frobeniusEquiv _ p ^ n) x) :=
  (ringAut_intertwine _ phi (algebraMap _ _) (fun x => map_pow _ x _) n x).symm

lemma Wk0.phi_zpow_coeff (n : ℤ) (x : Wk0 p) (i : ℕ) :
    ((WittVector.frobeniusEquiv p _ ^ n) x).coeff i =
      (frobeniusEquiv _ p ^ n) (x.coeff i) :=
  ringAut_intertwine _ _ (fun y => y.coeff i)
    (fun y => by rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP]; rfl) n x

lemma Wk0.smul_eq (g : Gp p) (n : ℤ) (h : localDegreeMap ℚ_[p] g = ZHat.gen ^ n)
    (x : Wk0 p) : g • x = (WittVector.frobeniusEquiv p _ ^ n) x := by
  exact WittVector.ext fun i => by rw [smul_coeff, phi_zpow_coeff, k0.smul_eq g n h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
