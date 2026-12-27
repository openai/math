module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Boundary

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open Topology Filter

variable {p : Nat.Primes}

lemma ACris.residue_logTeich (x : TiltInt p)
    (h : ‖(TiltInt.sharp x).val - 1‖ ≤ ‖(p.val : Cp p)‖) :
    Principal x ∧
    BDR.residue (algebraMap _ _ (logTeich x)) = ulog p (TiltInt.sharp x).val := by
  have hx : Principal x := by
    rw [Principal, LocalInt.dvd_iff]
    change _ ≤ ‖(p.val : CpInt p).val‖
    rwa [SubringClass.coe_natCast]
  refine ⟨hx,?_⟩
  have hn := h.trans_lt (by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap']
    exact Padic.norm_p_lt_one)
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), BDR.residue_plus, ← θ_val]
  have hu := ulogDiff_tendsto (p := p) hn (f := fun n : ℕ => p.val^n)
    (l := atTop) (Eventually.of_forall fun _ => pow_ne_zero _ p.2.ne_zero)
    (by
      simp only [Nat.cast_pow]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
  simp only [ulogDiff, Algebra.smul_def, map_inv₀, map_natCast, map_pow, Nat.cast_pow,
    ← div_eq_inv_mul] at hu
  exact tendsto_nhds_unique (tendsto_θ_logTeich hx) hu

open ACris

private lemma numerator (x : TiltInt p) (h : IsLogUnit (TiltInt.sharp x).val) :
    ∃ b ∈ BDR.cris p, b ∈ BDR.plus p ∧
      BDR.phi b = (p.val : BDR p) * b ∧
      BDR.residue b = ulog p (TiltInt.sharp x).val ∧
      ∀ (g : Gp p) (a : ℤ_[p]), g • x = epsPow p a * x →
        g • b = a • BDR.t p + b := by
  obtain ⟨m,hm⟩ := ((h.factorial p).eventually (Metric.ball_mem_nhds 1
    (norm_pos_iff.mpr (Nat.cast_ne_zero (R := Cp p) |>.mpr p.2.ne_zero)))).exists
  let n := m.factorial
  have hn : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  obtain ⟨hp,r⟩ := residue_logTeich (x^n) (by
    rw [map_pow]
    rw [← dist_eq_norm]
    exact le_of_lt hm)
  refine ⟨(n : ℚ_[p])⁻¹ • algebraMap _ _ (logTeich (x^n)),
    (BDR.cris p).smul_mem (BDR.acris_cris p (ACris.mem p _)) _,
    ?_, ?_, ?_, ?_⟩
  · exact ((BDR.plus p).restrictScalars ℚ_[p]).smul_mem (BDR.acris_plus p (ACris.mem p _)) _
  · rw [map_smul, ← ACris.algebraMap_phi, ACris.phi_logTeich hp, map_mul, map_natCast,
      mul_smul_comm]
  · rw [LinearMap.map_smul_of_tower, r, map_pow, SubmonoidClass.coe_pow, ulog_pow _ h,
      ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ hn]
  · intro g a ha
    rw [smul_comm g, ← algebraMap.smul', smul_logTeich _ hp, smul_pow', ha, mul_pow,
      logTeich_mul ((principal_epsPow p a).pow _) hp,
      logTeich_pow (principal_epsPow p a), logTeich_epsPow, map_add, map_mul, algebraMap.smul,
      algebraMap_t, map_natCast, smul_add]
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ hn]

variable (K : Base p)
open Periods

lemma hasLog_tate (z : GalAbs K → ℚ_[p]) (a : K) (b : BDR p)
    (h : b ∈ BDR.be p) (hp : b + algebraMap _ _ a * BDR.t p ^ (-1 : ℤ) ∈ BDR.fil p 0)
    (hg : ∀ g, tateChar K p ℚ_[p] 1 g • K.iota g • b - b = algebraMap _ _ (z g)) :
    HasLog K (tateQ K p 1) z (Tangent.mk K _ ((DR.tate K 1).symm a)) := by
  let u := b • Periods.pure p ℚ_[p] 1
  have e : u LinearMap.id = b := by
    unfold u
    rw [Periods.smul_apply, pure_apply, LinearMap.id_apply, map_one,
      smul_eq_mul, mul_one]
  refine ⟨u, ⟨fun l => ?_, fun g => ext_line ?_⟩, ext_line ?_, _, rfl, ?_⟩
  · rw [apply_line, e]
    exact (BDR.cris p).smul_mem h.1 _
  · rw [Periods.sub_apply, gal_tate, e, pure_apply, LinearMap.id_apply, hg]
  · change BDR.phi (u _) = _
    rw [e, h.2]
  · rwa [fil_line, Periods.add_apply, e, DR.tate, D.val_tate_symm]

lemma hasLog_tilt (x : TiltInt p) (a : K) (ha : IsLogUnit a)
    (e : (TiltInt.sharp x).val = algebraMap _ _ a)
    (z : GalAbs K → ℤ_[p])
    (hz : ∀ g, K.iota g • x = epsPow p (z g) * x) :
    HasLog K (tateQ K p 1) (fun g => (z g : ℚ_[p]))
      (Tangent.mk K _ ((DR.tate K 1).symm (-ulog p a))) := by
  let f := IsScalarTower.toAlgHom ℚ_[p] K (Cp p)
  have hf : Continuous f := continuous_algebraMap ..
  obtain ⟨b,hb,hbp,hφ,r,hg⟩ := numerator x (e ▸ isLogUnit_map p f hf ha)
  apply hasLog_tate _ _ _ (b * BDR.t p ^ (-1 : ℤ))
  · refine ⟨(BDR.cris p).mul_mem hb (BDR.t_power_cris p _), ?_⟩
    rw [BDR.phi_mul (BDR.cris_le_st p hb) (BDR.cris_le_st p (BDR.t_power_cris p _)),
      BDR.phi_t_zpow, hφ, Algebra.smul_def, map_zpow₀, map_natCast,
      mul_mul_mul_comm, zpow_neg _ 1, zpow_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero), one_mul]
  · rw [← add_mul, map_neg, ← sub_eq_add_neg, BDR.mul_t_mem_fil_iff, sub_neg_eq_add, zero_add]
    apply (BDR.residue_eq_zero_iff ?_).mp
    · rw [map_sub, Embedded.residue_algebraMap, r, e]
      exact sub_eq_zero.mpr (map_ulog p f hf ha).symm
    · refine (BDR.plus p).sub_mem hbp ((BDR.mem_fil_zero _).mp ?_)
      exact (Embedded.algebraMap_mem_fil_iff ..).mpr (Or.inl le_rfl)
  · intro g
    rw [smul_mul', BDR.iota_smul_t, mul_smul_comm, smul_smul, ← tateChar_add, add_neg_cancel,
      tateChar_zero, one_smul, hg _ _ (hz g), add_mul, add_sub_cancel_right, smul_mul_assoc,
      zpow_neg, zpow_one, mul_inv_cancel₀ (BDR.t_ne_zero _), Algebra.smul_def, mul_one,
      IsScalarTower.algebraMap_apply _ ℚ_[p]]
    rfl

lemma hasLog_path (a : K) (ha : ‖a‖ = 1) (x : ℕ → AlgebraicClosure K)
    (e : x 0 = algebraMap _ _ a) (hx : ∀ n, x (n+1) ^ p.val = x n)
    (z : GalAbs K → ℤ_[p])
    (hz : ∀ g n, g (x n) = K.clos.symm (zetaPow p n (z g)) * x n) :
    HasLog K (tateQ K p 1) (fun g => (z g : ℚ_[p]))
      (Tangent.mk K _ ((DR.tate K 1).symm (-ulog p a))) := by
  obtain ⟨y,hy⟩ := Tilt.exists_coord (p := p)
    (fun n => algebraMap _ _ (K.clos (x n))) (fun n => by rw [← map_pow, ← map_pow, hx])
  have eq : Tilt.sharp y = algebraMap _ _ a := by
    rw [Tilt.sharp, hy, e, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have h : ‖y‖ ≤ 1 := by rw [← Tilt.norm_sharp, eq, norm_algebraMap', ha]
  refine hasLog_tilt K ⟨y,h⟩ _ (isLogUnit_of_norm_one ha) eq _ (fun g =>
    Subtype.ext (Tilt.ext fun n => ?_))
  change Tilt.coord n (K.iota g • y) = Tilt.coord n ((epsPow p (z g)).val * y)
  rw [Tilt.coord_smul, map_mul, hy, Cp.smul_algebraMap, K.iota_apply, hz, map_mul,
    AlgEquiv.apply_symm_apply, map_mul, epsPow_coord]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
