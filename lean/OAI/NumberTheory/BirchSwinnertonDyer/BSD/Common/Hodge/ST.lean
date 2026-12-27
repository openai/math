module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.TateGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerGm

/-!
# Semistable primitive of a cyclotomic cocycle

Auxiliary background. The Kummer reduction and computation by a
Teichmüller logarithm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes)

private theorem zetaTate_exists :
    ∃ e : ℤ_[p] ≃ₗ[ℤ_[p]] Tate p (Additive (CpInt p)ˣ),
      ∀ a n, ((e a n).toMul.val : Cp p) = algebraMap _ (Cp p) (zetaPow p n a) := by
  let Z (n : ℕ) := algebraMap _ (Cp p) (zeta p n)
  have hz n : IsPrimitiveRoot (Z n) (p.val ^ n) :=
    (zeta_primitive p n).map_of_injective (algebraMap (PadicAlgCl p) (Cp p)).injective
  have hex n : ∃ x : Additive (CpInt p)ˣ, (x.toMul.val : Cp p) = Z n := by
    have hn : ‖Z n‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne (p.val^n))).mp (by
        rw [← norm_pow,(hz n).pow_eq_one,norm_one,one_pow])
    have h : IsUnit (⟨Z n, hn.le⟩ : CpInt p) := LocalInt.isUnit_iff.mpr hn
    exact ⟨.ofMul h.unit, rfl⟩
  choose x hx using hex
  let v : Tate p (Additive (CpInt p)ˣ) := ⟨x, by
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    rw [hx]
    simp [Z], fun n => by
      refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
      change ((x _).toMul.val : Cp p) ^ p.val = _
      rw [hx,hx]
      simp only [Z, ← map_pow, zeta_succ_pow]⟩
  let f := LinearMap.toSpanSingleton ℤ_[p] _ v
  have hv : v ≠ 0 := by
    intro h
    apply (hz 1).ne_one (by simpa using p.prop.one_lt)
    rw [← hx]
    change ((v 1).toMul.val : Cp p) = _
    rw [h]
    rfl
  have surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    refine Tate.top_of_apply_one _ (Submodule.fg_range _) fun y => ?_
    have hy : ((y 1).toMul.val : Cp p) ^ (p.val ^ 1) = 1 := by
      exact congrArg (fun z => (z.toMul.val : Cp p)) (y.pow_smul 1)
    obtain ⟨n,-,e⟩ := (hz 1).eq_pow_of_pow_eq_one hy
    refine ⟨n • v, ⟨n, Nat.cast_smul_eq_nsmul _ _ _⟩, ?_⟩
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    rw [← hx] at e
    exact e
  refine ⟨.ofBijective f ⟨smul_left_injective _ hv, surj⟩, fun a n => ?_⟩
  change (((a • v) n).toMul.val : Cp p) = _
  rw [zetaPow, Tate.smul_apply, map_pow]
  exact congrArg (· ^ (PadicInt.toZModPow n a).val) (hx n)

@[no_expose] def zetaTate : ℤ_[p] ≃ₗ[ℤ_[p]] Tate p (Additive (CpInt p)ˣ) :=
  (zetaTate_exists p).choose

theorem coe_zetaTate (a : ℤ_[p]) (n : ℕ) :
    ((zetaTate p a n).toMul.val : Cp p) =
      algebraMap _ (Cp p) (zetaPow p n a) :=
  (zetaTate_exists p).choose_spec a n

variable {p} (K : Base p)

private lemma norm_p : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

private lemma exists_small {x : K} (hx : x ≠ 0) :
    ∃ (d e : ℤ), d ≠ 0 ∧ ‖x ^ d * (p : K) ^ e - 1‖ ≤ ‖(p : K)‖ := by
  let P := ‖(p : K)‖
  have hp : (p : K) ≠ 0 := NeZero.ne _
  have hpos : 0 < P := norm_pos_iff.mpr hp
  have hex (n : ℕ) : ∃ i : ℤ, ‖x ^ (n:ℤ) * (p : K) ^ i‖ ∈ Set.Icc 1 P⁻¹ := by
    obtain ⟨i,h,h'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr (zpow_ne_zero (n:ℤ) hx))
      ((one_lt_inv₀ hpos).mpr (norm_p K))
    refine ⟨i,?_⟩
    rw [norm_mul, norm_zpow (p : K)]
    rw [zpow_add₀ (inv_ne_zero hpos.ne'), zpow_one] at h'
    rw [inv_zpow] at h h'
    exact ⟨(inv_le_iff_one_le_mul₀ (zpow_pos hpos i)).mp h,
      (le_inv_mul_iff₀' (zpow_pos hpos i)).mp h'.le⟩
  choose i hi using hex
  let u (n : ℕ) := x ^ (n:ℤ) * (p : K) ^ (i n)
  have hu (n : ℕ) : u n ∈ Metric.closedBall 0 P⁻¹ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hi n).2
  obtain ⟨_,_,f,hf,hf'⟩ := (isCompact_closedBall ..).tendsto_subseq hu
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hf'.cauchySeq P hpos
  refine ⟨(f (n+1) : ℤ) - f n, i (f (n+1)) - i (f n),
    sub_ne_zero.mpr (by exact_mod_cast (hf n.lt_succ_self).ne'), ?_⟩
  rw [zpow_sub₀ hx, zpow_sub₀ hp, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ ≤ P
  have hpos' : 0 < ‖u (f n)‖ := one_pos.trans_le (hi _).1
  rw [div_sub_one (norm_pos_iff.mp hpos'), norm_div, div_le_iff₀ hpos', ← dist_eq_norm]
  exact (hn (n+1) n.le_succ n le_rfl).le.trans (le_mul_of_one_le_right hpos.le (hi _).1)


private def primitives : Submodule ℚ_[p] (GalAbs K → ℚ_[p]) where
  carrier := { c | ∃ b ∈ BDR.st p, ∀ g, K.iota g • b = b + c g • BDR.t p }
  zero_mem' := ⟨0,(BDR.st p).zero_mem,by simp⟩
  add_mem' := fun ⟨x,h,e⟩ ⟨y,h',e'⟩ =>
    ⟨x+y,(BDR.st p).add_mem h h', fun g => by
      rw [smul_add,e,e',Pi.add_apply,add_smul,add_add_add_comm]⟩
  smul_mem' := fun a _ ⟨x,h,e⟩ =>
    ⟨a • x,(BDR.st p).smul_mem h a, fun g => by
      rw [smul_comm,e,smul_add,Pi.smul_apply,smul_assoc]⟩

private lemma principal_mem (x : TiltInt p) (hx : ACris.Principal x)
    (c : GalAbs K → ℤ_[p]) (e : ∀ g, K.iota g • x = x * epsPow p (c g)) :
    (fun g => algebraMap ℤ_[p] ℚ_[p] (c g)) ∈ primitives K := by
  refine ⟨algebraMap _ _ (ACris.logTeich x), (BDR.mem_st_iff p _).mpr ?_, fun g => ?_⟩
  · exact ⟨algebraMap _ _ _,(IsScalarTower.algebraMap_apply _ _ _ _).symm⟩
  · rw [← algebraMap.smul', ACris.smul_logTeich _ hx, e,
      ACris.logTeich_mul hx (ACris.principal_epsPow ..), ACris.logTeich_epsPow, map_add,
      algebraMap.smul, ACris.algebraMap_t, algebraMap_smul]

private lemma epsPow_zpow (a : ℤ_[p]) (n : ℤ) :
    (epsPow p a).val ^ n = (epsPow p (n • a)).val := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp, zpow_natCast,pow_succ,
      ← zpow_natCast, ih, Int.natCast_add,Nat.cast_one,add_smul,one_smul,epsPow_add]
    rfl
  | pred n ih =>
    have h : (epsPow p a).val ≠ 0 := by
      have h := sharp_epsPow p a
      intro h0
      rw [show epsPow p a = 0 from Subtype.ext h0,map_zero] at h
      exact zero_ne_one h
    apply mul_right_cancel₀ h
    rw [← zpow_add_one₀ h, sub_add_cancel,ih]
    nth_rw 1 [← sub_add_cancel (-(n:ℤ)) 1]
    rw [add_smul,one_smul,epsPow_add]
    rfl

private lemma tilt_mem (x : Tilt p) (a : K) (ha : a ≠ 0)
    (h : Tilt.sharp x = algebraMap _ (Cp p) a)
    (c : GalAbs K → ℤ_[p]) (hgal : ∀ g, K.iota g • x = x * (epsPow p (c g)).val) :
    (fun g => algebraMap ℤ_[p] ℚ_[p] (c g)) ∈ primitives K := by
  obtain ⟨d,e,hd,he⟩ := exists_small K ha
  let y := x ^ d * (pFlat p).val ^ e
  have hy : ‖Tilt.sharp y - 1‖ ≤ ‖(p : Cp p)‖ := by
    have hp : Tilt.sharp (pFlat p).val = p :=
      congrArg Subtype.val (sharp_pFlat p)
    rw [← norm_algebraMap' (Cp p) (_ - _), ← norm_algebraMap' (Cp p) (p : K),
      map_sub,map_one,map_mul,map_zpow₀,map_zpow₀,map_natCast] at he
    simpa only [y, map_mul,map_zpow₀,h,hp] using he
  let z : TiltInt p := ⟨y, by
    change ‖y‖ ≤ 1
    rw [← Tilt.norm_sharp, ← sub_add_cancel (Tilt.sharp y) 1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hy.trans ?_) (norm_one.le))
    rw [← map_natCast (algebraMap K (Cp p)), norm_algebraMap']
    exact (norm_p K).le⟩
  let k (g) := kappa p (K.iota g)
  let r := algebraMap ℤ_[p] ℚ_[p]
  have hk : (r ∘ k) ∈ primitives K :=
    ⟨BDR.lambda p, BDR.lambda_mem_st p, fun g => by
      simp only [Function.comp_apply, r, k, algebraMap_smul, BDR.smul_lambda]⟩
  have hz : ACris.Principal z := LocalInt.dvd_iff.mpr hy
  have hm := principal_mem K z hz (fun g => d • c g + e • k g) (fun g => by
    apply Subtype.ext
    have hp : K.iota g • (pFlat p).val = (pFlat p).val * (epsPow p (k g)).val :=
      congrArg Subtype.val (smul_pFlat p (K.iota g))
    change K.iota g • y = y * (epsPow p _).val
    unfold y
    have hz' (x : Tilt p) (n : ℤ) : K.iota g • x ^ n = (K.iota g • x) ^ n :=
      map_zpow₀ (MulSemiringAction.toRingHom _ _ (K.iota g)) _ _
    rw [smul_mul', hz', hz', hgal,hp,mul_zpow,mul_zpow,
      epsPow_zpow,epsPow_zpow,epsPow_add,mul_mul_mul_comm]
    rfl)
  simp only [map_add,map_zsmul] at hm
  change d • (r ∘ c) + e • (r ∘ k) ∈ _ at hm
  have hd' : (d : ℚ_[p]) ≠ 0 := by exact_mod_cast hd
  apply ((primitives K).smul_mem_iff hd').mp
  have hsub := (primitives K).sub_mem hm (zsmul_mem hk e)
  rwa [add_sub_cancel_right, ← Int.cast_smul_eq_zsmul ℚ_[p]] at hsub

lemma Base.iota_cyc (g : GalAbs K) : cyc ℚ_[p] p (K.iota g) = cyc K p g :=
  cyc_restrict p _ _ K.clos.toRingEquiv.toRingHom (K.iota_apply g)

open GS GS.Gm
open scoped BSD.ModuleTop TensorProduct

lemma gm_rho (g : GalAbs K) (x : (Gm K).Vp p) :
    (Gm K).ρV p g x = chiQp p (K.iota g) • x := by
  rw [ρV_cyc,chiQp_apply,K.iota_cyc]

private lemma exists_gen :
    ∃ t : (Gm K).Tp p, t 1 ≠ 0 ∧
      ∀ a : ℤ_[p], ∀ n, K.clos (unit ((a • t) n)).val = zetaPow p n a := by
  have hex n : ∃ y : (Gm K).pts (AlgebraicClosure K),
      K.clos (unit y).val = zeta p n := by
    have h : K.clos.symm (zeta p n) ≠ 0 :=
      (map_ne_zero _).mpr ((zeta_primitive p n).isUnit (NeZero.ne _)).ne_zero
    exact ⟨unit.symm (.mk0 _ h), K.clos.apply_symm_apply _⟩
  choose y hy using hex
  let t : (Gm K).Tp p := ⟨y, by
    apply ext_val
    apply K.clos.injective
    simp [hy], fun n => by
      apply ext_val
      apply K.clos.injective
      simp [hy,zeta_succ_pow]⟩
  refine ⟨t, fun h => ?_, fun a n => ?_⟩
  · apply (zeta_primitive p 1).ne_one (by simpa using p.prop.one_lt)
    change y 1 = _ at h
    simp [← hy,h]
  · rw [Tate.smul_apply,zetaPow]
    simp [show t n = y n from rfl,hy]

private lemma vp_mem (t : (Gm K).Tp p) (ht : t 1 ≠ 0)
    (ht' : ∀ a : ℤ_[p], ∀ n, K.clos (unit ((a • t) n)).val = zetaPow p n a)
    (z : ((Gm K).VpRep p).Z1) :
    (fun g => (genV ht).symm (z g)) ∈ primitives K := by
  refine Gm.induction_vp p (fun z => (fun g => (genV ht).symm (z g)) ∈ primitives K) ?_ ?_ ?_ z
  · rintro a v ⟨s,h0,hstep,hg⟩
    let c (g) := (genT ht).symm (v g)
    have hc g : c g • t = v g := (genT ht).apply_symm_apply _
    let w := ((Gm K).TpRep p).vpZ1 v
    have hw g : (genV ht).symm (w g) = algebraMap ℤ_[p] ℚ_[p] (c g) := by
      apply (genV ht).injective
      rw [LinearEquiv.apply_symm_apply, genV_apply]
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v g = _
      rw [← hc, TensorProduct.tmul_smul,TensorProduct.smul_tmul', Algebra.smul_def,mul_one]
    change (fun g => (genV ht).symm (w g)) ∈ _
    simp only [hw]
    let j := algebraMap (PadicAlgCl p) (Cp p)
    obtain ⟨x,hx⟩ := Tilt.exists_coord (fun n => j (K.clos (unit (s n)).val)) (fun n => by
      rw [← hstep n]
      simp)
    refine tilt_mem K x (unit a).val (unit a).ne_zero ?_ c ?_
    · rw [Tilt.sharp,hx,h0,IsScalarTower.algebraMap_apply K (PadicAlgCl p)]
      exact congrArg j (K.clos.commutes _)
    · intro g
      refine Tilt.ext fun n => ?_
      rw [Tilt.coord_smul,map_mul,epsPow_coord,hx,← ht',hc]
      dsimp only [j]
      rw [← map_mul,← map_mul, Cp.smul_algebraMap,K.iota_apply]
      rw [← Units.val_mul,← unit_add, hg, add_sub_cancel]
      rfl
  · intro z w hz hw
    simp only [CRep.Z1.add_apply,map_add]
    exact (primitives K).add_mem hz hw
  · intro a z hz
    simp only [CRep.Z1.smul_apply,map_smul]
    exact (primitives K).smul_mem a hz

/-- Every continuous cocycle with values in the cyclotomic character
becomes a coboundary over `B_st`. -/
theorem chi_primitive (c : GalAbs K → ℚ_[p]) (hc : Continuous c)
    (hm : ∀ g h, c (g*h) = c g + chiQp p (K.iota g) * c h) :
    ∃ b ∈ BDR.st p, ∀ g, chiQp p (K.iota g) • (K.iota g • b) - b =
      algebraMap _ _ (c g) := by
  obtain ⟨t,ht,ht'⟩ := exists_gen K
  let z : ((Gm K).VpRep p).Z1 := CRep.Z1.mk (fun g => genV ht (c g))
    ((genV ht).toLinearMap.continuous_of_finiteDimensional.comp hc)
    (fun g h => by
      change _ = _ + (Gm K).ρV p g _
      rw [hm,map_add,gm_rho, ← smul_eq_mul, map_smul])
  have h := vp_mem K t ht ht' z
  change (fun g => (genV ht).symm (genV ht (c g))) ∈ _ at h
  simp only [LinearEquiv.symm_apply_apply] at h
  obtain ⟨b,hb,hb'⟩ := h
  refine ⟨b / BDR.t p, ?_, fun g => ?_⟩
  · rw [div_eq_mul_inv]
    exact (BDR.st p).mul_mem hb (BDR.cris_le_st p (BDR.t_inv_mem_cris p))
  · have hd := BDR.smul_div_t (K.iota g) b 1
    rw [zpow_one,zpow_one] at hd
    rw [← hd,hb',add_div,add_sub_cancel_left,Algebra.smul_def,mul_div_cancel_right₀]
    exact BDR.t_ne_zero p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
