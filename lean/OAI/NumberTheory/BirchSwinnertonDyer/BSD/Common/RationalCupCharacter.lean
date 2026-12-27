module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Cyclo

/-!
# Cup of Kummer with cyclotomic character
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function CRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

namespace Br

open Filter Topology

/-- Cyclotomic formula with any locally constant character of p-adic units. -/
lemma inv_symbol_cyc
    (p : Nat.Primes) [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (χ : Char K) (f : ℤ_[p]ˣ → QModZ)
    (mul : ∀ a b, f (a*b) = f a + f b) (lc : IsLocallyConstant f)
    (h : ∀ g, χ.val g = f (cyc K p g))
    (x : Kˣ) (u : ℤ_[p]ˣ) (hx : Algebra.norm ℚ_[p] x.val = (u.val : ℚ_[p])) :
    bhn.inv K (χ.symbol x) = - f u := by

  have hf : f 1 = 0 := by simpa using mul 1 1
  have nh := lc.eventually_eq 1
  rw [(Units.isOpenEmbedding_val (R := ℤ_[p])).isEmbedding.nhds_eq_comap] at nh
  obtain ⟨s,hs,sub⟩ := nh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr
    (Padic.norm_p_lt_one (p := p.val))
  let π := Units.map (PadicInt.toZModPow (p := p.val) n).toMonoidHom
  let ρ := MonoidHom.toAdditive π
  let f₁ : QModZ.Dual (Additive ℤ_[p]ˣ) :=
    ⟨⟨fun v => f v.toMul,hf⟩,fun _ _ => mul ..⟩
  obtain ⟨ψ,hψ⟩ := QModZ.factor ρ f₁ (by
    rintro (v : ℤ_[p]ˣ) (hv : π v = 1)
    change f v = 0
    refine (sub ?_).trans hf
    apply hr'
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    rw [← norm_pow, ← QModZ.padicStep_eq_zero, map_sub,
      sub_eq_zero, QModZ.padicStep_eq_iff]
    rw [Units.val_one, map_one]
    exact congrArg Units.val hv)

  let ψ' := AddMonoidHom.toMultiplicativeRight ψ
  have fac (v) : (ψ' (π v)).toAdd = f v :=
    DFunLike.congr_fun hψ (.ofMul v)
  rw [← fac u]
  exact inv_symbol_cycMod χ ψ' (fun g => by
    rw [show cycMod K (p.val^n) g = π (cyc K p g) by
      exact Units.ext (cyc_toZModPow ..).symm]
    exact Multiplicative.toAdd.injective ((h g).trans (fac _).symm)) x u hx

end Br

variable (p : Nat.Primes) (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)

namespace tateZ

lemma padicStep_inv_cup_kummer
    (j : ℕ) (x : Additive Kˣ) (z : (tateZ K p 0).Z1) (χ : Br.Char K)
    (hz : ∀ g, QModZ.padicStep j (z g) = χ.val g) :
    QModZ.padicStep j
      (inv p e ((mulEq K p 1 0 1 rfl).cup (kummer p e x) (H1.mk z))) =
      - Br.bhn.inv K (χ.symbol x.toMul) := by
  obtain ⟨y,hy⟩ := H1.mk_surjective (kummer p e x)
  obtain ⟨t,ht,h⟩ := (kummer_eq_mk_iff ..).mp hy.symm
  let a := unitsRep.mk (t j) (ht.nz j)
  rw [← hy, padicStep_inv_cup, Br.talk_apply]
  refine Eq.trans (congrArg (Br.pulse K) ?_)
    (Br.pulse_kummer_character χ x.toMul (p.val ^ j) a
      (unitsRep.ext ((unitsRep.val_nsmul ..).trans (ht.pow _)))
      (fun g => (PadicInt.toZModPow j (z g)).val) (by
        intro g; rw [Int.cast_natCast, ← QModZ.ofZMod_val,
          ← QModZ.padicStep_apply, hz]))
  funext g k
  apply unitsRep.ext
  rw [tateZ_ρ, tateChar_zero, one_mul, muRep.val_toUnits, natCast_zsmul]

  change muRep.val (muRep.orient e _ (PadicInt.toZModPow j ((y g : ℤ_[p]) * (z k : ℤ_[p])))) = _
  rw [map_mul, mul_comm, muRep.val_orient_mul, muRep.val_orient, h,
    unitsRep.val_nsmul, unitsRep.val_sub, unitsRep.val_ρ]; rfl

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

lemma inv_cup_kummer_cyc
    (x : Additive Kˣ) (u : ℤ_[p]ˣ)
    (hx : Algebra.norm ℚ_[p] x.toMul.val = (u.val : ℚ_[p]))
    (z : (tateZ K p 0).Z1) (f : ℤ_[p]ˣ → ℚ_[p]) (hf : Continuous f)
    (fm : ∀ a b, f (a*b) = f a + f b)
    (hz : ∀ g, ((z g : ℤ_[p]) : ℚ_[p]) = f (cyc K p g)) :
    (inv p e ((mulEq K p 1 0 1 rfl).cup (kummer p e x) (H1.mk z)) : ℚ_[p]) =
      f u := by
  let y := inv p e ((mulEq K p 1 0 1 rfl).cup (kummer p e x) (H1.mk z))
  have test (j : ℕ) :
      QModZ.ofPadic ((y : ℚ_[p]) / (p : ℚ_[p])^j) = QModZ.ofPadic (f u / (p : ℚ_[p])^j) := by
    let k (a) := QModZ.ofPadic (f a / (p : ℚ_[p])^j)
    have km (a b) : k (a*b) = k a + k b := by unfold k; rw [fm, add_div, map_add]
    have kl : IsLocallyConstant k :=
      QModZ.ofPadic_lc.comp_continuous (hf.div_const _)
    have k1 : k 1 = 0 := by simpa using km 1 1
    let χ : Br.Char K :=
      ⟨⟨⟨fun g => .ofAdd (k (cyc K p g)), by rw [map_one, k1]; rfl⟩,

        fun g h => Multiplicative.toAdd.injective
          (show k _ = _ from (congrArg k (map_mul ..)).trans (km ..))⟩,
        (kl.comp_continuous (cyc_continuous K p)).isOpen_fiber 0⟩
    rw [QModZ.ofPadic_step, padicStep_inv_cup_kummer p e j x z χ (fun g => by
      rw [← QModZ.ofPadic_step, hz]; rfl), Br.inv_symbol_cyc p χ k km kl
      (fun _ => rfl) _ _ hx, neg_neg]
  by_contra h
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (Padic.norm_p_lt_one (p := p.val))
  have hj' := (QModZ.ofPadic_eq_iff ..).mp (test j)
  rw [← sub_div, norm_div, div_le_one (norm_pos_iff.mpr (pow_ne_zero _ (NeZero.ne _))),
    norm_pow] at hj'
  exact hj.not_ge hj'

end tateZ

namespace tateQ

omit [LocalFld K] in
private theorem compat
    (x : (tateZ K p 1).H1) (y : (tateZ K p 0).H1) :
    (tateZ.inc K p 1).H 2 ((tateZ.mulEq K p 1 0 1 rfl).cup x y) =
      (mulEq K p 1 0 1 rfl).cup
        ((tateZ.inc K p 1).H1 x) ((tateZ.inc K p 0).H1 y) := by
  obtain ⟨x,rfl⟩ := H1.mk_surjective x
  obtain ⟨y,rfl⟩ := H1.mk_surjective y
  rw [Pair.cup_mk, SHom.H_cls, SHom.H1_mk, SHom.H1_mk, Pair.cup_mk]
  refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun v => ?_)
  rw [Pair.cupZ_apply, SHom.Z1_apply, SHom.Z1_apply, ← SHom.comm]
  exact map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _

lemma inv_cup_kummer_cyc
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (x : Additive Kˣ) (u : ℤ_[p]ˣ)
    (hx : Algebra.norm ℚ_[p] x.toMul.val = (u.val : ℚ_[p]))
    (z : (tateQ K p 0).Z1) (f : ℤ_[p]ˣ → ℚ_[p]) (hf : Continuous f)
    (fm : ∀ a b, f (a*b) = f a + f b)
    (hz : ∀ g, z g = f (cyc K p g)) :
    inv p e ((mulEq K p 1 0 1 rfl).cup (kummer p e x) (H1.mk z)) = f u := by
  obtain ⟨n,w,hw⟩ := (tateZ.lattice K p 0).invertsP_Z1.surj z
  change (tateZ K p 0).Z1 at w
  change (tateZ.inc K p 0).Z1 w = _ at hw
  apply smul_right_injective _ (show (p.val^n : ℕ) ≠ 0 from NeZero.ne _)
  dsimp only
  rw [← map_nsmul, ← map_nsmul, ← map_nsmul, ← hw,
    ← SHom.H1_mk, kummer_apply, ← compat, inv_inc]
  exact tateZ.inv_cup_kummer_cyc p e x u hx w (fun v => (p.val^n : ℕ) • f v)
    (by fun_prop)
    (fun a b => by rw [fm, smul_add]) (fun g => by
      dsimp only
      rw [← hz]
      exact DFunLike.congr_fun hw g)

lemma inv_cup_kummer_log [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (x : Additive Kˣ) (hx : ‖x.toMul.val‖ = 1)
    (z : (tateQ K p 0).Z1)
    (hz : ∀ g, z g = ulog p (tateChar K p ℚ_[p] 1 g)) :
    inv p e ((mulEq K p 1 0 1 rfl).cup (kummer p e x) (H1.mk z)) =
      Algebra.trace ℚ_[p] K (ulog p x.toMul.val) := by

  have hy : ‖Algebra.norm ℚ_[p] x.toMul.val‖ = 1 := by
    rw [LocalFld.norm_norm_eq, hx, one_pow]
  let v : ℤ_[p] := ⟨_,hy.le⟩
  let u : ℤ_[p]ˣ := ((PadicInt.isUnit_iff (z := v)).mpr hy).unit
  have lm (a : ℤ_[p]ˣ) : IsLogUnit (a.val : ℚ_[p]) :=
    isLogUnit_of_norm_one (PadicInt.isUnit_iff.mp a.isUnit)
  rw [← ulog_norm_eq_trace p hx]
  refine inv_cup_kummer_cyc p e x u rfl z (fun a => ulog p (a.val : ℚ_[p])) ?_ ?_ ?_
  · exact continuous_iff_continuousAt.mpr fun a =>
      ((lm a).continuousAt_ulog p).comp (f := fun a : ℤ_[p]ˣ => (a.val : ℚ_[p]))
        ((continuous_algebraMap ℤ_[p] ℚ_[p]).comp Units.continuous_val).continuousAt
  · intro a b
    rw [Units.val_mul, PadicInt.coe_mul]
    exact ulog_mul p (lm _) (lm _)
  · intro g; rw [hz, tateChar_one]; rfl

end tateQ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
