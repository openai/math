module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual

/-!
# Explicit reciprocity

With our sign conventions the pairing of an exponential
and a cocycle is **minus** the trace of the corresponding
de Rham pairing with the dual exponential.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge
open CRep

variable {p : Nat.Primes} (K : Base p)

/-- Embedding matching our system of p-power roots of unity.

Same as `K.ratProlong.toRingHom` (in P4). -/
@[expose] def Base.orientation : AlgebraicClosure ℚ →+* AlgebraicClosure K :=
  K.clos.symm.toAlgHom.toRingHom.comp (ratPlace p).prolong.toRingHom

variable (p) in
lemma orientation_base :
    (base p).orientation = (ratPlace p).prolong.toRingHom := by rfl

lemma kummer_bkExp (a : Additive Kˣ) (ha : ‖a.toMul.val‖ = 1) :
    tateQ.kummer p K.orientation a =
      bkExp K _ (Tangent.mk K _ ((DR.tate K 1).symm (-ulog p a.toMul.val))) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (tateZ.kummer p K.orientation a)
  obtain ⟨t,ht,he⟩ := (tateZ.kummer_eq_mk_iff ..).mp hz.symm
  rw [tateQ.kummer_apply, ← hz, SHom.H1_mk, eq_comm, bkExp_eq_iff]
  apply hasLog_path K _ ha t ht.1 ht.2 z
  intro g n
  rw [zetaPow, map_pow]
  exact ((eq_div_iff (ht.nz n)).mp (he g n)).symm

private def expLine : K →ₗ[ℚ_[p]] (tateQ K p 1).H1 :=
  (bkExp K _).comp (((Tangent.mk K _).comp (DR.tate K 1).symm.toLinearMap).restrictScalars ℚ_[p])

private lemma small (a : K) (ha : ‖a‖ < 1/2) :
    tateQ.inv p K.orientation
      ((tateQ.mulEq K p 1 0 1 rfl).cup (expLine K a) (H1.mk (logChiZ K))) =
      -Algebra.trace ℚ_[p] K a := by
  obtain ⟨x,hx,e⟩ := exists_ulog p (a := -a) (by rwa [norm_neg])
  have near : ‖x-1‖ < ‖(1 : K)‖ := by rw [norm_one, hx, norm_neg]; linarith
  have hn : ‖x‖ = 1 := by
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm near.ne
    rwa [max_eq_right near.le, sub_add_cancel, norm_one] at e
  let u := Additive.ofMul (Units.mk0 x (by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn))
  have he : ulog p u.toMul.val = -a := e
  have hk : tateQ.kummer p K.orientation u = expLine K a := by
    rw [kummer_bkExp K u hn, he, neg_neg]
    rfl
  rw [← hk, tateQ.inv_cup_kummer_log p _ u hn _ (fun _ => rfl), he, map_neg]

lemma scalar_reciprocity (a : K) :
    tateQ.inv p K.orientation
      ((tateQ.mulEq K p 1 0 1 rfl).cup
        (bkExp K _ (Tangent.mk K _ ((DR.tate K 1).symm a))) (H1.mk (logChiZ K))) =
      -Algebra.trace ℚ_[p] K a := by
  obtain ⟨r,hr,hr'⟩ := NormedField.exists_norm_lt ℚ_[p] (show 0 < (1/2)/(1+‖a‖) by positivity)
  have h := small K (r • a) (by
    rw [norm_smul]
    rw [lt_div_iff₀ (by positivity)] at hr'
    linarith)
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, ← smul_neg] at h
  exact (smul_right_injective _ (norm_pos_iff.mp hr)) h

lemma tate_pair_pure (n m k : ℤ) (h : n+m=k) (a : K) (b : ℚ_[p]) :
    (tateQ.mulEq K p n m k h).per K ((DR.tate K n).symm a).val
        (Periods.pure p ℚ_[p] b) =
      b • (algebraMap _ _ a * BDR.t p ^ (-n)) := by
  rw [Pair.per_pure_right, Periods.apply_line, DR.tate, D.val_tate_symm]
  exact congrArg (· • _) (one_mul b)

end BSD.Common.Hodge

namespace BSD.Common.CRep.Pair
open Hodge

variable {p : Nat.Primes} (K : Base p)
    {V W : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (P : Pair V W (tateQ K p 1))

lemma reciprocity_of_period (x : DR K V) (z : W.Z1) (a : K) (b : BDR p)
    (h : ∀ g, P.per K x.val (Periods.pure p W (z g)) -
      logChi K g • (algebraMap _ _ a * (BDR.t p)⁻¹) -
      (tateChar K p ℚ_[p] 1 g • K.iota g • b - b) ∈ BDR.plus p) :
    tateQ.inv p K.orientation (P.cup (bkExp K V (Tangent.mk K V x)) (H1.mk z)) =
      -Algebra.trace ℚ_[p] K a := by
  rw [← scalar_reciprocity]
  congr 1
  refine Polar.Covers.unique ((P.covers_cup K x z).move b ?_) (covers_cup ..)
  intro g
  dsimp only
  rw [tate_pair_pure, zpow_neg, zpow_one, Polar.act_def]
  exact h g

lemma reciprocity (hw : IsDR K W) (x : DR K V) (y : W.H1) :
    tateQ.inv p K.orientation (P.cup (bkExp K V (Tangent.mk K V x)) y) =
      -Algebra.trace ℚ_[p] K (P.dr K x (bkDual K W y).val) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective y
  obtain ⟨i,hi⟩ := Periods.exists_fil x.val
  obtain ⟨u,-,hu⟩ := bkDual_reads hw z (-i)
  refine P.reciprocity_of_period K x z _ (P.per K x.val u) (fun g => ?_)
  have hf := P.per_fil K hi (hu g)
  rw [add_neg_cancel, BDR.mem_fil_zero, map_sub, map_sub,
    LinearMap.map_smul_of_tower, map_sub, per_dr, zpow_neg, zpow_one] at hf
  rwa [← per_gal, x.property.1 g]

end BSD.Common.CRep.Pair

namespace BSD.Common.Hodge
open CRep

theorem tate_reciprocity (p : Nat.Primes) (n m : ℤ) (h : n+m=1)
    (z : (tateQ ℚ_[p] p m).Z1) (a : ℚ_[p]) (b : BDR p)
    (hb : ∀ g : Gp p, (z g : ℚ_[p]) • BDR.t p ^ (-n) -
      (logChi (base p) g * a) • (BDR.t p)⁻¹ -
      (tateChar ℚ_[p] p ℚ_[p] 1 g • g • b - b) ∈ BDR.plus p) :
    tateQ.inv p (ratPlace p).prolong.toRingHom ((tateQ.mulEq ℚ_[p] p n m 1 h).cup
      (bkExp (base p) _ (Tangent.mk (base p) _ ((DR.tate (base p) n).symm 1)))
      (H1.mk z)) = -a := by
  refine ((tateQ.mulEq ℚ_[p] p n m 1 h).reciprocity_of_period (base p) _ z a b ?_).trans
    (congrArg Neg.neg (Algebra.trace_self_apply a))
  · intro g
    rw [tate_pair_pure, map_one, one_mul, ← Algebra.smul_def]
    simpa only [mul_smul] using! hb g

end BSD.Common.Hodge

namespace BSD.Common.CRep.Pair
open Hodge

variable {p : Nat.Primes} (K : Base p)
    {V W : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (P : Pair V W (tateQ K p 1))

/-- Deduce surjectivity from rational duality. -/
lemma surj_bkDual (hv : IsDR K V) (hw : IsDR K W) (h : NoCrisFixed K V)
    (hp : Function.Surjective P.map)
    (hc : Function.Surjective (P.cup.flip)) :
    Function.Surjective (bkDual K W) := by
  obtain ⟨l,hl⟩ := (bkExp K V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.bkExp_injective)
  intro y
  let f := Tangent.lift K ((P.dr K).flip y.val) (fun _ hx => P.dr_zero K hx y.property)
  obtain ⟨z,hz⟩ := hc ((tateQ.inv p K.orientation).symm.toLinearMap.comp
    ((-Algebra.trace ℚ_[p] K).comp ((f.restrictScalars ℚ_[p]).comp l)))
  have he x : Algebra.trace ℚ_[p] K (P.dr K x ((bkDual K W z).val - y.val)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero, ← neg_inj, ← P.reciprocity K hw, ← LinearMap.flip_apply, hz]
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [show ∀ t, l (bkExp K V t) = t from DFunLike.congr_fun hl]
    rw [show f (Tangent.mk K V x) = _ from Tangent.lift_mk ..]
    rfl
  refine ⟨z, Subtype.ext (sub_eq_zero.mp (P.eq_zero_of_dr K hv hp _ (fun x => ?_)))⟩
  by_contra hn
  obtain ⟨a,ha⟩ := Algebra.trace_surjective ℚ_[p] K 1
  specialize he ((a / P.dr K x ((bkDual K W z).val - y.val)) • x)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hn, ha] at he
  exact one_ne_zero he

end BSD.Common.CRep.Pair

end OAI.NumberTheory.BirchSwinnertonDyer
