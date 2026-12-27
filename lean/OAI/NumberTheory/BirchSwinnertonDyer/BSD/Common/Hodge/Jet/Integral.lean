module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp

/-!
# An integral jet ring

To lift exponential anchors we apply formal exponential over a bounded
subring of the first-order jet ring, containing the base integers and
surjecting onto the integers of Cp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Jet

open Filter Topology
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes}


lemma lift_small (x : Cp p) (hx : ‖x‖ ≤ 1) :
    ∃ y : Jet p 2, ‖y‖ ≤ 1 ∧ θ y = x := by
  obtain ⟨t,ht⟩ := TiltInt.sharp_surjective (⟨x,hx⟩ : CpInt p)
  refine ⟨_, norm_ainf_le _ (AInf.teich t), ?_⟩
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), θ_algebraMap,BDRPlus.θ_teich,ht]

open IsUltrametricDist

lemma mul_bound {B : ℝ} (hB : 1 ≤ B) {x y : Jet p 2}
    (hx : ‖x‖ ≤ B ∧ ‖θ x‖ ≤ 1) (hy : ‖y‖ ≤ B ∧ ‖θ y‖ ≤ 1) :
    ‖x * y‖ ≤ B := by
  obtain ⟨a,ha,ea⟩ := lift_small _ hx.2
  obtain ⟨b,hb,eb⟩ := lift_small _ hy.2
  have e : (x-a)*(y-b) = 0 := by
    rw [← Ideal.mem_bot, ← tangentIdeal_sq,sq]
    exact Ideal.mul_mem_mul (show θ (x-a) = 0 by rw [map_sub,ea,sub_self])
      (show θ (y-b) = 0 by rw [map_sub,eb,sub_self])
  rw [show x*y = x*b + a*(y-b) by linear_combination e]
  refine (norm_add_le_max ..).trans (max_le
    ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hx.1))
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_)))
  rw [sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le hy.1 ((norm_neg _).trans_le (hb.trans hB)))

variable (K : Base p)

lemma exists_cap :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : LocalInt K, ‖algebraMap K (Jet p 2) x.val‖ ≤ B := by
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0 : K) 1).bddAbove_image
    (continuous_algebraMap p 2 K.toEmbedded).norm.continuousOn
  exact ⟨max 1 c, le_max_left .., fun x => le_max_of_le_right
    (hc ⟨x.val, by rw [Metric.mem_closedBall,dist_zero_right]; exact x.prop,rfl⟩)⟩

@[no_expose] def cap : ℝ := (exists_cap K).choose

lemma cap_one : 1 ≤ cap K := (exists_cap K).choose_spec.1

def integral : Subring (Jet p 2) where
  carrier := {x | ‖x‖ ≤ cap K ∧ ‖θ x‖ ≤ 1}
  one_mem' := by simpa using cap_one K
  zero_mem' := by simpa using zero_le_one.trans (cap_one K)
  neg_mem' := by simp
  add_mem' {x y} hx hy := ⟨(norm_add_le_max ..).trans (max_le hx.1 hy.1),
    by rw [map_add]; exact (norm_add_le_max ..).trans (max_le hx.2 hy.2)⟩
  mul_mem' {x y} hx hy := ⟨mul_bound (cap_one K) hx hy,
    by rw [map_mul,norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy.2).trans hx.2⟩

instance : Algebra (LocalInt K) (integral K) :=
  ((algebraMap K (Jet p 2) |>.comp (algebraMap (LocalInt K) K)).codRestrict (integral K)
    (fun x => by exact ⟨(exists_cap K).choose_spec.2 x, by
      change ‖(θ.restrictScalars K) (algebraMap K _ x.val)‖ ≤ _
      rw [AlgHom.commutes,norm_algebraMap']; exact x.prop⟩)).toAlgebra

lemma integral_algebraMap (x : LocalInt K) :
    (algebraMap _ (integral K) x).val = algebraMap K _ x.val := rfl

def intTheta : integral K →ₐ[LocalInt K] CpInt p :=
  { (θ.toRingHom.comp (integral K).subtype).codRestrict (localSubring (Cp p)) (fun x => x.prop.2)
    with commutes' := fun x => Subtype.ext ((θ.restrictScalars K).commutes x.val) }

lemma intTheta_surjective : Function.Surjective (intTheta K) := by
  intro x
  obtain ⟨y,hy,e⟩ := lift_small x.val x.prop
  exact ⟨⟨y,hy.trans (cap_one K),by rw [e]; exact x.prop⟩,Subtype.ext e⟩

lemma intTheta_sq : RingHom.ker (intTheta K) ^ 2 = ⊥ := by
  rw [sq]
  refine le_bot_iff.mp (Ideal.mul_le.mpr (fun x hx y hy => Ideal.mem_bot.mpr (Subtype.ext ?_)))
  change x.val * y.val = 0
  rw [← Ideal.mem_bot, ← tangentIdeal_sq,sq]
  exact Ideal.mul_mem_mul (congrArg Subtype.val (show intTheta K x = _ from hx))
    (congrArg Subtype.val (show intTheta K y = _ from hy))

def actIntegral (g : GalAbs K) : integral K →ₐ[LocalInt K] integral K :=
  { ((K.actJet g).toRingHom.comp (integral K).subtype).codRestrict (integral K) (fun x => by
      change ‖K.iota g • x.val‖ ≤ _ ∧ ‖θ (K.iota g • x.val)‖ ≤ _
      have e := (isometry_smul (Jet p 2) (K.iota g)).dist_eq x.val 0
      have e' := (isometry_smul (Cp p) (K.iota g)).dist_eq (θ x.val) 0
      rw [smul_zero,dist_zero_right,dist_zero_right] at e e'
      rw [θ_smul,e,e']
      exact x.prop)
    with commutes' := fun x => Subtype.ext ((K.actJet g).commutes x.val) }

instance : IsLocalRing (integral K) where
  isUnit_or_isUnit_of_add_one {a b} h := by
    have lift {x} (hx : IsUnit (intTheta K x)) : IsUnit x := by
      obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
      obtain ⟨y,rfl⟩ := intTheta_surjective K y
      have e : 1-x*y ∈ RingHom.ker (intTheta K) := by
        rw [RingHom.mem_ker,map_sub,map_one,map_mul,hy,sub_self]
      have hn : IsNilpotent (1-x*y) := ⟨2, by
        rw [← Ideal.mem_bot,← intTheta_sq,sq,sq]
        exact Ideal.mul_mem_mul e e⟩
      exact isUnit_of_mul_isUnit_left (y := y) (by simpa using hn.isUnit_one_sub)
    exact Or.imp lift lift (IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← map_add,h,map_one]))

private lemma adic : IsAdic (Ideal.span {(p : integral K)}) := by
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  rw [isAdic_iff]
  simp_rw [Ideal.span_singleton_pow]
  constructor
  · intro n
    let u := (p : ℚ_[p])^n
    have hu : u ≠ 0 := pow_ne_zero n hp
    apply (Ideal.span {(p : integral K)^n}).toAddSubgroup.isOpen_of_mem_nhds (g := (0 : integral K))
    filter_upwards [Metric.closedBall_mem_nhds _ (norm_pos_iff.mpr hu)] with x hx
    have hn : ‖u⁻¹ • x.val‖ ≤ 1 := by
      rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hu),mul_one]
      rwa [Metric.mem_closedBall,dist_zero_right] at hx
    let y : integral K :=
      ⟨u⁻¹ • x.val, hn.trans (cap_one K), (norm_θ_le _).trans hn⟩
    refine Ideal.mem_span_singleton.mpr ⟨y,Subtype.ext ?_⟩
    have : x.val = u • y.val := (smul_inv_smul₀ hu _).symm
    simpa [Algebra.smul_def,u] using this
  · intro s hs
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
    have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖^n * cap K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one).mul_const (cap K)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨n, fun x hx => he ?_⟩
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [Metric.mem_ball,Subtype.dist_eq,ZeroMemClass.coe_zero,dist_zero_right,
      show (((p : integral K)^n) * y).val = (p : ℚ_[p])^n • y.val by simp [Algebra.smul_def],
      norm_smul,norm_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left y.prop.1 (by positivity)) hn

instance : FormalBase p (integral K) where
  isLocal := inferInstance
  complete := by
    have h : IsClosed (integral K : Set (Jet p 2)) :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le (continuous_θ p).norm continuous_const)
    exact (adic K).isAdicComplete_iff.mpr ⟨IsClosed.completeSpace_coe,inferInstance⟩
  regular := by
    have hu : IsUnit ((p : integral K).val) := by
      simpa using ((NeZero.ne (p : ℚ_[p])).isUnit.map (algebraMap _ (Jet p 2)))
    exact ⟨fun _ _ h => Subtype.ext (hu.isRegular.left (congrArg Subtype.val h)),
      fun _ _ h => Subtype.ext (hu.isRegular.right (congrArg Subtype.val h))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Jet
