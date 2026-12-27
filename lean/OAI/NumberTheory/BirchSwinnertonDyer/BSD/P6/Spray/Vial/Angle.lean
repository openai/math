module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Moor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual

/-!
# Period shadow
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open CRep

variable (K : Base p)

local notation "M" => Periods p (E.Hull K)

def petal : M →ₗ[BDR p] M →ₗ[BDR p] BDR p :=
  BDR.t p • (E.hullPair K).per K

lemma petal_gal (x y : M) (g) :
    petal E K (Periods.gal K _ g x) (Periods.gal K _ g y) =
      K.iota g • petal E K x y := by
  simp only [petal, LinearMap.smul_apply, smul_eq_mul, smul_mul']
  rw [Pair.per_gal, ← zpow_one (BDR.t p), BDR.iota_smul_t]
  rw [mul_smul_comm, smul_mul_assoc]

lemma petal_fil {i j} {x y : M}
    (hx : x ∈ Periods.fil p _ i) (hy : y ∈ Periods.fil p _ j) :
    petal E K x y ∈ BDR.fil p (i+j+1) := by
  simp only [petal, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm, ← zpow_one (BDR.t p), BDR.mul_t_mem_fil_iff, add_sub_cancel_right]
  exact Pair.per_fil _ _ hx hy

lemma tip_fil : (E.tip K).val ∈ Periods.fil p _ (-1) := by
  have h := (GS.lieComparison K _).weights.of_iso (E.via K).symm
  rw [← DR.mem_fil, h.1]
  exact Submodule.mem_top

def shadow : E.Hull K →ₗ[ℚ_[p]] Cp p :=
  -(BDR.residue.restrictScalars ℚ_[p]).comp <|
    ((petal E K (E.tip K).val).restrictScalars ℚ_[p]).comp (Periods.pure p _)

lemma shadow_def (x : E.Hull K) :
    shadow E K x = -BDR.residue (petal E K (E.tip K).val (Periods.pure p _ x)) := rfl

lemma shadow_base (x : E.Hull K) :
    shadow E K x = shadow E (base p) x := by
  rw [shadow_def, shadow_def]
  simp only [petal, LinearMap.smul_apply]
  rw [Pair.per_pure_right, Pair.per_pure_right]
  rfl

set_option maxHeartbeats 50000 in
lemma shade (z : (E.Hull K).Z1) :
    ∃ d : Cp p, ∀ g, shadow E K (z g) =
      logChi K g • algebraMap K (Cp p) (E.bkScalar K (H1.mk z)) +
        (K.iota g • d - d) := by
  obtain ⟨b, hb, eq⟩ := bkDual_period (E.hullDR K) z
  refine ⟨-BDR.residue (petal E K (E.tip K).val b), fun g => ?_⟩
  rw [shadow_def, eq g, map_add, map_sub, map_add, map_sub, neg_add, neg_sub']
  congr 1
  · rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      EC.bkScalar_eq _ _ _ (E.tip_level K), map_neg, smul_neg,
      ← K.residue_algebraMap, Pair.algebraMap_dr, zpow_one, mul_comm]
    rfl
  · have f := petal_fil E K (tip_fil E K) hb
    rw [show (-1+0+1 : ℤ) = 0 by rfl, BDR.mem_fil_zero] at f
    rw [smul_neg, ← BDR.residue_smul _ f, ← petal_gal, (E.tip K).property.1]

/-- A primitive for a Kummer path gives this shadow, by
calibrating the pole against the logarithm. -/
lemma calibrate (c : GalAbs K → E.Hull K) (b : M)
    (hb : Primitive .cris K _ c b)
    (hp : Periods.phi p _ b = b) (l : ℚ_[p])
    (hc : HasLog K _ c (Tangent.mk K _ (l • E.tip K))) (a : E.Hull K) :
    BDR.residue (petal E K b (Periods.pure p _ a)) = l • shadow E K a := by
  obtain ⟨b', h', hφ, d, eq, h⟩ := hc
  obtain rfl := hb.unique h' hp hφ
    ((GS.lieComparison K _).noCrisFixed.iso (E.via K).symm)
  rw [← sub_eq_zero, ← map_sub, Tangent.mk_eq_zero, DR.mem_fil,
    D.val_sub, D.val_smul] at eq
  have e := Submodule.sub_mem _ h eq
  rw [sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right] at e
  have e := petal_fil E K e (periods_pure_fil K _ a)
  rw [zero_add, zero_add] at e
  have e := BDR.residue_eq_zero e
  rw [map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    map_add, LinearMap.map_smul_of_tower] at e
  rw [shadow_def, smul_neg]
  exact eq_neg_of_add_eq_zero_left e

lemma bijective_right :
    Function.Bijective (E.hullPair K).map.flip := by
  have i : Function.Injective (E.hullPair K).map.flip := by
    intro x y h
    funext k
    obtain ⟨z, hz⟩ := E.hullPair_surj K (LinearMap.proj k)
    have h' : (E.hullPair K).map z x = (E.hullPair K).map z y :=
      DFunLike.congr_fun h z
    rw [hz] at h'
    exact h'
  exact ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq ..).symm).mp i⟩

abbrev L := (E.cof.over p K.orientation).toCRep

abbrev j : L E K →ₗ[ℤ_[p]] E.Hull K where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma j_gal (a : L E K) (g) :
    j E K ((L E K).ρ g a) = (E.Hull K).ρ g (j E K a) := by
  funext i
  exact (algebraMap ℤ_[p] ℚ_[p]).map_mulVec ((E.cof.over p K.orientation).act g) a i

lemma span (x : E.Hull K) : ∃ (q : ℚ_[p]) (a : L E K), x = q • j E K a := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[p]) x
  choose a ha using hb
  refine ⟨(b.val : ℚ_[p])⁻¹, a, ?_⟩
  funext i
  change x i = _⁻¹ * algebraMap ℤ_[p] ℚ_[p] (a i)
  rw [ha]
  have h : (b.val : ℚ_[p]) ≠ 0 := fun hz =>
    nonZeroDivisors.ne_zero b.property (Subtype.ext hz)
  exact (inv_mul_cancel_left₀ h _).symm

lemma spread (r : L E K →ₗ[ℤ_[p]] BDR p) :
    ∃ r' : E.Hull K →ₗ[ℚ_[p]] BDR p, ∀ x, r' (j E K x) = r x := by
  let b := Pi.basisFun ℤ_[p] E.cofShape
  refine ⟨∑ i, (LinearMap.proj i).smulRight (r (b i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  convert congrArg r (b.sum_repr x) using 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smulRight_apply, map_smul]
  change (x i : ℚ_[p]) • _ = x i • _
  exact algebraMap_smul ℚ_[p] (x i) (r (b i))

lemma petal_pure (b : M) (x) :
    petal E K b (Periods.pure p _ x) =
      BDR.t p * b ((E.hullPair K).map.flip x) := by
  simp only [petal, LinearMap.smul_apply]
  rw [Pair.per_pure_right, smul_eq_mul]

lemma bottle (r : L E K →ₗ[ℤ_[p]] BDR p) :
    ∃ b : M, ∀ a, petal E K b (Periods.pure p _ (j E K a)) = r a := by
  obtain ⟨u, hu⟩ := spread E K r
  let e : E.Hull K ≃ₗ[ℚ_[p]] (E.Hull K →ₗ[ℚ_[p]] ℚ_[p]) :=
    LinearEquiv.ofBijective _ (bijective_right E K)
  let b := (BDR.t p)⁻¹ • u.comp e.symm.toLinearMap
  refine ⟨⟨b, map_add b, map_smul b⟩, fun a => ?_⟩
  rw [petal_pure]
  change _ * ((BDR.t p)⁻¹ * u (e.symm (e _))) = _
  rw [LinearEquiv.symm_apply_apply, hu, mul_inv_cancel_left₀ (BDR.t_ne_zero p)]

lemma dual_span (l : E.Hull K →ₗ[ℚ_[p]] ℚ_[p]) :
    ∃ (q : ℚ_[p]) (a : L E K),
      l = q • (E.hullPair K).map.flip (j E K a) := by
  obtain ⟨x, rfl⟩ := (bijective_right E K).2 l
  obtain ⟨q, a, rfl⟩ := span E K x
  exact ⟨q, a, map_smul ..⟩

lemma detected {x y : M}
    (h : ∀ a, petal E K x (Periods.pure p _ (j E K a)) =
      petal E K y (Periods.pure p _ (j E K a))) : x = y := by
  ext l
  obtain ⟨q, a, rfl⟩ := dual_span E K l
  have h := h a
  rw [petal_pure, petal_pure, mul_right_inj' (BDR.t_ne_zero p)] at h
  rw [map_smul, map_smul, h]

lemma crispy {x : BDR p}
    (h : BDR.t p * x ∈ BDR.cris p) : x ∈ BDR.cris p := by
  have y := (BDR.cris p).mul_mem (BDR.t_power_cris p (-1)) h
  rwa [zpow_neg, zpow_one, inv_mul_cancel_left₀ (BDR.t_ne_zero p)] at y

lemma sticky {x : BDR p}
    (h : BDR.t p * x ∈ BDR.cris p)
    (h' : BDR.phi (BDR.t p * x) = p * (BDR.t p * x)) :
    BDR.phi x = x := by
  have t := BDR.t_power_cris p 1
  rw [zpow_one] at t
  rwa [BDR.phi_mul (BDR.cris_le_st p t) (BDR.cris_le_st p (crispy h)),
    BDR.phi_t, mul_assoc, mul_right_inj' (NeZero.ne (p : BDR p)),
    mul_right_inj' (BDR.t_ne_zero p)] at h'

lemma calibrate_pair
    (c : GalAbs K → E.Hull K)
    (l : ℚ_[p]) (hc : HasLog K _ c (Tangent.mk K _ (l • E.tip K)))
    (r : L E K →ₗ[ℤ_[p]] BDR p)
    (hr : ∀ a, r a ∈ BDR.cris p)
    (hp : ∀ a, BDR.phi (r a) = p * r a)
    (hg : ∀ g a, K.iota g • r a = r ((L E K).ρ g a) +
      BDR.t p * algebraMap ℚ_[p] _
        ((E.hullPair K).map (c g) (j E K ((L E K).ρ g a)))) (a) :
    BDR.residue (r a) = l • shadow E K (j E K a) := by
  obtain ⟨b, hb⟩ := bottle E K r
  rw [← hb]
  refine calibrate E K c b ⟨?_, ?_⟩ ?_ l hc _
  · intro u
    obtain ⟨q, v, rfl⟩ := dual_span E K u
    rw [map_smul]
    refine (BDR.cris p).smul_mem (crispy ?_) q
    rw [← petal_pure, hb]
    exact hr _
  · intro g
    refine detected E K fun v => ?_
    obtain ⟨w, rfl⟩ : ∃ w, (L E K).ρ g w = v :=
      ⟨(L E K).ρ g⁻¹ v, by rw [← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_apply]⟩
    rw [map_sub, LinearMap.sub_apply, hb]
    conv_lhs => rw [j_gal, ← Periods.gal_pure]
    rw [petal_gal, hb, hg, add_sub_cancel_left, petal_pure, Periods.pure_apply]
    rfl
  · ext u
    obtain ⟨q, v, rfl⟩ := dual_span E K u
    rw [map_smul, map_smul, Periods.phi_apply]
    congr 1
    apply sticky <;> rw [← petal_pure, hb]
    · exact hr _
    · exact hp _

abbrev Stem (p : Nat.Primes) := L E (base p)

lemma kum (x : E.boundedOver ℚ_[p]) (z : Gp p → Stem E p)
    (hz : E.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun σ => E.tateCofEquiv p (z σ))) :
    HasLog (base p) (E.Hull (base p)) (fun g => j E _ (z g))
      (Tangent.mk _ _
        (E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) • E.tip (base p))) := by
  have hu := E.cof_hasLog p x z hz
  let u := E.moor (base p)
  let a := E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x)
  have e : u.symm (E.padicLogOver ℚ_[p] x) =
      Tangent.mk (base p) _ (a • E.tip (base p)) := by
    apply u.injective
    rw [LinearEquiv.apply_symm_apply, ← sub_eq_zero, ← E.readingOver_zero_iff,
      map_sub, sub_eq_zero]
    change a = E.level (base p) (a • E.tip (base p))
    rw [map_smul, E.tip_level, smul_eq_mul, mul_one]
  rw [← e]
  exact hu

def bracket : Stem E p →ₗ[ℤ_[p]] Stem E p →ₗ[ℤ_[p]] ℤ_[p] :=
  ((E.luff_crossZ p).pairAt (base p).orientation).map

lemma bracket_hull (x y : Stem E p) :
    (E.hullPair (base p)).map (j E _ x) (j E _ y) = (bracket E x y : ℚ_[p]) :=
  (E.luff_crossZ p).pairQAt_inc (base p).orientation x y

abbrev spray (g : Gp p) := (Stem E p).ρ g

lemma bracket_gal (g : Gp p) (x y : Stem E p) :
    bracket E (spray E g x) (spray E g y) =
      (cyc ℚ_[p] p g).val * bracket E x y := by
  refine (((E.luff_crossZ p).pairAt (base p).orientation).comm g x y).trans ?_
  change tateChar ℚ_[p] p ℤ_[p] 1 g * _ = _
  rw [tateChar_one]
  rfl

open _root_.Matrix Matrix

lemma bracket_skew (x y : Stem E p) :
    bracket E x y = -bracket E y x := by
  change x ⬝ᵥ E.luff.castInt ℤ_[p] *ᵥ y = -(y ⬝ᵥ E.luff.castInt ℤ_[p] *ᵥ x)
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, E.luff_cast_transpose,
    neg_mulVec, dotProduct_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial
