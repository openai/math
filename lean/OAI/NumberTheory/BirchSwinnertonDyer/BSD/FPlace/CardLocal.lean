module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# The local residue field at a finite place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace FPlace
open NumberField IsDedekindDomain IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)


lemma norm_algebraMap_int_le (x : 𝓞 K) :
    ‖algebraMap K v.Completion (x : K)‖ ≤ 1 :=
  (v.norm_le_one_iff _).mpr (v.toPrime.valuation_le_one x)

lemma norm_algebraMap_int_lt (x : 𝓞 K) :
    ‖algebraMap K v.Completion (x : K)‖ < 1 ↔ x ∈ v.asIdeal :=
  (v.norm_lt_one_iff _).trans (v.toPrime.valuation_lt_one_iff_mem x)

instance : Algebra (𝓞 K) (LocalInt v.Completion) :=
  (((algebraMap K v.Completion).comp (algebraMap (𝓞 K) K)).codRestrict
    (localSubring v.Completion) (v.norm_algebraMap_int_le)).toAlgebra

abbrev intMap : 𝓞 K →+* LocalInt v.Completion := algebraMap _ _

lemma coe_intMap (x : 𝓞 K) :
    (v.intMap x : v.Completion) = algebraMap K v.Completion (x : K) := rfl

instance : IsScalarTower (𝓞 K) (LocalInt v.Completion) v.Completion :=
  .of_algebraMap_eq (fun _ => rfl)

lemma intMap_injective : Function.Injective v.intMap := by
  intro x y e
  have h := congrArg (fun z : LocalInt v.Completion => (z : v.Completion)) e
  exact Subtype.ext ((algebraMap K v.Completion).injective h)

instance : FaithfulSMul (𝓞 K) (LocalInt v.Completion) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr v.intMap_injective

lemma norm_algebraMap_lt_iff (x y : K) :
    ‖algebraMap K v.Completion x‖ < ‖algebraMap K v.Completion y‖ ↔
      v.toPrime.valuation K x < v.toPrime.valuation K y := by
  by_cases h : y = 0
  · simp [h]
  have h₁ := norm_pos_iff.mpr ((map_ne_zero (algebraMap K v.Completion)).mpr h)
  have h₂ := pos_iff_ne_zero.mpr ((map_ne_zero (v.toPrime.valuation K)).mpr h)
  rw [← div_lt_one h₁, ← norm_div, ← map_div₀, norm_lt_one_iff,
    map_div₀, div_lt_one₀ h₂]

lemma norm_algebraMap_le_iff (x y : K) :
    ‖algebraMap K v.Completion x‖ ≤ ‖algebraMap K v.Completion y‖ ↔
      v.toPrime.valuation K x ≤ v.toPrime.valuation K y :=
  not_lt.symm.trans ((not_congr (v.norm_algebraMap_lt_iff y x)).trans not_lt)

lemma exists_small_norm_algebraMap {r : ℝ} (hr : 0 < r) :
    ∃ x : K, x ≠ 0 ∧ ‖algebraMap K v.Completion x‖ < r := by
  let x := ((v.p : ℕ) : 𝓞 K)
  have h := (v.norm_algebraMap_int_lt x).mpr v.p_mem
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr h
  exact ⟨(x : K) ^ n, pow_ne_zero _ (Nat.cast_ne_zero.mpr v.p.property.ne_zero),
    by rw [map_pow, norm_pow]; exact hn⟩
lemma denseRange_intMap : DenseRange v.intMap := by
  rw [Metric.denseRange_iff]
  intro y r hr
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp v.dense (y : v.Completion)
    (min r 1) (lt_min hr one_pos)
  have h : v.toPrime.valuation K x ≤ 1 := by
    rw [← norm_le_one_iff, ← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (y : v.Completion) _).trans
    rw [dist_zero_left]
    exact max_le y.property (lt_min_iff.mp hx).2.le
  obtain ⟨z,hz,hzr⟩ := v.exists_small_norm_algebraMap hr
  obtain ⟨a,ha⟩ := v.toPrime.exists_valuation_sub_lt_of_integer h
    (Units.mk0 _ ((map_ne_zero (v.toPrime.valuation K)).mpr hz))
  use a
  change dist (y : v.Completion) (algebraMap K v.Completion (a : K)) < r
  apply (IsUltrametricDist.dist_triangle_max _ (algebraMap K v.Completion x) _).trans_lt
  apply max_lt (lt_min_iff.mp hx).1
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact ((v.norm_algebraMap_lt_iff _ z).mpr ha).trans hzr

lemma intMap_mem_maximalIdeal (x : 𝓞 K) :
    v.intMap x ∈ maximalIdeal (LocalInt v.Completion) ↔ x ∈ v.asIdeal :=
  LocalInt.mem_maximalIdeal_iff.trans (v.norm_algebraMap_int_lt x)

instance : (maximalIdeal (LocalInt v.Completion)).LiesOver v.asIdeal :=
  ⟨Ideal.ext (fun x => (v.intMap_mem_maximalIdeal x).symm)⟩

lemma map_asIdeal :
    v.asIdeal.map v.intMap = maximalIdeal (LocalInt v.Completion) := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr (fun x => (v.intMap_mem_maximalIdeal x).mpr)
  · intro x
    rw [LocalInt.mem_maximalIdeal_iff]
    refine v.denseRange_intMap.induction_on x ?_ ?_
    · exact isClosed_imp (isOpen_lt continuous_norm continuous_const)
        (LocalInt.isClosed_ideal (v.asIdeal.map v.intMap))
    · intro y hy
      exact Ideal.mem_map_of_mem _ ((v.norm_algebraMap_int_lt y).mp hy)

lemma residue_intMap_surjective :
    Function.Surjective ((residue _).comp v.intMap) := by
  intro y
  obtain ⟨y, rfl⟩ := residue_surjective y
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp v.denseRange_intMap y 1 one_pos
  rw [dist_eq_norm, ← LocalInt.residue_eq] at hx
  exact ⟨x,hx.symm⟩

lemma residue_intMap_eq_zero (x : 𝓞 K) :
    residue _ (v.intMap x) = 0 ↔ x ∈ v.asIdeal :=
  (residue_eq_zero_iff _).trans (v.intMap_mem_maximalIdeal x)
/-- Identification of the two residue fields at a place. -/
def residueEquiv : (𝓞 K ⧸ v.asIdeal) ≃+* LocalRes v.Completion :=
  let f := Ideal.Quotient.lift v.asIdeal ((residue _).comp v.intMap)
    (fun x => (v.residue_intMap_eq_zero x).mpr)
  RingEquiv.ofBijective f ⟨by let := Ideal.Quotient.field v.asIdeal; exact f.injective, by
    intro y
    obtain ⟨x,h⟩ := v.residue_intMap_surjective y
    exact ⟨Ideal.Quotient.mk _ x,h⟩⟩

lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = residue _ (v.intMap x) := rfl

lemma card_localRes : Nat.card (LocalRes v.Completion) = v.q := by
  rw [← Nat.card_congr v.residueEquiv.toEquiv, q_eq, Ideal.absNorm_apply]
  rfl

lemma charP_localRes : CharP (LocalRes v.Completion) v.p :=
  ⟨fun n => by
    rw [← map_natCast (residue _), ← map_natCast v.intMap,
      residue_intMap_eq_zero, natCast_mem]⟩

lemma charP_quotient : CharP (𝓞 K ⧸ v.asIdeal) v.p :=
  ⟨fun n => by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal),
      Ideal.Quotient.eq_zero_iff_mem, natCast_mem]⟩

end FPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
