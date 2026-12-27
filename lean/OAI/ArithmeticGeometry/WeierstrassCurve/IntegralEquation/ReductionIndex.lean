module

public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.LocalFactors
public import OAI.AlgebraicGeometry.EllipticCurve.VariableChange.Additive

/-!
# Nonsingular reduction under integral changes of variables

An integral change of variables identifies the points having nonsingular reduction.
Consequently, if they form a subgroup of a given index, the index is the same
on both equations. This works over a local ring with a map to any field.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

public noncomputable section

open scoped Classical
open _root_.WeierstrassCurve IsLocalRing
open OAI.AlgebraicGeometry.EllipticCurve.VariableChange

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {M N : WeierstrassCurve R}

variable (K) in
/-- An integral change gives an additive equivalence on the points over `K`. -/
@[expose] def pointAddEquivOfVariableChange (c : VariableChange R) (e : c • M = N) :
    (N.baseChange K).toAffine.Point ≃+ (M.baseChange K).toAffine.Point :=
  pointAddEquivOfEq (c.map (algebraMap R K))
    (show _ • M.baseChange K = N.baseChange K by unfold baseChange; rw [map_variableChange, e])

variable [IsLocalRing R] (c : VariableChange R) (e : c • M = N)

theorem hasNonsingularReduction_variableChange (P : (N.baseChange K).toAffine.Point) :
    HasNonsingularReduction M K (pointAddEquivOfVariableChange K c e P) ↔
      HasNonsingularReduction N K P := by
  have ns (u v : R) :
      (M.map (residue R)).toAffine.Nonsingular
          (residue R (applyX c u)) (residue R (applyY c u v)) ↔
        (N.map (residue R)).toAffine.Nonsingular (residue R u) (residue R v) := by
    rw [map_applyX, map_applyY, nonsingular_iff, map_variableChange, e]
  rcases P with _ | ⟨x, y, h⟩
  · change HasNonsingularReduction M K (pointAddEquivOfVariableChange K c e 0) ↔ True
    rw [map_zero]
    exact Iff.rfl
  rw [pointAddEquivOfVariableChange, pointAddEquivOfEq_some]
  constructor
  · intro h u v hu hv
    exact (ns u v).mp (h _ _ (by rw [map_applyX, hu]) (by rw [map_applyY, hu, hv]))
  · intro h u v hu hv
    obtain ⟨s, rfl⟩ := (bijective_applyX c).surjective u
    obtain ⟨t, rfl⟩ := (bijective_applyY c s).surjective v
    rw [map_applyX, (bijective_applyX _).injective.eq_iff] at hu
    rw [map_applyY, hu, (bijective_applyY _ _).injective.eq_iff] at hv
    exact (ns s t).mpr (h _ _ hu hv)

include e in
theorem HasNonsingularReductionIndex.of_variableChange {n : ℕ}
    (h : HasNonsingularReductionIndex N K n) :
    HasNonsingularReductionIndex M K n := by
  let f := pointAddEquivOfVariableChange K c e
  obtain ⟨H, hH, rfl⟩ := h
  refine ⟨H.map f.toAddMonoidHom, ?_, AddSubgroup.index_map_equiv H f⟩
  intro P
  obtain ⟨P, rfl⟩ := f.surjective P
  refine Iff.trans ?_ (hasNonsingularReduction_variableChange c e P).symm
  constructor
  · rintro ⟨Q, hQ, he⟩
    obtain rfl := f.injective he
    exact (hH _).mp hQ
  · exact fun hP => ⟨P, (hH _).mpr hP, rfl⟩

theorem hasNonsingularReduction_of_isUnit_discriminant (P : (M.baseChange K).toAffine.Point)
    (hi : Function.Injective (algebraMap R K)) (hu : IsUnit M.Δ) :
    HasNonsingularReduction M K P := by
  rcases P with _ | ⟨x, y, h⟩
  · trivial
  rintro u v rfl rfl
  have hd : (M.map (residue R)).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hu.map _).ne_zero
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    (((Affine.map_equation M.toAffine hi u v).mp h.1).map _)

end

public noncomputable section

open scoped Classical
open _root_.WeierstrassCurve

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {M : WeierstrassCurve R}
  {E : WeierstrassCurve K} [E.IsElliptic]

/-- The index obtained from any one minimal equation determines the Tamagawa number. -/
theorem IsMinimalFor.tamagawaNumber_eq {n : ℕ} (h : IsMinimalFor M E)
    (hi : HasNonsingularReductionIndex M K n) : tamagawaNumber R E = n := by
  apply tamagawaNumber_eq_of_forall
  intro N hN
  obtain ⟨c, hc⟩ := hN.exists_variableChange h
  exact hi.of_variableChange c hc

theorem IsMinimalFor.tamagawaNumber_eq_one (h : IsMinimalFor M E) (hu : IsUnit M.Δ) :
    tamagawaNumber R E = 1 := by
  apply h.tamagawaNumber_eq
  refine ⟨⊤, ?_, AddSubgroup.index_top⟩
  exact fun P => iff_of_true (AddSubgroup.mem_top P)
    (hasNonsingularReduction_of_isUnit_discriminant P (IsFractionRing.injective R K) hu)

end

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
