module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential

/-!
# Twist isomorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open WeierstrassCurve CategoryTheory

variable (d d' : ℕ) [NeZero d] [NeZero d']
variable {K F : Type} [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F]
variable (u : K)

section
variable (h : u^4 * d^2 = (d' : K)^2)

include h in
omit [NeZero d] in
theorem twist_ne : u ≠ 0 := by
  intro he
  rw [he, zero_pow (by decide), zero_mul] at h
  exact (pow_ne_zero _ (dne d' K)) h.symm

abbrev twistVC (h : u^4 * d^2 = (d' : K)^2) :=
  scale (Units.mk0 u (twist_ne d d' u h))

omit [NeZero d] in
theorem twist_eq : twistVC d d' u h • (W d').map (algebraMap ℚ K) =
    (W d).map (algebraMap ℚ K) := by
  ext
  all_goals simp [twistVC,scale, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]
  have := twist_ne d d' u h
  field_simp
  exact h.symm

def twistIso (h : u^4 * d^2 = (d' : K)^2) :
    (E d).toGS.bc (algebraMap ℚ K) ≅ (E d').toGS.bc (algebraMap ℚ K) :=
  changeIso _ (twist_eq d d' u h)

/-- Point action of `twistIso`. -/
def twist (h : u^4 * d^2 = (d' : K)^2) :
    (E d).pts K ≃+ (E d').pts K :=
  GS.isoPt (twistIso d d' u h) (.id K)

theorem twist_apply (P) : twist d d' u h P = (twistIso d d' u h).hom.onBase P := rfl

@[simp] theorem x_twist (P) : x (twist d d' u h P) = u^2 * x P :=
  (xy_scale _ (twist_eq d d' u h) (.id K) P).1

@[simp] theorem y_twist (P) : y (twist d d' u h P) = u^3 * y P :=
  (xy_scale _ (twist_eq d d' u h) (.id K) P).2

theorem dtOver_twist (v) :
    dtOver (W d') K ((twistIso d d' u h).hom.lie v) = u⁻¹ * dtOver (W d) K v :=
  dt_change _ (twist_eq d d' u h) v

theorem twist_mapOver (i : K →ₐ[ℚ] F) :
    (twistIso d d' u h).hom.mapOver i =
      (twistIso d d' (i u) (by simpa using congr_arg i h)).hom := by
  apply bcMap_changeIso
  ext <;> simp [twistVC,scale]

theorem map_twist (i : K →ₐ[ℚ] F) (P : (E d).pts K) :
    (E d').mapPts i (twist d d' u h P) =
      twist d d' (i u) (by simpa using congr_arg i h) ((E d).mapPts i P) := by
  rw [twist_apply, twist_apply, ← twist_mapOver]
  exact ((twistIso d d' u h).hom.mapOver_naturality i P).symm

end

section

variable (h : u^4 * 4 = -1)

include h in
omit [Algebra ℚ K] in
theorem beam_ne : u ≠ 0 := by
  intro he
  simp [he] at h

theorem beam_eq :
    scale (Units.mk0 u (beam_ne u h)) • (W 1).map (algebraMap ℚ K) =
    w4.map (algebraMap ℚ K) := by
  ext
  all_goals simp [scale, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]
  have := beam_ne u h
  field_simp
  linear_combination -h

def beam (h : u^4 * 4 = -1) :
    E4.toGS.bc (algebraMap ℚ K) ≅ (E 1).toGS.bc (algebraMap ℚ K) :=
  changeIso _ (beam_eq u h)

theorem x_beam (P : E4.pts K) : x ((beam u h).hom.onBase P) = u^2 * x P :=
  (xy_scale _ (beam_eq u h) (.id K) P).1

theorem y_beam (P : E4.pts K) : y ((beam u h).hom.onBase P) = u^3 * y P :=
  (xy_scale _ (beam_eq u h) (.id K) P).2

theorem dtOver_beam (v) :
    dtOver (W 1) K ((beam u h).hom.lie v) = u⁻¹ * dtOver w4 K v :=
  dt_change _ (beam_eq u h) v

end

section Model

/-- The star equation over a ring. -/
def modelR (R : Type) [CommRing R] :=
  (model d).map (algebraMap ℤ R)

variable {R S : Type} [CommRing R] [CommRing S]

omit [NeZero d]

theorem elliptic_modelR (h : IsUnit (2 * (d : R))) : (modelR d R).IsElliptic := by
  constructor
  convert h.pow 6 using 1
  simp [modelR]
  ring

theorem modelR_map (f : R →+* S) : (modelR d R).map f = modelR d S := by
  rw [modelR, map_map, modelR]
  congr 1
  exact Subsingleton.elim ..

theorem modelR_eq (f : R →+* K) :
    (modelR d R).map f = (W d).map (algebraMap ℚ K) :=
  (modelR_map d f).trans (modelR_map d (algebraMap ℚ K)).symm

theorem smul_modelR (u : Rˣ) (h : (u : R)^4 = 1) :
    scale u • modelR d R = modelR d R := by
  have hu : (u⁻¹ : Rˣ).val^4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow]
    simp [show u^4 = 1 from Units.ext h]
  ext
  all_goals simp [scale, modelR, model, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, hu]

end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
