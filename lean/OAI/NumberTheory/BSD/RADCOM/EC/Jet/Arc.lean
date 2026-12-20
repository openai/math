module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Proj
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian

/-!
# The origin arc

A point over a local base with nonunit z-coordinate is determined by this
coordinate. Over a formal series ring any series with zero constant term
can be used; in particular construct the origin arc with z the variable.
This works independently of good reduction assumptions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

open PowerSeries

instance {R : Type} [Ring R] : IsLocalHom (constantCoeff (R := R)) :=
  ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩

private def chartPoly (E : Curve) (z : A) : Polynomial A :=
  Polynomial.X ^ 3 + (- Polynomial.X ^ 2 +
    Polynomial.C (E.a * z ^ 4) * Polynomial.X + Polynomial.C (E.b * z ^ 6))

omit [IsLocalRing A] in
private theorem chart_eval (E : Curve) (z x : A) :
    (chartPoly E z).eval x = x^3 + E.a * x * z^4 + E.b * z^6 - x^2 := by
  simp only [chartPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C]
  ring

omit [IsLocalRing A] in
private theorem chart_deriv (E : Curve) (z x : A) :
    (Polynomial.derivative (chartPoly E z)).eval x = 3*x^2 + E.a * z^4 - 2*x := by
  simp [chartPoly, Polynomial.derivative_pow]
  ring

omit [IsLocalRing A] in
private theorem chart_monic (E : Curve) (z : A) : (chartPoly E z).Monic := by
  apply Polynomial.monic_X_pow_add
  compute_degree!

namespace Proj

open IsLocalRing

theorem residue_x (P : E.Proj A) (h : ¬ IsUnit P.z) : residue A P.x = 1 := by
  have hz : residue A P.z = 0 := by rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  have hz' : (P.map (residue A)).z = 0 := by rw [P.toRaw_map_of_local (residue A)]; exact hz
  have hx : (P.map (residue A)).x = 1 := by rw [(z_eq_zero _).mp hz', x_zero]
  rw [P.toRaw_map_of_local (residue A)] at hx
  exact hx

/-- The z-coordinate, when a nonunit, determines a point. -/
theorem eq_of_z {P Q : E.Proj A} (h : ¬ IsUnit P.z) (e : P.z = Q.z) : P = Q := by
  have hq : ¬ IsUnit Q.z := e ▸ h
  have hz : residue A P.z = 0 := by rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  have hx : P.x = Q.x := by
    apply eq_of_eval_eq_zero_of_not_isUnit_sub (f := chartPoly E P.z)
    · rw [chart_eval, ← P.eqn, (P.near h).2, sub_self]
    · rw [chart_eval, e, ← Q.eqn, (Q.near hq).2, sub_self]
    · rw [← residue_ne_zero_iff_isUnit, map_sub, P.residue_x h, Q.residue_x hq, sub_self]
      exact not_not.mpr rfl
    · rw [← residue_ne_zero_iff_isUnit, chart_deriv]
      simp [P.residue_x h, hz, map_ofNat, show (3: ResidueField A) - 2 = 1 by ring]
  exact ext hx (by rw [(P.near h).2, (Q.near hq).2, hx]) e

omit [IsLocalRing A] in
/-- Coordinates remain normalized when z maps to a nonunit. -/
theorem factor_of_nonunit (f : A →+* B) (P : E.Proj A) (h : ¬ IsUnit (f P.z)) :
    P.factor f = 1 := by
  have h' : ¬ IsUnit P.z := fun hu => h (hu.map f)
  let Q : E.Proj B :=
    ⟨P.toRaw.map f, (P.good.map f).eqn, .inr ⟨h, (P.near h').1.map f, congrArg f (P.near h').2⟩⟩
  exact Units.ext (P.map_eq' _ (Q := Q) rfl).2

omit [IsLocalRing A] in
theorem z_map_of_nonunit (f : A →+* B) (P : E.Proj A) (h : ¬ IsUnit (f P.z)) :
    (P.map f).z = f P.z := by
  rw [P.map_z f, P.factor_of_nonunit f h, Units.val_one, mul_one]

end Proj

variable (E)

/-- Any series with constant coefficient zero is z-coordinate of a unique z-near point. -/
theorem existsUnique_of_constantCoeff (z : A⟦X⟧) (hz : constantCoeff z = 0) :
    ∃! P : E.Proj A⟦X⟧, P.z = z := by
  have hn : ¬ IsUnit z := by simp [isUnit_iff_constantCoeff, hz]
  let I : Ideal A⟦X⟧ := Ideal.span {PowerSeries.X}
  have hr : (chartPoly E z).eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, chart_eval]
    simp [hz]
  have hu : IsUnit ((Polynomial.derivative (chartPoly E z)).eval 1) := by
    rw [isUnit_iff_constantCoeff, chart_deriv]
    simp [hz, map_ofNat, show (3:A)-2 = 1 by ring]
  obtain ⟨x,e,h⟩ := HenselianRing.is_henselian _ (chart_monic E z) 1 hr (hu.map _)
  rw [Polynomial.IsRoot, chart_eval, sub_eq_zero] at e
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, map_one] at h
  have hx : IsUnit x := by simp [isUnit_iff_constantCoeff, h]
  let P : E.Proj A⟦X⟧ := ⟨⟨x, x, z⟩, e.symm, .inr ⟨hn,hx,rfl⟩⟩
  exact ⟨P,rfl,fun _ e => (Proj.eq_of_z (P := P) hn e.symm).symm⟩

theorem Proj.map_constantCoeff_eq_zero {E : Curve} (P : E.Proj A⟦X⟧) :
    P.map constantCoeff = 0 ↔ constantCoeff P.z = 0 := by
  rw [← Proj.z_eq_zero, P.toRaw_map_of_local constantCoeff]
  rfl

variable (A)

/-- Formal origin arc with z-parameter. -/
def arc : E.Proj A⟦X⟧ :=
  (E.existsUnique_of_constantCoeff PowerSeries.X constantCoeff_X).exists.choose

@[simp] theorem arc_z : (E.arc A).z = PowerSeries.X :=
  (E.existsUnique_of_constantCoeff PowerSeries.X constantCoeff_X).exists.choose_spec

private theorem arc_near : ¬ IsUnit (E.arc A).z := by
  simp [isUnit_iff_constantCoeff]

theorem arc_y : (E.arc A).y = (E.arc A).x := ((E.arc A).near (arc_near E A)).2

@[simp] theorem map_constantCoeff_arc : (E.arc A).map constantCoeff = 0 := by
  simp [Proj.map_constantCoeff_eq_zero]

@[simp] theorem constantCoeff_arc_x : constantCoeff (E.arc A).x = 1 := by
  rw [← Raw.map_x constantCoeff, ← (E.arc A).toRaw_map_of_local constantCoeff, map_constantCoeff_arc,
    Proj.x_zero]

@[simp] theorem constantCoeff_arc_y : constantCoeff (E.arc A).y = 1 := by
  rw [arc_y, constantCoeff_arc_x]

variable {A}

/-- Any map taking X to a nonunit evaluates the arc at the corresponding point. -/
theorem map_arc_of_z (f : A⟦X⟧ →+* B) (P : E.Proj B)
    (hn : ¬ IsUnit P.z) (e : f PowerSeries.X = P.z) :
    (E.arc A).map f = P := by
  symm
  apply Proj.eq_of_z hn
  rw [Proj.z_map_of_nonunit, arc_z, e]
  rwa [arc_z,e]

@[simp] theorem map_map_arc (f : A →+* B) :
    (E.arc A).map (PowerSeries.map f) = E.arc B :=
  E.map_arc_of_z _ _ (arc_near E B) (by simp)

@[simp] theorem factor_map_arc (f : A →+* B) :
    (E.arc A).factor (PowerSeries.map f) = 1 :=
  Proj.factor_of_nonunit _ _ (by simp [isUnit_iff_constantCoeff])

end OAI.NumberTheory.BSD.RADCOM.Curve
