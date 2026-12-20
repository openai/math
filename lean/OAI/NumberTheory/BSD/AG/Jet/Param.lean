module

public import OAI.NumberTheory.BSD.AG.Jet.Basic

/-!
# The elliptic formal disk

Here we see that the Z coordinate is a local parameter in a literal
sense: a local ring point with Z non-unit is uniquely determined by
Z, and the case of the actual indeterminate occurs over power series.
This part does not require a field or a noetherian hypothesis.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Jet
open RankCircuits.EC (Geo)
open PowerSeries

variable {E : Geo} {R : LR}

/-! ## A power series fixed point -/

private theorem ps_fixed {A : Type*} [CommRing A]
    (f : A⟦X⟧ → A⟦X⟧)
    (h : ∀ u v, (u-v)*X ∣ f u - f v) :
    ∃ u, u = f u := by
  let a (n : ℕ) := f^[n] 0
  have step n : a (n+1) = f (a n) := Function.iterate_succ_apply' _ _ _
  have cauchy (n m : ℕ) (hm : n ≤ m) : X^n ∣ a m - a n := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      cases m with
      | zero => simp at hm
      | succ m =>
        rw [step, step, pow_succ]
        exact dvd_trans (mul_dvd_mul (ih _ (Nat.le_of_succ_le_succ hm)) dvd_rfl) (h _ _)
  let u := mk fun i => coeff i (a (i+1))
  have approx (n : ℕ) : X^n ∣ u - a n := by
    rw [X_pow_dvd_iff]
    intro i hi
    have h0 := X_pow_dvd_iff.mp (cauchy (i+1) n hi) i (by omega)
    rw [map_sub, sub_eq_zero] at h0 ⊢
    simpa only [u, coeff_mk] using h0.symm
  refine ⟨u, ?_⟩
  ext i
  have hd : X^(i+1) ∣ f u - a (i+1) := by
    rw [pow_succ, step]
    exact dvd_trans (mul_dvd_mul (approx i) dvd_rfl) (h _ _)
  have h0 := X_pow_dvd_iff.mp hd i (by omega)
  rw [map_sub, sub_eq_zero] at h0
  simpa only [u, coeff_mk] using h0.symm

/-! ## Reciprocal-coordinate equation -/

section reciprocal
variable {A : Type*} [CommRing A]

private def phi (E : Geo) (z u : A) : A :=
  1 + E.a*z^4*u^2 + E.b*z^6*u^3

private theorem phi_sub (E : Geo) (z u v : A) :
    (u-v)*z ∣ phi E z u - phi E z v := by
  use E.a*z^3*(u+v) + E.b*z^5*(u^2+u*v+v^2)
  unfold phi
  ring

private theorem phi_eq {z x u : A} (hx : x*u = 1) :
    u = phi E z u ↔ (-x)^2 = x^3 + E.a*x*z^4 + E.b*z^6 := by
  have hu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨u, hx⟩
  have h1 : x^3 * u = (-x)^2 := by linear_combination x^2 * hx
  have h2 : x^3 * phi E z u = x^3 + E.a*x*z^4 + E.b*z^6 := by
    unfold phi
    calc
      _ = x^3 + E.a*x*z^4*(x*u)^2 + E.b*z^6*(x*u)^3 := by ring
      _ = _ := by rw [hx]; ring
  rw [← h1, ← h2]
  exact ⟨congrArg _, (hu.pow 3).mul_left_cancel⟩

private theorem phi_unique [IsLocalRing A] {z u v : A} (hz : ¬ IsUnit z)
    (hu : u = phi E z u) (hv : v = phi E z v) :
    u = v := by
  obtain ⟨a,ha⟩ := phi_sub E z u v
  rw [← hu, ← hv, mul_assoc] at ha
  have hb : IsUnit (1-z*a) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left
      (fun h => hz (isUnit_of_mul_isUnit_left h))
  rw [← sub_eq_zero, ← hb.mul_left_eq_zero]
  rw [mul_sub, mul_one, sub_eq_zero]
  exact ha

end reciprocal

/-! ## Disk point -/

variable [Curve.CoordAPI]

theorem eq_of_Z {P Q : Curve E R} (h : ¬ IsUnit (Curve.Z E P))
    (he : Curve.Z E P = Curve.Z E Q) : P = Q := by
  obtain ⟨hx, hy⟩ := (Curve.coord P).nonunit h
  obtain ⟨hx', hy'⟩ := (Curve.coord Q).nonunit (by rwa [← he])
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hx'
  have : u = v := phi_unique (E := E) h
    ((phi_eq hu).mpr (hy ▸ (Curve.coord P).equation))
    ((phi_eq hv).mpr (by rw [he, ← hy']; exact (Curve.coord Q).equation))
  subst v
  have hX : Curve.X E P = Curve.X E Q :=
    (isUnit_of_mul_isUnit_right (hu ▸ isUnit_one)).mul_right_cancel
      (hu.trans hv.symm)
  exact Curve.ext he hX (by rw [hy, hy', hX])

@[simp]
theorem Z_paramPoint (E : Geo) (R : LR) [Smooth E R] :
    Curve.Z E (paramPoint E R) = (X : R⟦X⟧) := by
  refine Classical.epsilon_spec
    (p := fun p : Curve E (PS R) => Curve.Z E p = (X : R⟦X⟧)) ?_
  obtain ⟨u,hu⟩ := ps_fixed (A := R.car) (phi E X) (phi_sub E X)
  have hc : constantCoeff u = 1 := by
    rw [hu]
    simp [phi]
  have hunit : IsUnit u := by simp [isUnit_iff_constantCoeff,hc]
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp hunit
  rw [mul_comm] at hx
  have hP : Curve.IsCoord E X x (-x) := {
    equation := (phi_eq hx).mp hu
    unit h := by simp [isUnit_iff_constantCoeff] at h
    nonunit _ := ⟨isUnit_iff_exists_inv.mpr ⟨u,hx⟩, rfl⟩
    bad h := (h (Smooth.map E C)).elim
  }
  obtain ⟨p,hp,_,_⟩ := Curve.surj (R := PS R) hP
  exact ⟨p,hp⟩

@[simp]
theorem series_zeta (P : Curve E R) [Smooth E R] :
    series P (zeta P) = X := by
  simp only [series_apply, zeta_apply, arc, add_sub_cancel_left]
  exact Z_paramPoint E R

variable [Smooth E R] {P : Curve E R} {s : Val ((Spec R).prod (Curve E))}

theorem vanishes_zeta_pow_mul {m n : ℕ} :
    Vanishes P (m+n) (zeta P ^ n * s) ↔ Vanishes P m s := by
  rw [vanishes_iff_dvd, vanishes_iff_dvd, map_mul, map_pow, series_zeta,
    add_comm, pow_add]
  constructor
  · rintro ⟨a,ha⟩
    rw [mul_assoc] at ha
    exact ⟨a, X_pow_mul_cancel ha⟩
  · exact mul_dvd_mul dvd_rfl

@[simp]
theorem vanishes_zeta_mul {n : ℕ} :
    Vanishes P (n+1) (zeta P * s) ↔ Vanishes P n s := by
  simpa only [pow_one] using (vanishes_zeta_pow_mul (P := P) (s := s) (m := n) (n := 1))

theorem vanishes_of_zeta_pow (n : ℕ) :
    Vanishes P n (zeta P ^ n * s) := by
  simpa only [zero_add] using (vanishes_zeta_pow_mul (P := P) (s := s) (n := n)).mpr
    Vanishes.depth_zero

end OAI.NumberTheory.BSD.AG.Jet
