module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build.Clearing

/-!
# Reference denominator and monic touch-test

Plug reference/seed **templates** into the real polynomial
denominator. Frequency enters only as τ^13·frequency; the
coefficient of order 13m in τ is monic in frequency since
only the plane term can contribute at degree m.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Place.Voltage ZoomCalc

variable {d : Dim} {k : Kind}

/-- Templates to flesh out a voice to a reference seed.
The axial increments are given here per unit frequency;
the transverse shear is chosen zero. -/
structure Plan (d : Dim) (k : Kind) where
  curve : d.Leg k → Song.Line Glass.Recipe
  axial : d.Leg k → ℝ

abbrev Double := Polynomial Input

section
open Polynomial

def zeta : Double := X^13 * C X

def Weighted (p : Double) : Prop :=
  ∀ i j, i < 13*j → (p.coeff i).coeff j = 0

namespace Weighted
variable {p q : Double}

lemma add (hp : Weighted p) (hq : Weighted q) : Weighted (p+q) := by
  intro i j h
  rw [coeff_add, coeff_add, hp i j h, hq i j h, zero_add]

lemma mul (hp : Weighted p) (hq : Weighted q) : Weighted (p*q) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro u hu
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro v hv
  rw [Finset.mem_antidiagonal] at hu hv
  by_cases h' : u.1 < 13*v.1
  · rw [hp _ _ h', zero_mul]
  · rw [hq u.2 v.2 (by omega), mul_zero]

lemma const (r : _) : Weighted (C (C r)) := by
  intro i j h
  have hj : j ≠ 0 := by omega
  rw [coeff_C]
  split
  · rw [coeff_C, ite_eq_right hj]
  · exact coeff_zero _

lemma zero : Weighted 0 := by simpa using const 0

lemma tau : Weighted X := by
  intro i j h
  have hj : j ≠ 0 := by omega
  rw [coeff_X]
  split
  · simp [coeff_one, hj]
  · exact coeff_zero _

lemma axial : Weighted zeta := by
  intro i j h
  rw [zeta, coeff_mul_C, coeff_X_pow]
  split
  · rw [one_mul, coeff_X, ite_eq_right (by omega)]
  · rw [zero_mul, coeff_zero]

lemma monic (hp : Weighted p) (m : ℕ) :
    ((zeta^m + X*p).coeff (13*m)).Monic := by
  have he (j : ℕ) (hj : m ≤ j) : ((X*p).coeff (13*m)).coeff j = 0 := by
    cases h : 13*m with
    | zero => rw [coeff_X_mul_zero, coeff_zero]
    | succ i => rw [coeff_X_mul]; exact hp _ _ (by omega)
  rw [coeff_add, zeta, mul_pow (X^13 : Double) (C X) m, ← pow_mul, ← map_pow, coeff_mul_C, coeff_X_pow, ite_eq_left rfl,
    one_mul]
  apply monic_of_natDegree_le_of_coeff_eq_one m
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_add, he j hj.le, add_zero, coeff_X_pow, ite_eq_right hj.ne']
  · rw [coeff_add, he m le_rfl, add_zero, coeff_X_pow, ite_eq_left rfl]

end Weighted

def real : ℝ →+* Double := C.comp (C.comp MvPolynomial.C)

def stops (P : Plan d k) (fuel : Fuel d k) (v : d.Voice k ℝ) :
    Knob d k → Double
  | .dial .tau => X
  | .dial (.velocity c) => real (refSample v c)
  | .dial (.curve i r u) =>
    if 1 ≤ r ∧ r ≤ 10*d.freq then C (C ((P.curve i r).coeff u)) else 0
  | .dial (.shearA i) => zeta * real (P.axial i)
  | .dial (.shearX _) => 0
  | .germ u => C (C (MvPolynomial.X u))
  | .zeta => zeta
  | .reciprocal => real (refSlot fuel v none)
end

open MvPolynomial
variable {fuel : Fuel d k} {v : d.Voice k ℝ}

lemma Weighted.stable (P : Plan d k) (p : Piece d k) :
    Weighted (eval₂Hom real (stops P fuel v) p) := by
  have cr (a : ℝ) : Weighted (real a) := const _
  induction p using induction_on with
  | C a => rw [eval₂Hom_C]; exact cr _
  | add _ _ h j => rw [map_add]; exact h.add j
  | mul_X _ x h =>
    rw [map_mul, eval₂Hom_X']
    apply h.mul
    cases x with
    | germ => exact const _
    | reciprocal => exact cr _
    | zeta => exact axial
    | dial i =>
      cases i with
      | tau => exact tau
      | velocity => exact cr _
      | shearA => exact axial.mul (cr _)
      | shearX => exact zero
      | curve => rw [stops]; split; exact const _; exact zero

def ref (D : Divisor fuel v) (P : Plan d k) : Double :=
  eval₂Hom real (stops P fuel v) D.val

lemma ref_monic (D : Divisor fuel v) (P : Plan d k) :
    ((ref D P).coeff (13*D.m)).Monic := by
  have hp : eval₂Hom real (stops P fuel v) (rename Knob.slot D.plane) = 1 := by
    rw [coe_eval₂Hom, eval₂_rename,
      show stops P fuel v ∘ Knob.slot = real ∘ refSlot fuel v by funext x; cases x <;> rfl,
      ← eval₂_comp, D.good, map_one]
  simp only [ref, Divisor.val, map_add, map_mul, hp, one_mul, map_pow, map_mul,
    eval₂Hom_X', eval₂Hom_X']
  exact (Weighted.stable _ _).monic _

def test (D : Divisor fuel v) (P : Plan d k) : Touch.Test :=
  ⟨_, ref_monic D P⟩

/-! ## Evaluation in actual Zoom -/

variable [Zoom]

def voice (v : d.Voice k ℝ) : d.Voice k K where
  x i := K.real (v.x i)
  z i := K.real (v.z i)
  w j i := K.real (v.w j i)

variable [Request] [Design]

def seed (v : dims.Voice k ℝ) (P : Plan dims k)
    (g : Touch.GermVar → K) (ξ : K) : Tempest.Seed k where
  toVoice := voice v
  curve i r := map (aeval g).toRingHom (P.curve i r)
  shearA i := ξ * K.real (P.axial i)
  shearX _ := 0

variable (gas : Fuel dims k) (w : dims.Voice k ℝ) (P : Plan dims k)
  (g : Touch.GermVar → K) (ξ τ : K)

lemma sample_seed :
    sample (seed w P g ξ).strike = K.real ∘ refSample w := by
  funext ⟨i, j⟩
  fin_cases j <;> rfl

lemma fuel_seed :
    aeval (sample (seed w P g ξ).strike) gas = K.real (eval (refSample w) gas) := by
  rw [sample_seed]
  exact (eval₂_comp K.real _ _).symm

lemma ref_eval (D : Divisor gas w) :
    ((ref D P).map (Rotor.inst g ξ)).eval τ =
      aeval (setting gas g τ ξ (seed w P g ξ).strike) D.val := by
  let h := Polynomial.eval₂RingHom (Rotor.inst g ξ) τ
  have hc (p : Glass.Recipe) :
      h (Polynomial.C (Polynomial.C p)) = aeval g p := by simp [h, Rotor.inst]
  have hr (r : ℝ) : h (real r) = K.real r :=
    (hc _).trans (aeval_C ..)
  have hx : h Polynomial.X = τ := by simp [h]
  have hz : h zeta = τ^13 * ξ := by
    rw [zeta, map_mul, map_pow, hx]
    simp [h, Rotor.inst]
  rw [ref, Polynomial.eval_map]
  change h _ = _
  refine (map_eval₂Hom (R := ℝ) (S₁ := Double) (S₂ := K) real _ h D.val).trans ?_
  rw [aeval_eq_eval₂Hom, show h.comp real = algebraMap ℝ K from RingHom.ext hr]
  congr 2
  funext x
  cases x with
  | germ => rw [stops, hc, aeval_X, setting]
  | reciprocal => rw [stops, hr, refSlot, map_inv₀, setting, fuel_seed]
  | zeta => exact hz
  | dial i =>
    cases i with
    | tau => exact hx
    | velocity c =>
      rw [stops, hr]
      exact (congrFun (sample_seed w P g ξ) c).symm
    | shearA =>
      rw [stops, map_mul, hz, hr, mul_assoc]
      rfl
    | shearX =>
      rw [stops, map_zero]
      exact (mul_zero _).symm
    | curve i r u =>
      rw [stops]
      change h (if _ then _ else _) =
        if 1 ≤ r ∧ r ≤ 10*dims.freq then
          (map (aeval g).toRingHom (P.curve i r)).coeff u else 0
      split
      · rw [hc, coeff_map]; rfl
      · rw [map_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build
