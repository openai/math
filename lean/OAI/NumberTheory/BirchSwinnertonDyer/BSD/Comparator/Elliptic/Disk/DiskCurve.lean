module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Disk.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal

/-!
Weierstrass coordinates on the punctured disk detect local minimality.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

namespace Disk

open HahnSeries WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

section triangular

private def Tail (n : ℤ) (x : Laurent p) (P : Prop) :=
  (∀ i, i < n → x.coeff i = 0) ∧ (x ∈ integral p → P)

private theorem tail_zero (n) : Tail n (0 : Laurent p) True :=
  ⟨fun _ _ => rfl, fun _ => trivial⟩

private theorem Tail.step {n m : ℤ} {x y : Laurent p} {P : Prop} (t : Tail n y P)
    (h : Head x m 1) (hx : x ∈ integral p) (a : ℚ_[p]) (l : m < n) :
    Tail m (C a*x + y) (‖a‖ ≤ 1 ∧ P) := by
  have c (i) : (C a*x).coeff i = a*x.coeff i := coeff_single_zero_mul
  refine ⟨fun i lt => ?_, fun g => ?_⟩
  · rw [coeff_add,c,h.lt lt,t.1 _ (lt.trans l),mul_zero,add_zero]
  · have u := integral_iff.mp g m
    rw [coeff_add,c,h.coeff,t.1 _ l,mul_one,add_zero] at u
    refine ⟨u,t.2 ?_⟩
    have := (integral p).sub_mem g ((integral p).mul_mem (integral_C u) hx)
    rwa [add_sub_cancel_left] at this

private theorem curve_integral (W : WeierstrassCurve ℚ_[p]) {x y : Laurent p}
    (hx : Head x (-2) 1) (hy : Head y (-3) 1)
    (xi : x ∈ integral p) (yi : y ∈ integral p)
    (e : (W.map C).toAffine.Equation x y) :
    W.IsIntegral ℤ_[p] := by
  let S := integral p
  have xx : Head (x*x) (-4) 1 := by simpa only [one_mul, Int.reduceAdd] using hx.mul hx
  have xy : Head (x*y) (-5) 1 := by simpa only [one_mul, Int.reduceAdd] using hx.mul hy
  have t := (tail_zero (p := p) 1).step Head.one S.one_mem W.a₆ (by decide)
  have t := t.step hx xi W.a₄ (by decide)
  have t := t.step hy yi (-W.a₃) (by decide)
  have t := t.step xx (S.mul_mem xi xi) W.a₂ (by decide)
  have t := t.step xy (S.mul_mem xi yi) (-W.a₁) (by decide)
  rw [Affine.equation_iff] at e
  change y^2+C W.a₁*x*y+C W.a₃*y = x^3+C W.a₂*x^2+C W.a₄*x+C W.a₆ at e
  obtain ⟨u,v,w,a,b,_⟩ := t.2 (by
    rw [map_neg,map_neg]
    refine Eq.mpr (congrArg (· ∈ integral p) ?_) (S.sub_mem (S.pow_mem yi 2) (S.pow_mem xi 3))
    linear_combination -e)
  rw [norm_neg] at u w
  exact isIntegral_of_exists_lift _ ⟨⟨_,u⟩,rfl⟩ ⟨⟨_,v⟩,rfl⟩ ⟨⟨_,w⟩,rfl⟩
    ⟨⟨_,a⟩,rfl⟩ ⟨⟨_,b⟩,rfl⟩

end triangular

private theorem eq_change {K : Type} [Field K] (W : WeierstrassCurve K)
    (d : VariableChange K) (x y : K)
    (e : W.toAffine.Equation (x*d.u^2+d.r) (y*d.u^3+x*d.s*d.u^2+d.t)) :
    (d • W).toAffine.Equation x y := by
  rw [Affine.equation_iff_variableChange, Affine.equation_zero, ← mul_smul,
    variableChange_a₆]
  refine mul_eq_zero_of_right _ ?_
  let u := x*d.u^2+d.r
  let v := y*d.u^3+x*d.s*d.u^2+d.t
  change W.a₆+u*W.a₄+u^2*W.a₂+u^3-v*W.a₃-v^2-u*v*W.a₁ = 0
  change W.toAffine.Equation u v at e
  rw [Affine.equation_iff] at e
  linear_combination -e

/-- Inferred later by testing on field-valued points.
`τ` doubles exponents. These conditions express:
x is different at t and t², and the triple at t, t², t⁴ is noncollinear. -/
structure Distinct (x y : D p) : Prop where
  xDiff : IsUnit (τ x - x)
  slope : ∃ b, τ y-y = b*(τ x-x) ∧ IsUnit (τ b-b)

private theorem Distinct.scale {x y : D p} (d : Distinct x y) (a : ℚ_[p]) (u : a ≠ 0) :
    Distinct (const p (a^2)*x) (const p (a^3)*y) := by
  obtain ⟨b,h,v⟩ := d.slope
  have unit := (isUnit_iff_ne_zero.mpr u).map (const p)
  constructor
  · rw [map_mul,τ_const,← mul_sub,map_pow]
    exact (unit.pow _).mul d.xDiff
  · refine ⟨const p a*b, ?_, ?_⟩
    · rw [map_mul,map_mul,τ_const,τ_const,← mul_sub,h,map_pow,map_pow]
      ring
    · rw [map_mul,τ_const,← mul_sub]
      exact unit.mul v

private theorem Distinct.normalize {x y : D p} (d : Distinct x y)
    (hx : Head x.val (-2) 1) (hy : Head y.val (-3) 1) :
    ∃ r s t : ℚ_[p], x.val - C r ∈ integral p ∧ y.val - C s*x.val - C t ∈ integral p := by
  obtain ⟨b,h,v⟩ := d.slope
  let X := σ x.val - x.val
  let Y := σ y.val - y.val
  have xy : Y = b.val * X := by
    unfold X Y
    rw [← val_τ, ← val_τ]
    exact congrArg Subtype.val h
  have xh : Head X (-4) 1 := hx.diff (by decide)
  have yh : Head Y (-6) 1 := hy.diff (by decide)
  have bh : Head b.val (-2) 1 := by
    have hh := yh.div xh
    rw [xy,mul_div_cancel_right₀ _ xh.ne,div_one] at hh
    exact hh
  have detect {z : D p} {i} (l : Head (σ z.val-z.val) i 1) (unit : IsUnit (τ z-z)) :
      σ z.val-z.val ∈ integral p := by
    rw [← val_τ] at l ⊢
    exact Head.integral l unit
  have xi := detect xh d.xDiff
  let s := b.val.coeff 0
  have bi : b.val-C s ∈ integral p := drop (detect (bh.diff (by decide)) v)
  refine ⟨_,s,_,drop xi,drop ?_⟩
  rw [map_sub, map_mul, σ_C]
  rw [show σ y.val - C s * σ x.val - (y.val-C s*x.val) = Y - C s * X by unfold X Y; ring,
    xy, ← sub_mul]
  exact (integral p).mul_mem bi xi

section
variable {K F : Type} [Field K] [Field F] {W : WeierstrassCurve K} {i : K →+* F}
  {x y : F}

private theorem eq_translate (e : (W.map i).toAffine.Equation x y) (r s t : K) :
    ((VariableChange.mk 1 r s (t+s*r) • W).map i).toAffine.Equation
      (x-i r) (y-i s*x-i t) := by
  rw [← map_variableChange]
  apply eq_change
  change (W.map i).toAffine.Equation
    ((x-i r)*(i 1)^2+i r)
    ((y-i s*x-i t)*(i 1)^3+(x-i r)*i s*(i 1)^2+i (t+s*r))
  rw [map_one,map_add,map_mul]
  convert! e using 1 <;> ring

private theorem eq_scale (e : (W.map i).toAffine.Equation x y) {a : K} (u : a ≠ 0) :
    ((VariableChange.mk (Units.mk0 _ (inv_ne_zero u)) 0 0 0 • W).map i).toAffine.Equation
      (i (a^2)*x) (i (a^3)*y) := by
  rw [← map_variableChange]
  apply eq_change
  change (W.map i).toAffine.Equation
    ((i (a^2)*x)*(i a⁻¹)^2+i 0)
    ((i (a^3)*y)*(i a⁻¹)^3+(i (a^2)*x)*i 0*(i a⁻¹)^2+i 0)
  have ne : i a ≠ 0 := (map_ne_zero i).mpr u
  rw [map_zero,map_pow,map_pow,map_inv₀]
  convert! e using 1 <;> field_simp <;> ring

end
private theorem improve {x y : D p} (d : Distinct x y)
    (hx : Head x.val (-2) 1) (hy : Head y.val (-3) 1)
    {W : WeierstrassCurve ℚ_[p]}
    (e : (W.map C).toAffine.Equation x.val y.val) :
    ∃ c : VariableChange ℚ_[p], c.u = 1 ∧ (c • W).IsIntegral ℤ_[p] := by
  obtain ⟨r,s,t,X,Y⟩ := d.normalize hx hy
  let c : VariableChange ℚ_[p] := ⟨1,r,s,t+s*r⟩
  refine ⟨c,rfl,curve_integral _ (hx.sub_C _ (by decide))
    ((hy.sub_mul hx _ (by decide)).sub_C _ (by decide)) X Y ?_⟩
  exact eq_translate e r s t

theorem derivative_bound {x y : D p} (d : Distinct x y) {a : ℚ_[p]} (u : a ≠ 0)
    (hx : Head x.val (-2) (a⁻¹^2)) (hy : Head y.val (-3) (a⁻¹^3))
    {W : WeierstrassCurve ℚ_[p]} [W.IsElliptic] (m : W.IsMinimal ℤ_[p])
    (e : (W.map (const p)).toAffine.Equation x y) :
    ‖a‖ ≤ 1 := by
  have el : (W.map C).toAffine.Equation x.val y.val := by
    have z := e.map (D p).subtype
    have g : (D p).subtype.comp (const p) = C := RingHom.ext val_const
    change (W.map ((D p).subtype.comp (const p))).toAffine.Equation x.val y.val at z
    rwa [g] at z
  let c : VariableChange ℚ_[p] := ⟨Units.mk0 _ (inv_ne_zero u), 0, 0, 0⟩
  let X := const p (a^2)*x
  let Y := const p (a^3)*y
  have scale {z : D p} {i : ℤ} {m : ℕ} (h : Head z.val i (a⁻¹^m)) :
      Head (const p (a^m)*z).val i 1 := by
    change Head ((const p (a^m)).val * z.val) i 1
    rw [val_const]
    have := (Head.const (pow_ne_zero m u)).mul h
    rwa [zero_add,← mul_pow,mul_inv_cancel₀ u, one_pow] at this
  have ex : ((c • W).map C).toAffine.Equation X.val Y.val := by
    change ((c • W).map C).toAffine.Equation ((const p (a^2)).val*x.val)
      ((const p (a^3)).val*y.val)
    rw [val_const,val_const]
    exact eq_scale el u
  obtain ⟨g,h,int⟩ := improve (d.scale _ u) (scale hx) (scale hy) ex
  obtain ⟨r,t⟩ := ((minimal_iff _ W).mp m).2 (g*c) (by rwa [mul_smul])
  change algebraMap ℤ_[p] ℚ_[p] r = ((g.u:ℚ_[p])*a⁻¹)⁻¹ at t
  rw [h, Units.val_one, one_mul, inv_inv] at t
  rw [← t]
  exact r.prop

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

@[expose] def Apart (a b : M) := a+b ≠ 0 ∧ a-b ≠ 0

@[expose] def Triple (a b c : M) :=
  Apart a b ∧ Apart a c ∧ Apart b c ∧ Apart (a+b) c

theorem triple_equiv (f : M ≃+ N) (a b c : M) :
    Triple (f a) (f b) (f c) ↔ Triple a b c := by
  simp only [Triple, Apart, ← map_add, ← map_sub, ne_eq, map_eq_zero_iff _ f.injective]
end

/-- Two differences must be nonzero: pair x-difference and triple slope-difference. -/
@[expose] def General {F : Type} [Field F] (x y z u v w : F) :=
  y-x ≠ 0 ∧ ∀ b, v-u = b*(y-x) → w-v = b*(z-y) → False

section
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {F : Type} [Field F] [DecidableEq F] {V : Affine F}
  {x y z u v w : F} {h : V.Nonsingular x u} {k : V.Nonsingular y v}
  {l : V.Nonsingular z w}

private theorem neX (a : Apart (Point.some x u h) (Point.some y v k)) : y ≠ x := by
  intro e
  rcases (X_eq_iff (h₁ := h) (h₂ := k)).mp e.symm with p|p
  · exact a.2 (sub_eq_zero.mpr p)
  · exact a.1 (by rw [p,neg_add_cancel])

omit [DecidableEq F] in
private theorem eval_line (e : V.Equation z w) {b : F} (t : w=b*(z-x)+u) :
    (V.addPolynomial x u b).eval z = 0 := by
  rw [t,equation_iff'] at e
  simpa [addPolynomial, linePolynomial, polynomial, add_mul, add_assoc] using e

theorem general (t : Triple (Point.some x u h) (Point.some y v k) (Point.some z w l)) :
    General x y z u v w := by
  obtain ⟨a,c,d,f⟩ := t
  have e := (neX a).symm
  refine ⟨sub_ne_zero.mpr e.symm, fun b i j => ?_⟩
  have s : V.slope x y u v = b := by
    rw [slope_of_X_ne e, div_eq_iff (sub_ne_zero.mpr e)]
    linear_combination -i
  have g := eval_line l.1 (x := x) (u := u) (b := V.slope x y u v)
    (by rw [s]; linear_combination i+j)
  rw [addPolynomial_slope h.1 k.1 (fun m => e m.1)] at g
  rw [add_of_X_ne e] at f
  simp [sub_eq_zero, neX c, neX d] at g
  exact neX f g

end

private theorem unit_test {R : Type} [CommRing R] {x : R}
    (h : ∀ (F : Type) [Field F] (i : R →+* F), i x ≠ 0) : IsUnit x := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra n
  obtain ⟨M,m,l⟩ := Ideal.exists_le_maximal _ n
  let := Ideal.Quotient.field M
  exact h _ (Ideal.Quotient.mk M)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (l (Ideal.subset_span rfl)))

theorem distinct {x y : D p} (h : ∀ (F : Type) [Field F] (i : D p →+* F),
    General (i x) (i (τ x)) (i (τ (τ x))) (i y) (i (τ y)) (i (τ (τ y)))) :
    Distinct x y := by
  have u : IsUnit (τ x - x) := unit_test fun F _ i => by rw [map_sub]; exact (h F i).1
  obtain ⟨b,e⟩ := u.dvd (a := τ y-y)
  rw [mul_comm] at e
  refine ⟨u,b,e,unit_test fun F _ i z => (h F i).2 (i b) ?_ ?_⟩
  · simpa only [map_sub,map_mul] using congrArg i e
  · rw [map_sub,sub_eq_zero] at z
    rw [← z]
    simpa only [map_sub,map_mul] using congrArg i (congrArg τ e)

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
