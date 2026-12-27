module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
Points of a singular Weierstrass cubic over a finite field.
Useful for comparing point counts with additive/multiplicative reduction
tests in Mathlib.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open WeierstrassCurve

structure Singular {F : Type*} [Field F] (W : WeierstrassCurve F) (x y : F) : Prop where
  eqn' : y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) = 0
  dx : W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄) = 0
  dy : 2*y + W.a₁*x + W.a₃ = 0

namespace Singular

variable {F : Type*} [Field F] {W : WeierstrassCurve F} {x y : F}
variable (h : Singular W x y)

theorem iff_equation : Singular W x y ↔
    W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a, fun h => h.2.elim (· b) (· c)⟩
  · rintro ⟨a,h⟩
    push Not at h
    exact ⟨a,(h a).1,(h a).2⟩

private def nodeZero (W : WeierstrassCurve F) :=
  W.a₃ = 0 ∧ W.a₄ = 0 ∧ W.a₆ = 0

private theorem shift : Singular W x y ↔ nodeZero (VariableChange.mk 1 x 0 y • W) := by
  rw [iff_equation, Affine.equation_iff_variableChange,
    Affine.nonsingular_iff_variableChange, Affine.equation_zero, Affine.nonsingular_zero]
  unfold nodeZero
  tauto

private theorem of_change (C : VariableChange F) (h : nodeZero (C • W)) :
    Singular W C.r C.t := by
  simp [nodeZero, variableChange_a₃, variableChange_a₄, variableChange_a₆] at h
  obtain ⟨e,f,g⟩ := h
  constructor
  · linear_combination -g
  · linear_combination -C.s*e - f
  · linear_combination e

private theorem change (W : WeierstrassCurve F) (hW : W.Δ = 0) (C : VariableChange F)
    (h : (C • W).Δ = 0 → ∃ x y, Singular (C • W) x y) :
    ∃ x y, Singular W x y := by
  obtain ⟨x,y,h⟩ := h (by rw [variableChange_Δ, hW, mul_zero])
  rw [shift, ← mul_smul] at h
  exact ⟨_,_,of_change _ h⟩

private theorem short (W : WeierstrassCurve F) [W.IsShortNF]
    (t : (2:F) ≠ 0) (u : (3:F) ≠ 0) (h : W.Δ = 0) :
    ∃ x y, Singular W x y := by
  rw [Δ_of_isShortNF] at h
  have nz : (-16:F) ≠ 0 := by rw [show (16:F) = 2^4 by ring]; exact neg_ne_zero.mpr (pow_ne_zero _ t)
  replace h := (mul_eq_zero.mp h).resolve_left nz
  by_cases a : W.a₄ = 0
  · rw [a, show (27:F) = 3^3 by ring] at h
    simp [u] at h
    exact ⟨0,0,by constructor <;> simp [a,h]⟩
  let x := -3 * W.a₆ / (2*W.a₄)
  have ex : x * (2*W.a₄) = -3 * W.a₆ := div_mul_cancel₀ _ (mul_ne_zero t a)
  have hx : 3*x^2 + W.a₄ = 0 := by
    unfold x
    field_simp
    linear_combination h
  refine ⟨x,0, ?_⟩
  constructor <;> simp [hx]
  apply (mul_eq_zero.mp ?_).resolve_left u
  linear_combination -x*hx - ex

private theorem three_short [Finite F] [CharP F 3] (W : WeierstrassCurve F)
    [W.IsShortNF] (h : W.Δ = 0) : ∃ x y, Singular W x y := by
  have t : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
  rw [Δ_of_isShortNF_of_char_three] at h
  simp at h
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (frobenius F 3).injective (-W.a₆)
  rw [frobenius_def] at hx
  exact ⟨x,0,by constructor <;> simp [t,h,hx]⟩

private theorem three [Finite F] [CharP F 3] (W : WeierstrassCurve F)
    (hw : W.IsCharThreeNF) (h : W.Δ = 0) : ∃ x y, Singular W x y := by
  cases hw with
  | of_j_eq_zero => exact three_short W h
  | of_j_ne_zero =>
    have d := h
    rw [Δ_of_isCharThreeJNeZeroNF_of_char_three] at d
    simp at d
    rcases d with a|b
    · have : W.IsShortNF := ⟨by simp,a,by simp⟩
      exact three_short W h
    · exact ⟨0,0,by constructor <;> simp [b]⟩

private theorem two [Finite F] [CharP F 2] (W : WeierstrassCurve F)
    (hw : W.IsCharTwoNF) (h : W.Δ = 0) : ∃ x y, Singular W x y := by
  cases hw with
  | of_j_ne_zero =>
    rw [Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
    exact ⟨0,0,by constructor <;> simp [h]⟩
  | of_j_eq_zero =>
    rw [Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    simp at h
    have s := Finite.surjective_of_injective (frobenius F 2).injective
    obtain ⟨x,hx⟩ := s (-W.a₄)
    obtain ⟨y,hy⟩ := s (x^3 + W.a₄*x + W.a₆)
    rw [frobenius_def] at hx hy
    have t : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have u : (3:F) = 1 := by linear_combination t
    exact ⟨x,y,by constructor <;> simp [h,t,u,hx,hy]⟩

theorem exists_of_bad [Finite F] (h : W.Δ = 0) : ∃ x y, Singular W x y := by
  by_cases t : (2:F) = 0
  · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero (by decide)).2 (by simpa)
    obtain ⟨C,hC⟩ := W.exists_variableChange_isCharTwoNF
    exact change W h C (two _ hC)
  by_cases u : (3:F) = 0
  · have : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide)).2 (by simpa)
    obtain ⟨C,hC⟩ := W.exists_variableChange_isCharThreeNF
    exact change W h C (three _ hC)
  let := invertibleOfNonzero t
  let := invertibleOfNonzero u
  obtain ⟨C,hC⟩ := W.exists_variableChange_isShortNF
  exact change W h C (short _ t u)

/-- Tangent cone on the line of slope m through (x,y). -/
def tangent (W : WeierstrassCurve F) (x m : F) :=
  m^2 + W.a₁*m - (W.a₂+3*x)

include h

private theorem x_eq {x' y' : F} (h' : Singular W x' y') : x' = x := by
  rw [← sub_eq_zero, ← pow_eq_zero_iff (by decide : 3 ≠ 0)]
  linear_combination 2*h'.eqn' - 2*h.eqn' - (x'-x)*h'.dx - (x'-x)*h.dx -
    (y'-y)*h'.dy - (y'-y)*h.dy

private theorem x_ne {x' y' : F} (h' : W.toAffine.Nonsingular x' y') : x' ≠ x := by
  rintro rfl
  have e := (Affine.equation_iff' _ _).mp h'.1
  have : y' = y := by
    rw [← sub_eq_zero, ← pow_eq_zero_iff (by decide : 2 ≠ 0)]
    linear_combination e - h.eqn' - (y'-y)*h.dy
  rw [this] at h'
  exact (iff_equation.mp h).2 h'

private theorem nonsingular (d m : F) (hd : d ≠ 0) :
    W.toAffine.Nonsingular (x+d) (y+m*d) ↔ tangent W x m = d := by
  have f : W.toAffine.Nonsingular (x+d) (y+m*d) ↔ W.toAffine.Equation (x+d) (y+m*d) := by
    refine ⟨(·.1), fun e => ?_⟩
    by_contra n
    have := h.x_eq (iff_equation.mpr ⟨e,n⟩)
    simp [hd] at this
  rw [f, Affine.equation_iff']
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_left (pow_ne_zero 2 hd)]
  unfold tangent toAffine
  refine eq_iff_iff.mp ?_
  congr 1
  linear_combination h.eqn' + d*h.dx + (m*d)*h.dy

private def slopes : Option {m // tangent W x m ≠ 0} → W.toAffine.Point
  | none => .zero
  | some ⟨m,hm⟩ => .some _ _ ((h.nonsingular _ m hm).2 rfl)

private theorem bijective_slopes : Function.Bijective h.slopes := by
  constructor
  · rintro (_|⟨m,hm⟩) (_|⟨n,hn⟩) e
    · rfl
    · cases e
    · cases e
    obtain ⟨a,b⟩ := Affine.Point.some.inj e
    rw [add_left_cancel a] at b
    cases mul_right_cancel₀ hn (add_left_cancel b)
    rfl
  · rintro (_|⟨p,q,hp⟩)
    · exact ⟨none,rfl⟩
    let d := p-x
    let m := (q-y)/d
    have hd : d ≠ 0 := sub_ne_zero.mpr (h.x_ne hp)
    have e : x+d = p := add_sub_cancel _ _
    have f : y+m*d = q := by rw [div_mul_cancel₀ _ hd, add_sub_cancel]
    have g := (h.nonsingular d m hd).1 (by rw [e,f]; exact hp)
    refine ⟨some ⟨m, by rwa [g]⟩, ?_⟩
    rw [slopes]
    congr
    · rwa [g]
    · rwa [g]

theorem card_points [Finite F] :
    Nat.card W.toAffine.Point + Nat.card {m // tangent W x m = 0} = Nat.card F + 1 := by
  classical
  let := Fintype.ofFinite F
  rw [← Nat.card_congr (Equiv.ofBijective _ h.bijective_slopes)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  have := Fintype.card_congr (Equiv.sumCompl (fun m => tangent W x m = 0))
  rw [Fintype.card_sum] at this
  rw [← this]
  rw [add_comm (_+1), add_assoc]

theorem constants :
    W.c₄ = (W.a₁^2 + 4*(W.a₂+3*x))^2 ∧ x*W.c₄ = 18*W.b₆-W.b₂*W.b₄ := by
  obtain ⟨a,b,c⟩ := shift.mp h
  have d : (VariableChange.mk 1 x 0 y • W).b₄ = 0 := by simp [b₄,a,b]
  have e : (VariableChange.mk 1 x 0 y • W).b₆ = 0 := by simp [b₆,a,c]
  simp [variableChange_b₄,variableChange_b₆] at d e
  constructor
  · unfold c₄
    rw [show W.a₁^2+4*(W.a₂+3*x)=W.b₂+12*x by unfold b₂; ring]
    linear_combination -24*d
  · unfold c₄
    linear_combination (W.b₂+12*x)*d - 18*e

omit h in
private theorem double_root [Finite F] (a b : F) (hd : a^2 + 4*b = 0) :
    ∃ r : F, a = -2*r ∧ b = -r^2 := by
  by_cases t : (2:F) = 0
  · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero (by decide)).2 (by simpa)
    obtain ⟨r,e⟩ := Finite.surjective_of_injective (frobenius F 2).injective (-b)
    rw [frobenius_def] at e
    rw [show (4:F)=2*2 by ring] at hd
    simp [t] at hd
    exact ⟨r,by simp [hd,t,e]⟩
  · refine ⟨-a/2, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination hd

theorem card_additive [Finite F] (hc : W.c₄ = 0) :
    Nat.card {m // tangent W x m = 0} = 1 := by
  rw [h.constants.1, pow_eq_zero_iff (by decide)] at hc
  obtain ⟨r,a,b⟩ := double_root _ _ hc
  have eq (m : F) : tangent W x m = 0 ↔ m = r := by
    rw [show tangent W x m = (m-r)^2 by unfold tangent; rw [a,b]; ring]
    simp [sub_eq_zero]
  let : Unique {m // tangent W x m = 0} :=
    ⟨⟨⟨r, (eq r).mpr rfl⟩⟩, fun m => Subtype.ext ((eq m.val).mp m.property)⟩
  exact Nat.card_unique

theorem card_multiplicative (hc : W.c₄ ≠ 0)
    (hm : ∃ m, tangent W x m = 0) :
    Nat.card {m // tangent W x m = 0} = 2 := by
  obtain ⟨m,hm⟩ := hm
  let n := -W.a₁-m
  have e : W.c₄ = ((m-n)^2)^2 := by
    rw [h.constants.1]
    congr 1
    unfold n
    unfold tangent at hm
    linear_combination -4*hm
  have mn : m ≠ n := sub_ne_zero.mp (fun z => hc (by simp [e,z]))
  have r (p : F) : tangent W x p = 0 ↔ p = m ∨ p = n := by
    rw [show tangent W x p = (p-m)*(p-n) from ?_]
    · simp [sub_eq_zero]
    unfold n
    unfold tangent at *
    linear_combination hm
  apply Nat.card_eq_two_iff.mpr
  refine ⟨⟨m,hm⟩, ⟨n,(r n).mpr (.inr rfl)⟩, by simpa, ?_⟩
  ext ⟨p,hp⟩
  simpa using (r p).mp hp

open Polynomial

/-- Test polynomial for split multiplicative reduction. -/
@[expose] def test {R : Type*} [CommRing R] (W : WeierstrassCurve R) :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

theorem splits_iff (hc : W.c₄ ≠ 0) : (test W).Splits ↔ ∃ m, tangent W x m = 0 := by
  have e : test W = C W.c₄ * (X^2 + C W.a₁*X - C (W.a₂+3*x)) := by
    unfold test
    rw [show 54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ = W.c₄*(W.a₂+3*x) by
      linear_combination -3*h.constants.2, map_mul, map_mul]
    ring
  rw [e]
  constructor
  · intro hs
    have d : degree (X^2 + C W.a₁*X - C (W.a₂+3*x)) = 2 := by compute_degree!
    obtain ⟨m,hm⟩ := hs.exists_eval_eq_zero (by rw [degree_mul, degree_C hc, d]; decide)
    exact ⟨m,by simpa [hc,tangent] using hm⟩
  · rintro ⟨m,hm⟩
    have f : W.a₂+3*x = m^2 + W.a₁*m := (sub_eq_zero.mp hm).symm
    rw [show X^2+C W.a₁*X-C (W.a₂+3*x) = (X-C m)*(X-C (-W.a₁-m)) by
      rw [f]; simp only [map_add,map_neg,map_sub,map_mul,map_pow]; ring]
    exact (Splits.C _).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))

end Singular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
