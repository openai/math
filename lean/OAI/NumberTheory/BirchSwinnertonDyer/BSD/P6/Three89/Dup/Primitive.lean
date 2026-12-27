module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.NormNum.Prime


set_option autoImplicit false
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup

open WeierstrassCurve WeierstrassCurve.Affine

section
variable {R : Type} [CommRing R]

def g (A D : R) := 4*A^3 + 4*A^2*D - 8*A*D^2 + D^3

def m (A D : R) := A^4 + 4*A^2*D^2 - 2*A*D^3 + 3*D^4

def r (A D : R) := 3*A^2 + 2*A*D - 2*D^2

lemma m_eq (A D : R) :
    m A D = r A D ^ 2 - (2*A+D)*g A D := by
  unfold m r g
  ring

end

section
variable {K : Type} [Field K]

structure Shape (W : Affine K) (d : K) : Prop where
  ne : d ≠ 0
  a1 : W.a₁ = 0
  a2 : W.a₂ = d
  a4 : W.a₄ = -2*d^2
  a6 : W.a₃^2 + 4*W.a₆ = d^3

variable {W : Affine K} {x y d A D : K}

namespace Shape

lemma eqn (s : Shape W d) (h : W.Nonsingular x y) :
    (y - W.negY x y)^2 = g x d := by
  have he := (equation_iff _ _).mp h.1
  rw [s.a1,s.a2,s.a4] at he
  rw [negY,s.a1,g]
  linear_combination 4*he + s.a6

variable [DecidableEq K]

lemma dbl (s : Shape W d) (h : W.Nonsingular x y) (hg : g x d ≠ 0) :
    ∃ x' y' h',
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧
      x' * g x d = m x d := by
  have eq := s.eqn h
  have ht : y - W.negY x y ≠ 0 := by simpa [← eq] using hg
  refine ⟨_, _, _, Point.add_self_of_Y_ne (sub_ne_zero.mp ht), ?_⟩
  rw [addX, slope_of_Y_ne rfl (sub_ne_zero.mp ht), s.a1,s.a2,s.a4,m_eq,←eq,r]
  field_simp
  ring

lemma dbl_zero (s : Shape W d) (h : W.Nonsingular x y) (hg : g x d = 0) :
    Point.some x y h + Point.some x y h = 0 := by
  rw [← s.eqn h] at hg
  exact Point.add_self_of_Y_eq (by simpa [sub_eq_zero] using hg)

end Shape

lemma g_scale (e : x * D = d * A) : g x d * D^3 = d^3 * g A D := by
  calc
    _ = g (x * D) (d * D) := by unfold g; ring
    _ = _ := by rw [e]; unfold g; ring

lemma m_scale (e : x * D = d * A) : m x d * D^4 = d^4 * m A D := by
  calc
    _ = m (x * D) (d * D) := by unfold m; ring
    _ = _ := by rw [e]; unfold m; ring

lemma Shape.scale_dbl [DecidableEq K] (s : Shape W d) (h : W.Nonsingular x y)
    (e : x * D = d * A) (hg : g A D ≠ 0) :
    ∃ x' y' h',
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧
      x' * (D * g A D) = d * m A D := by
  have h3 := pow_ne_zero 3 s.ne
  have hg' := (g_scale e).trans_ne (mul_ne_zero h3 hg)
  obtain ⟨x',y',h',ep,em⟩ := s.dbl h (left_ne_zero_of_mul hg')
  refine ⟨_,_,_,ep,mul_left_cancel₀ h3 ?_⟩
  linear_combination -x'*D*(g_scale e) + D^4*em + m_scale e

end

section Arithmetic

private lemma discr (A D : ℤ) :
    ∃ a b, 389*D^6 = a*r A D ^ 2 + b*g A D := by
  refine ⟨16*(3*A+D)^2 - 64*r A D,
    -16*(3*A+D)^3 + 72*(3*A+D)*r A D - 27*g A D, ?_⟩
  unfold r g
  ring

variable {A D d : ℤ}

lemma m_gt (A) (hD : D ≠ 0) : 1 < m A D := by
  have h : (0 : ℤ) < D^4 := by positivity
  unfold m
  linarith [sq_nonneg (A*D), sq_nonneg ((A-D)*D), sq_nonneg (A^2)]

lemma primitive (pr : IsCoprime A D) (hD : D ≠ 0)
    (hd : IsCoprime 389 d) (hs : IsSquare (d^3 * D * g A D)) :
    IsCoprime (m A D) (D * g A D) := by
  have hm : IsCoprime (m A D) D := by
    rw [show m A D = A^4 + D * (4*A^2*D - 2*A*D^2 + 3*D^3) by unfold m; ring]
    exact pr.pow_left.add_mul_left_left _
  apply hm.mul_right
  apply isCoprime_of_prime_dvd (fun h => by linarith [m_gt A hD,h.1])
  intro p hp pm pg
  have pD : IsCoprime p D := hm.of_isCoprime_of_dvd_left pm
  have pr' : p ∣ r A D := hp.dvd_of_dvd_pow (n := 2) <| by
    rw [← sub_add_cancel (r A D ^ 2) ((2*A+D)*g A D), ← m_eq]
    exact dvd_add pm (dvd_mul_of_dvd_right pg _)
  obtain ⟨a,b,e⟩ := discr A D
  have pd : IsCoprime p d := by
    apply hd.of_isCoprime_of_dvd_left
    apply (pD.pow_right (n := 6)).dvd_of_dvd_mul_right
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow pr' (by decide)) _) (dvd_mul_of_dvd_right pg _)
  obtain ⟨t,ht⟩ := hs
  have pt : p ∣ t := hp.dvd_of_dvd_pow (n := 2) <| by
    rw [pow_two, ← ht]
    exact dvd_mul_of_dvd_right pg _
  have pg2 : p^2 ∣ g A D := by
    apply ((pd.pow_right (n := 3)).mul_right pD).pow_left.dvd_of_dvd_mul_left
    rw [ht,pow_two]
    exact mul_dvd_mul pt pt
  have h389 : Prime (389:ℤ) := by norm_num
  apply hp.not_isUnit
  apply h389.squarefree
  rw [←pow_two]
  apply (pD.pow_right (n := 6)).pow_left.dvd_of_dvd_mul_right
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pr' _) _) (dvd_mul_of_dvd_right pg2 _)

variable {W : Affine ℚ} {T : W.Point}

structure Rep (d : ℤ) (T : W.Point) (A D : ℤ) : Prop where
  nz : D ≠ 0
  cop : IsCoprime A D
  eqn : ∃ x y h, T = Point.some x y h ∧ x * D = d * (A : ℚ)

lemma Rep.dbl (rep : Rep d T A D) (s : Shape W ↑d) (hd : IsCoprime 389 d) :
    Rep d (T+T) (m A D) (D * g A D) := by
  obtain ⟨x,y,h,rfl,e⟩ := rep.eqn
  have cg : (↑(g A D) : ℚ) = g (A : ℚ) D := by simp [g]
  have pr := primitive rep.cop rep.nz hd (Rat.isSquare_intCast_iff.mp <| by
    refine ⟨(y - W.negY x y)*D^2, ?_⟩
    push_cast
    rw [cg]
    linear_combination -(D:ℚ)*(g_scale e) - (D:ℚ)^4*(s.eqn h))
  have ne : D * g A D ≠ 0 := by
    intro hn
    rw [hn] at pr
    have := m_gt A rep.nz
    rcases Int.isUnit_iff.mp (pr.isUnit_of_dvd (dvd_zero _)) with p|p <;> omega
  refine ⟨ne,pr,?_⟩
  push_cast
  rw [cg,show (↑(m A D) : ℚ) = m (A : ℚ) D by simp [m]]
  exact s.scale_dbl h e (by rw [←cg]; exact_mod_cast right_ne_zero_of_mul ne)

lemma exists_rep (s : Shape W ↑d) (hT : T ≠ 0) :
    ∃ A D, 0 < D ∧ Rep d T A D := by
  cases T with
  | zero => exact False.elim (hT rfl)
  | some x y h =>
    let z := x / (d:ℚ)
    have hp := z.den_pos
    refine ⟨_,_,by positivity,by positivity,z.isCoprime_num_den,x,y,h,rfl,?_⟩
    push_cast
    have e : (z.num : ℚ) / z.den = x / d := z.num_div_den
    rw [mul_comm (d:ℚ)]
    exact (div_eq_div_iff s.ne (by positivity)).mp e.symm

end Arithmetic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup
