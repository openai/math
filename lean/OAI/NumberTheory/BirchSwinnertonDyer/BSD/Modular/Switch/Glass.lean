module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Data.Rat.Cast.Lemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# The beacon property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset

namespace BSD.Modular.Switch

/-- Function-field data used to produce beacons. The auxiliary curve `D` has
nonconstant j and all its torsion is defined over `K`. Identities among
its torsion coordinates produce points on the target curve whose
x-coordinates lie outside the constant field `k`. For the constructions
and their sources, see [`Brief.ShortList.lit`](Palette.lean). -/
structure Glass (K : Type) [Field K] [CharZero K] where
  k : Subfield K
  /-- The constant subfield is relatively algebraically closed. -/
  trans : ∀ x : K, x ∉ k → Transcendental k x
  roots : ∀ n : ℕ, 0 < n → ∃ z : K, IsPrimitiveRoot z n
  D : Brief K
  generic : D.j ∉ k
  full : ∀ n : ℕ, 0 < n → ∃ e : (Fin 2 → ZMod n) →+ D.Pt, Function.Injective e

/-- A short equation admits a beacon: a nonconstant point. -/
def Glass.Lit {K : Type} [Field K] [CharZero K] (G : Glass K) (a b : K) : Prop :=
  ∃ x y : K, x ∉ G.k ∧ y^2 = x^3 + a*x+b

/-- Admitting a beacon on E whenever the function-field data are given. -/
def Brief.Lit (E : Brief ℚ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (G : Glass K), G.Lit E.a E.b

namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

lemma j_trans : Transcendental G.k G.D.j := G.trans _ G.generic

lemma mem_of_sq {x : K} (h : x^2 ∈ G.k) : x ∈ G.k := by
  by_contra n
  generalize e : x^2 = y at h
  splash [] marking (G.k,x,G.trans x n) [y := h] using [e]

include G

lemma root_neg_one : ∃ i : K, i^2 = -1 := by
  obtain ⟨i,h⟩ := G.roots 4 (by decide)
  have e : IsPrimitiveRoot (i^2) 2 := h.pow (by decide) rfl
  refine ⟨i, ?_⟩
  splash [i] using [e.pow_eq_one, e.ne_one (by decide)]

/-- The square root of n via pairing in ∏(1-ζ)
over nonidentity (2n)-th roots (with n positive). -/
lemma root_nat (n : ℕ) : IsSquare (n : K) := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨z,h⟩ := G.roots ((n+1)*4) (by omega)
    have h₁ : IsPrimitiveRoot (z^2) (n+1+n+1) :=
      h.pow (by omega) (by omega)
    have h₂ : z^(n+1+n+1) = -1 := by
      have e : IsPrimitiveRoot (z^(n+1+n+1)) 2 :=
        h.pow (by omega) (by omega)
      splash [z^(n+1+n+1)] using [e.pow_eq_one,e.ne_one (by decide)]
    have m : (z^2)^(n+1) = -1 := by
      rw [← pow_mul, show 2*(n+1) = n+1+n+1 by omega, h₂]
    obtain ⟨i,hi⟩ := G.root_neg_one
    let lo j := z^(j+1)
    let hi' j := z^(n+1+(n-1-j)+1)
    let R := ∏ j ∈ range n, (1-(lo j)^2)*(1-(hi' j)^2)
    have e := h₁.prod_one_sub_pow_eq_order
    rw [prod_range_add, prod_range_succ,m,
      ← prod_range_reflect (fun j => 1-(z^2)^(n+1+j+1))] at e
    have hr : R * (1 - -1) = (n+1+n+1 : K) := by
      push_cast at e
      unfold R
      rw [prod_mul_distrib,mul_right_comm]
      simpa only [lo,hi',pow_right_comm z _ 2] using e
    rw [Nat.cast_succ,show (n+1 : K) = R by splash [R,(n:K)] using [hr]]
    refine ⟨∏ j ∈ range n, i * (lo j + hi' j), ?_⟩
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hp : lo j * hi' j = -1 := by
      simp only [lo,hi',← pow_add]
      rw [← h₂]
      congr 1
      simp only [mem_range] at hj
      omega
    splash [lo j,hi' j,i] using [hi,hp]

lemma root_int (n : ℤ) : IsSquare (n : K) := by
  cases n with
  | ofNat n => simpa using G.root_nat n
  | negSucc n =>
    obtain ⟨i,h⟩ := G.root_neg_one
    have : IsSquare (-1 : K) := ⟨i,by rw [← h,sq]⟩
    simpa using this.mul (G.root_nat (n+1))

lemma root_rat (r : ℚ) : ∃ z : K, z^2 = r ∧ z ∈ G.k := by
  have : IsSquare (r : K) := by
    rw [Rat.cast_def]
    exact (G.root_int _).div (G.root_nat _)
  obtain ⟨z,h⟩ := this.exists_sq
  exact ⟨z,h.symm,G.mem_of_sq (by rw [← h]; exact SubfieldClass.ratCast_mem _ _)⟩

lemma j_ne : G.D.j ≠ 0 := fun h => G.generic (by rw [h]; exact G.k.zero_mem)
lemma j_ne' : G.D.j ≠ 1728 := fun h => G.generic (by rw [h]; exact ofNat_mem ..)

variable {G}

/-- Transport along a constant scaling. -/
lemma Lit.scale {a b a' b' : K} (h : G.Lit a b) {u : K}
    (hu : u ≠ 0) (hm : u ∈ G.k)
    (ha : a' = u^4*a) (hb : b' = u^6*b) : G.Lit a' b' := by
  obtain ⟨x,y,n,e⟩ := h
  subst a'; subst b'
  refine ⟨u^2*x,u^3*y,fun c => n ?_,?_⟩
  · rw [← mul_div_cancel_left₀ x (pow_ne_zero 2 hu)]
    exact G.k.div_mem c (G.k.pow_mem hm 2)
  · rw [mul_pow,e]; ring

end Glass

namespace Brief

variable {K : Type*} [Field K]

lemma a_ne {E : Brief K} (h : E.j ≠ 0) : E.a ≠ 0 := by
  intro e
  apply h
  simp [j,e]

lemma b_ne {E : Brief K} (h : E.j ≠ 1728) : E.b ≠ 0 := by
  intro e
  apply h
  rw [j,div_eq_iff E.hΔ,e]
  ring

lemma twist [CharZero K] {E B : Brief K}
    (e : E.j = B.j) (h : E.j ≠ 0) (h' : E.j ≠ 1728) :
    ∃ r : K, r ≠ 0 ∧ B.a = r^2 * E.a ∧ B.b = r^3 * E.b := by
  have a := a_ne h
  have b := b_ne h'
  rw [e] at h h'
  have c := a_ne h
  have d := b_ne h'
  refine ⟨B.b * E.a / (E.b * B.a),div_ne_zero (mul_ne_zero d a) (mul_ne_zero b c),?_⟩
  constructor <;> splash [E.a,E.b,B.a,B.b] using [a,b,c,d,E.hΔ,B.hΔ,e]

lemma Lit.twist {E B : Brief ℚ} (l : E.Lit) (r : ℚ) (nr : r ≠ 0)
    (a : B.a = r^2 * E.a) (b : B.b = r^3 * E.b) :
    B.Lit := by
  intro K _ _ G
  obtain ⟨u,e,m⟩ := G.root_rat r
  have nu : u ≠ 0 := by
    intro h
    have : (r : K) ≠ 0 := by exact_mod_cast nr
    apply this
    simp [← e,h]
  apply (l G).scale nu m
  · rw [a,Rat.cast_mul,Rat.cast_pow,← e,← pow_mul]
  · rw [b,Rat.cast_mul,Rat.cast_pow,← e,← pow_mul]

lemma Lit.of_j {E B : Brief ℚ} (l : E.Lit) (e : B.j = E.j)
    (h : E.j ≠ 0) (h' : E.j ≠ 1728) : B.Lit := by
  obtain ⟨r,n,a,b⟩ := Brief.twist e.symm h h'
  exact l.twist r n a b

end Brief

namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

lemma torsion {n : ℕ} (hn : 1 < n) :
    ∃ P : G.D.Pt, P ≠ 0 ∧ n • P = 0 := by
  obtain ⟨f,i⟩ := G.full n (by omega)
  have : Fact (1 < n) := ⟨hn⟩
  let x : Fin 2 → ZMod n := fun _ => 1
  refine ⟨f x, ?_, ?_⟩
  · intro h
    have a : x = 0 := i (by rw [h,map_zero])
    exact one_ne_zero (α := ZMod n) (congrFun a 0)
  · have a : n • x = 0 := by ext j; simp [x,nsmul_eq_mul]
    rw [← map_nsmul,a,map_zero]

lemma two_root : ∃ x : K, x^3 + G.D.a*x + G.D.b = 0 := by
  obtain ⟨P,h,e⟩ := G.torsion (n := 2) (by decide)
  rw [two_smul,← Brief.Pt.Y_zero_iff] at e
  exact ⟨P.X,by rw [← Brief.Pt.eqn h,e]; norm_num⟩

/-- A common cubic-root construction. -/
lemma cubic {u h l e g : K} (hu : u ≠ 0)
    (a : G.D.j * u = h*l^3) (b : (G.D.j - 1728)*u = e*g^2) :
    ∃ x, e*x^3 - 3*h*l*x + 2*h*g = 0 := by
  have nh : h ≠ 0 :=
    left_ne_zero_of_mul (a ▸ mul_ne_zero G.j_ne hu)
  have ne : e ≠ 0 :=
    left_ne_zero_of_mul (b ▸ mul_ne_zero (sub_ne_zero.mpr G.j_ne') hu)
  let C : Brief K := {
    a := -(3*h*l)/e
    b := 2*h*g/e
    hΔ := by splash [g,l,G.D.j,e,h,u] using [nh,ne,hu,a,b] }
  have j : G.D.j = C.j := by
    conv_rhs => rw [Brief.j]
    rw [eq_div_iff C.hΔ]
    splash [g,l,G.D.j,e,h,u] using [ne,hu,a,b]
  obtain ⟨r,-,ar,br⟩ := Brief.twist j G.j_ne G.j_ne'
  obtain ⟨x,hx⟩ := G.two_root
  have y : (r*x)^3 + C.a*(r*x) + C.b = 0 := by
    rw [ar,br]
    linear_combination r^3*hx
  exact ⟨r*x, by splash [r*x,l,e,h,g] using [ne,y]⟩

end Glass

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
