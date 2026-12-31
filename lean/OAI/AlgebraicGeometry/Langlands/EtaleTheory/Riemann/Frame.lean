module
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Valuation

/-! # Generation of valuations by simple poles -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

structure Frame (L : Type) [Field L] where
  a : L
  b : L
  ne : b ≠ 0

namespace Frame

variable {L : Type} [Field L]

open RatFunc

def r (a : L) := X - C a

def x (f : Frame L) := r f.a / C f.b

lemma r_ne (a : L) : r a ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  apply transcendental_X (K := L)
  rw [h]
  exact isAlgebraic_algebraMap a

lemma r_sub (a b : L) : r a - r b = C (b-a) := by
  simp only [r,map_sub]; ring

variable {v : ValuationSubring (RatFunc L)} {D : Subring (RatFunc L)}
  (hC : ∀ a, v.valuation (C a) ≤ 1 → C a ∈ D)
  (hx : ∀ f : Frame L, v.valuation f.x ≤ 1 → f.x ∈ D)
  (hi : ∀ f : Frame L, v.valuation f.x⁻¹ ≤ 1 → f.x⁻¹ ∈ D)

private lemma center (v : ValuationSubring (RatFunc L)) :
    ∃ b, ∀ a, v.valuation (r a) = v.valuation (r b) ∨
      ∃ c, v.valuation (r a) = v.valuation (C c) := by
  by_cases h : ∀ a, ∃ c, v.valuation (r a) = v.valuation (C c)
  · exact ⟨0,fun a => Or.inr (h a)⟩
  push Not at h
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun a => ?_⟩
  rcases lt_trichotomy (v.valuation (r a)) (v.valuation (r b)) with h'|h'|h'
  · exact (h (a-b) (by rw [← r_sub, v.valuation.map_sub_eq_of_lt_left h'])).elim
  · exact Or.inl h'
  · exact Or.inr ⟨b-a,by rw [← r_sub, v.valuation.map_sub_eq_of_lt_left h']⟩

include hi in
private lemma ratio {a b : L} (h : v.valuation (r a) = v.valuation (r b)) :
    r a / r b ∈ D := by
  by_cases e : b = a
  · rw [e,div_self (r_ne _)]
    exact D.one_mem
  let f : Frame L := ⟨b,b-a,sub_ne_zero.mpr e⟩
  have d : r a / r b - 1 = f.x⁻¹ := by
    rw [div_sub_one (r_ne _), r_sub, x, inv_div]
  have hm := hi f (by
    rw [← d]
    apply (v.valuation.map_sub _ _).trans
    rw [map_div₀,h,map_one]
    exact max_le (div_self_le_one _) le_rfl)
  rw [← d] at hm
  simpa using D.add_mem hm D.one_mem

private def Form (v : ValuationSubring (RatFunc L)) (D : Subring (RatFunc L))
    (b : L) (y : RatFunc L) : Prop :=
  ∃ (c : L) (n : ℤ) (u : RatFunc L), v.valuation u = 1 ∧ u ∈ D ∧ u⁻¹ ∈ D ∧
    y = C c * r b ^ n * u

variable {b : L} {y z : RatFunc L}

private lemma Form.const (c) : Form v D b (C c) :=
  ⟨c,0,1,by simp⟩

private lemma Form.mul (h : Form v D b y) (k : Form v D b z) : Form v D b (y*z) := by
  obtain ⟨c,n,u,e,m,i,rfl⟩ := h
  obtain ⟨d,t,w,f,l,j,rfl⟩ := k
  refine ⟨c*d,n+t,u*w,by rw [map_mul,e,f,one_mul], mul_mem m l,
    by rw [mul_inv_rev]; exact mul_mem j i,?_⟩
  rw [map_mul,zpow_add₀ (r_ne _)]
  ring

private lemma Form.inv (h : Form v D b y) : Form v D b y⁻¹ := by
  obtain ⟨c,n,u,e,m,i,rfl⟩ := h
  exact ⟨c⁻¹,-n,u⁻¹,by rw [map_inv₀,e,inv_one],i,by rwa [inv_inv],
    by rw [map_inv₀,zpow_neg,mul_inv,mul_inv]⟩

include hx hi in
private lemma linear (a) (h : v.valuation (r a) = v.valuation (r b) ∨
    ∃ c, v.valuation (r a) = v.valuation (C c)) :
    Form v D b (r a) := by
  obtain e|⟨c,e⟩ := h
  · exact ⟨1,1,r a/r b, by rw [map_div₀,e,div_self ((map_ne_zero _).mpr (r_ne _))],
      ratio hi e,by rw [inv_div]; exact ratio hi e.symm,
      by rw [map_one,zpow_one,one_mul,mul_div_cancel₀ _ (r_ne _)]⟩
  · have ne : C c ≠ 0 := (map_ne_zero v.valuation).mp
      (by rw [← e]; exact (map_ne_zero _).mpr (r_ne _))
    let f : Frame L := ⟨a,c,by simpa using ne⟩
    have one : v.valuation f.x = 1 := by
      change v.valuation (r a / C c) = 1
      rw [map_div₀,e,div_self ((map_ne_zero _).mpr ne)]
    exact ⟨c,0,_,one,hx f one.le,hi f (by simp [one]),
      by simpa [x,f] using (mul_div_cancel₀ _ ne).symm⟩

variable [IsAlgClosed L]

private lemma every_form (h : ∀ a, Form v D b (r a)) (y) : Form v D b y := by
  let φ := algebraMap (Polynomial L) (RatFunc L)
  have hp (p) : Form v D b (φ p) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots,map_mul]
    apply Form.mul (show Form v D b (C p.leadingCoeff) from Form.const _)
    generalize p.roots = s
    induction s using Multiset.induction_on with
    | empty => simpa using (Form.const 1 : Form v D b _)
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons,map_mul,map_sub]
      exact Form.mul (h a) ih
  induction y using RatFunc.induction_on with
  | _ p q _ =>
    rw [div_eq_mul_inv]
    exact Form.mul (hp p) (Form.inv (hp q))

omit [IsAlgClosed L] in
private lemma pow_member {k : ℕ} (hk : k ≠ 0) (h : v.valuation y ≤ 1 → y ∈ D)
    (e : v.valuation (y^k) ≤ 1) : y^k ∈ D := by
  rw [map_pow] at e
  exact D.pow_mem (h (le_of_not_gt (fun g => (one_lt_pow₀ g hk).not_ge e))) _

include hC hx hi

private lemma monomial (a c : L) (n : ℤ)
    (h : v.valuation (C c * r a ^ n) ≤ 1) : C c * r a ^ n ∈ D := by
  by_cases hc : c=0
  · simp [hc]
  match n with
  | .ofNat 0 =>
    simpa using hC c (by simpa using h)
  | .ofNat (k+1) =>
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos k)
    have nb : b ≠ 0 := by rintro rfl; simp [Ne.symm hc] at hb
    let f : Frame L := ⟨a,b⁻¹,inv_ne_zero nb⟩
    have e : C c * r a ^ Int.ofNat (k+1) = f.x ^ (k+1) := by
      rw [show Int.ofNat (k+1) = (Nat.cast (k+1)) from rfl,zpow_natCast]
      simp [← hb,x,f,mul_pow,mul_comm]
    rw [e] at h ⊢
    exact pow_member k.succ_ne_zero (hx f) h
  | .negSucc k =>
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos k)
    let f : Frame L := ⟨a,b,by rintro rfl; simp [Ne.symm hc] at hb⟩
    have e : C c * r a ^ Int.negSucc k = f.x⁻¹ ^ (k+1) := by
      simp [← hb,x,f,div_eq_mul_inv,mul_pow]
    rw [e] at h ⊢
    exact pow_member k.succ_ne_zero (hi f) h

lemma generate : v.toSubring ≤ D := by
  obtain ⟨b,hb⟩ := center v
  intro y hy
  obtain ⟨c,n,u,e,m,_,rfl⟩ := every_form (fun a => linear hx hi a (hb a)) y
  rw [v_le,map_mul,e,mul_one] at hy
  exact mul_mem (monomial hC hx hi b c n hy) m

end Frame
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

