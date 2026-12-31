module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Power and catalyst calibration
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep


variable {M : Type} [CommMonoid M] {u : M → ℝ}

/-- A dominating log-character, tight after taking powers with catalysts. -/
structure Calibrator (u : M → ℝ) where
  h : M → ℝ
  mul x y : h (x*y) = h x + h y
  dominant x : u x ≤ h x
  optimal x (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ z, n * (h x - ε) + h z ≤ u (x^n*z)

namespace Calibrator

/-- Marks are upper prescriptions closed under products. -/
structure Marks (u : M → ℝ) (R : M → ℝ → Prop) : Prop where
  one : R 1 0
  mul {x y a b} : R x a → R y b → R (x*y) (a+b)
  upper {x a} : R x a → u x ≤ a

/-- Closure property at `x`: any price one could consistently mark is marked. -/
def Saturated (u : M → ℝ) (R : M → ℝ → Prop) (x : M) : Prop :=
  ∀ c, (∀ (n : ℕ) y b, R y b → u (x^n*y) ≤ n*c+b) → R x c

/-- Cost in all tensor contexts. -/
def Cost (u : M → ℝ) (x y : M) (d : ℝ) := ∀ z, u (x*z) ≤ u (y*z)+d

/-- A sufficient coverage condition. -/
def Covers (u : M → ℝ) (R : M → ℝ → Prop) : Prop :=
  ∀ x, ∃ y b d, R y b ∧ Cost u x y d

variable {R : M → ℝ → Prop}

lemma saturate (h : Marks u R) (P : M → Prop) (p : ∀ x a, R x a → P x)
    (pm : ∀ x y, P x → P y → P (x*y)) :
    ∃ T, R ≤ T ∧ Marks u T ∧ (∀ x a, T x a → P x) ∧
      ∀ x, P x → Saturated u T x := by
  let s := {T | Marks u T ∧ ∀ x a, T x a → P x}
  obtain ⟨T,hT,⟨h,p⟩,max⟩ := zorn_le_nonempty₀ s (by
    intro C sub ch t ht
    refine ⟨fun x a => ∃ r ∈ C, r x a, ⟨⟨⟨t,ht,(sub ht).1.one⟩, ?_, ?_⟩, ?_⟩,
      fun r hr _ _ w => ⟨r,hr,w⟩⟩
    · rintro x y a b ⟨r,hr,w⟩ ⟨r',hr',w'⟩
      obtain ⟨q,hq,i,j⟩ := ch.directedOn r hr r' hr'
      exact ⟨q,hq,(sub hq).1.mul (i x a w) (j y b w')⟩
    · rintro x a ⟨r,hr,w⟩
      exact (sub hr).1.upper w
    · rintro x a ⟨r,hr,w⟩
      exact (sub hr).2 x a w) R ⟨h,p⟩
  refine ⟨T,hT,h,p,?_⟩
  intro x px c w
  let Q y b := ∃ n : ℕ, ∃ z d, T z d ∧ y = x^n*z ∧ b = n*c+d
  have incl : T ≤ Q := fun y b v => ⟨0,y,b,v,by simp,by simp⟩
  refine max ?_ incl x c ⟨1,1,0,h.one,by simp,by simp⟩
  refine ⟨⟨incl _ _ h.one,?_,?_⟩,?_⟩
  · rintro _ _ _ _ ⟨n,y,a,v,rfl,rfl⟩ ⟨m,z,b,t,rfl,rfl⟩
    exact ⟨n+m,_,_,h.mul v t, by rw [pow_add]; exact mul_mul_mul_comm ..,
      by rw [Nat.cast_add,add_mul]; exact add_add_add_comm ..⟩
  · rintro _ _ ⟨_,_,_,v,rfl,rfl⟩
    exact w _ _ _ v
  · rintro _ _ ⟨n,y,a,v,rfl,rfl⟩
    induction n with
    | zero => simpa using p y a v
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact pm _ _ px ih

lemma Cost.pow {x y d} (h : Cost u x y d) (n : ℕ) :
    Cost u (x^n) (y^n) (n*d) := by
  induction n with
  | zero => simp [Cost]
  | succ n ih =>
    intro z
    rw [pow_succ',pow_succ, mul_assoc, mul_assoc]
    apply (h _).trans
    rw [mul_left_comm]
    push_cast
    linarith [ih (y*z)]

lemma Marks.pow (h : Marks u R) {x a} (m : R x a) (n : ℕ) : R (x^n) (n*a) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    simpa [pow_succ,add_mul] using h.mul ih m

lemma least (h : Marks u R) (cov : Covers u R) {x} (sat : Saturated u R x) :
    ∃ a, R x a ∧ ∀ b, R x b → a ≤ b := by
  let s := {a | R x a}
  have bdd : BddBelow s := ⟨u x,fun _ m => h.upper m⟩
  have ne : s.Nonempty := by
    obtain ⟨y,b,d,my,c⟩ := cov x
    refine ⟨b+d,sat _ (fun n z t mz => ?_)⟩
    linarith only [c.pow n z, h.upper (h.mul (h.pow my n) mz)]
  refine ⟨sInf s,sat _ (fun n y b my => ?_),fun _ m => csInf_le bdd m⟩
  rcases n.eq_zero_or_pos with rfl|pos
  · simpa using h.upper my
  have p : (0 : ℝ) < n := by exact_mod_cast pos
  rw [← sub_le_iff_le_add, ← div_le_iff₀' p]
  apply le_csInf ne
  intro a m
  rw [div_le_iff₀' p, sub_le_iff_le_add]
  exact h.upper (h.mul (h.pow m n) my)

lemma tight (h : Marks u R) {x} (sat : Saturated u R x) {c} (lo : ∀ b, R x b → c < b) :
    ∃ n : ℕ, 0 < n ∧ ∃ z d, R z d ∧ n*c + d ≤ u (x^n*z) := by
  have fail := mt (sat c) (fun m => (lt_irrefl c) (lo c m))
  push Not at fail
  obtain ⟨n,z,d,m,w⟩ := fail
  refine ⟨n,?_,z,d,m,w.le⟩
  rcases n.eq_zero_or_pos with rfl|p
  · simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add] at w
    exact (w.not_ge (h.upper m)).elim
  exact p

variable (unit : u 1 = 0) (super : ∀ x y, u x + u y ≤ u (x*y))
include unit super

lemma amplify {n : ℕ} {a b : ℝ} {x z}
    (h : n*a+b ≤ u (x^n*z)) (k : ℕ) :
    ↑(n*k)*a+k*b ≤ u (x^(n*k)*z^k) := by
  induction k with
  | zero => simp [unit]
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,pow_succ,mul_mul_mul_comm]
    push_cast at ih ⊢
    apply le_trans _ (super ..)
    linarith

lemma product_lower (h : Marks u R) {x y} (sx : Saturated u R x) (sy : Saturated u R y)
    {a b} (lx : ∀ d, R x d → a < d) (ly : ∀ d, R y d → b < d)
    {c} (r : R (x*y) c) : a+b ≤ c := by
  obtain ⟨n,p,z,d,f,t⟩ := tight h sx lx
  obtain ⟨m,q,z',d',g,s⟩ := tight h sy ly
  have t' := amplify unit super t m
  have s' := amplify unit super s n
  rw [mul_comm m n] at s'
  have l := (add_le_add t' s').trans (super ..)
  rw [mul_mul_mul_comm (x ^ _) _ _ _, ← mul_pow] at l
  have k := l.trans (h.upper (h.mul (h.pow r (n*m)) (h.mul (h.pow f m) (h.pow g n))))
  have pos : (0 : ℝ) < ↑(n*m) := by positivity
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith

/-- Extend a product-consistent upper prescription to a calibrator. -/
theorem extend (h : Marks u R) (cov : Covers u R) :
    ∃ H : Calibrator u, ∀ x a, R x a → H.h x ≤ a := by
  obtain ⟨T,i,t,_,sat⟩ := saturate h (fun _ => True) (by simp) (by simp)
  have cov' : Covers u T := by
    intro x
    obtain ⟨y,b,d,m,c⟩ := cov x
    exact ⟨y,b,d,i _ _ m,c⟩
  choose val mark low using fun x => least t cov' (sat x trivial)
  have eps (x : M) {ε : ℝ} (he : 0 < ε) (b) (m : T x b) : val x - ε < b :=
    (sub_lt_self _ he).trans_le (low x b m)
  refine ⟨⟨val,?_,fun x => t.upper (mark x),?_⟩, fun x a m => low x a (i _ _ m)⟩
  · intro x y
    refine (low _ _ (t.mul (mark x) (mark y))).antisymm ?_
    apply le_of_forall_pos_le_add
    intro ε he
    linarith [product_lower unit super t (sat x trivial) (sat y trivial)
      (eps _ (half_pos he)) (eps _ (half_pos he)) (mark _)]
  · intro x ε he
    obtain ⟨n,p,z,d,m,w⟩ := tight t (sat x trivial) (eps x he)
    exact ⟨n,p,z,(add_le_add le_rfl (low z d m)).trans w⟩

/-- Ensure small pages have small catalysts too. -/
theorem extend_small (h : Marks u R) (cov : Covers u R)
    (P : M → Prop) (p : ∀ x a, R x a → P x) (pm : ∀ x y, P x → P y → P (x*y)) :
    ∃ H : Calibrator u, (∀ x a, R x a → H.h x ≤ a) ∧
      ∀ x, P x → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ z, P z ∧
        n*(H.h x - ε) + H.h z ≤ u (x^n*z) := by
  obtain ⟨T,i,t,p,sat⟩ := saturate h P p pm
  have cov' : Covers u T := by
    intro x
    obtain ⟨y,b,d,m,c⟩ := cov x
    exact ⟨y,b,d,i _ _ m,c⟩
  obtain ⟨H,v⟩ := extend unit super t cov'
  refine ⟨H,fun x a m => v _ _ (i _ _ m),fun x px ε he => ?_⟩
  obtain ⟨n,pos,z,d,m,w⟩ :=
    tight t (sat x px) (fun b m => (sub_lt_self _ he).trans_le (v _ b m))
  exact ⟨n,pos,z,p _ _ m,(add_le_add le_rfl (v _ _ m)).trans w⟩

omit unit super

variable (H : Calibrator u)

lemma one : H.h 1 = 0 := by
  have w := H.mul 1 1
  rw [mul_one] at w
  linarith

lemma pow (x) (n : ℕ) : H.h (x^n) = n * H.h x := by
  induction n with
  | zero => simp [H.one]
  | succ n ih => simp [pow_succ,H.mul,ih,add_mul]

lemma cost {x y d} (h : Cost u x y d) : H.h x ≤ H.h y + d := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,p,z,w⟩ := H.optimal x ε he
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n by exact_mod_cast p)).mp
  have v := H.dominant (y^n*z)
  rw [H.mul,H.pow] at v
  linarith [h.pow n z]

lemma mono {x y} (h : ∀ z, u (x*z) ≤ u (y*z)) : H.h x ≤ H.h y := by
  rw [← add_zero (H.h y)]
  exact H.cost (by simpa [Cost])

lemma delta {x y} {d : ℝ} (h : ∀ z, u (x*z) = u (y*z)+d) : H.h x = H.h y + d := by
  have k : Cost u y x (-d) := fun z => by rw [h]; simp
  exact (H.cost (fun z => (h z).le)).antisymm (by linarith [H.cost k])

lemma eq {x y} (h : ∀ z, u (x*z) = u (y*z)) : H.h x = H.h y :=
  (H.mono (fun z => (h z).le)).antisymm (H.mono (fun z => (h z).ge))

lemma bound {x y d} (h : ∀ z, |u (x*z)-u (y*z)| ≤ d) :
    |H.h x - H.h y| ≤ d := by
  have k : Cost u x y d := fun z => by linarith [(abs_le.mp (h z)).2]
  have l : Cost u y x d := fun z => by linarith [(abs_le.mp (h z)).1]
  exact abs_le.mpr (by constructor <;> linarith [H.cost k, H.cost l])

end Calibrator
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
