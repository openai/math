module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/-! # Representing forms by operators -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A M : Type} [CommRing R] [CommRing A] [Ring M]

variable (F : A →+* M) (t : M)

@[expose] public def delta : A →+ M :=
  .mk' (fun x => t * F x - F x * t) fun x y => by
    rw [map_add,mul_add,add_mul]
    abel

lemma delta_mul (x y) :
    delta F t (x*y) = delta F t x * F y + F x * delta F t y := by
  simp [delta,sub_mul,mul_sub,mul_assoc]

lemma delta_anti (sq : t*t=0) (x y)
    (h : Commute (delta F t x) (F y)) :
    delta F t x * delta F t y = -(delta F t y * delta F t x) := by
  have k : delta F t x * t = -(t * delta F t x) := by
    simp only [delta,AddMonoidHom.mk'_apply,sub_mul,mul_sub]
    rw [mul_assoc (F x), ← mul_assoc t t, sq,mul_zero,zero_mul,mul_assoc]; abel
  rw [show delta F t y = t * F y - F y * t from rfl, mul_sub, ← mul_assoc, k,
    neg_mul, mul_assoc, h.eq, ← mul_assoc,
    h.left_comm, k, mul_neg, sub_mul, mul_assoc (F y)]
  abel

public theorem lift_operator (f : R →+* A) (gen : A → Prop)
    (ind : ∀ P : A → Prop, (∀ x, gen x → P x) →
      (∀ x y, P x → P y → P (x+y)) → (∀ x y, P x → P y → P (x*y)) → ∀ x, P x)
    (sq : t*t=0)
    (const : ∀ x, delta F t (f x) = 0)
    (comm : ∀ x, gen x → ∀ y, gen y → Commute (delta F t x) (F y))
    (alt : ∀ x, gen x → delta F t x * delta F t x = 0) :
    ∃ G : Forms f →+ M,
      (∀ a, G (C f a) = F a) ∧
      (∀ a x, G (C f a * x) = F a * G x) ∧
      ∀ a x, G (D f a * x) = delta F t a * G x := by
  have h0 (x y) : Commute (F x) (F y) := by
    change F x * F y = _
    rw [← map_mul,mul_comm,map_mul]
  have h1 (x y) : Commute (delta F t x) (F y) := by
    revert x; apply ind
    · intro x hx
      revert y; apply ind (fun y => Commute (delta F t x) (F y)) (comm x hx)
      · intro _ _ h k; rw [map_add]; exact h.add_right k
      · intro _ _ h k; rw [map_mul]; exact h.mul_right k
    · intro _ _ h k; rw [map_add]; exact h.add_left k
    · intro _ _ h k; rw [delta_mul]
      exact (h.mul_left (h0 _ _)).add_left ((h0 _ _).mul_left k)
  have h2 (x y) := delta_anti F t sq x y (h1 x y)
  have h3 (x) : delta F t x * delta F t x = 0 := by
    revert x; exact ind _ alt (by
      intro x y hx hy
      rw [map_add, add_mul, mul_add, mul_add, hx,hy,h2]; abel) (by
      intro x y hx hy
      have e (p q r s) :
          F p * delta F t q * (F r * delta F t s) =
          F p * (F r * (delta F t q * delta F t s)) := by rw [mul_assoc,(h1 q r).left_comm]
      rw [delta_mul, (h1 x y).eq, add_mul, mul_add, mul_add,e,e,e,e,hx,hy,
        (h0 x y).left_comm,h2]; simp)
  have good : Good f (fun a l => F a * (l.map (delta F t)).prod) := by
    constructor
    · intros; rw [map_add,add_mul]
    · intros; simp [add_mul,mul_add]
    · intro a l x y r
      have e (a) : Commute (l.map (delta F t)).prod (F a) :=
        Commute.list_prod_left _ _ (by simpa using fun x _ => h1 x a)
      simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons,
        delta_mul, (h1 x y).eq, map_mul, add_mul, mul_add, mul_assoc]
      rw [add_comm,(e x).left_comm,(e y).left_comm]
    · intros; simp [const]
    · intros; simp [← mul_assoc (delta F t _) (delta F t _),h3]
  refine ⟨lift f _ good, ?_, ?_, ?_⟩
  · intro a; simp [← sym_nil]
  · intro a x
    induction x using induction with
    | add _ _ h k => simp [mul_add,h,k]
    | sym => rw [C_mul,smul_sym,lift_sym,lift_sym,map_mul,mul_assoc]
  · intro a x
    induction x using induction with
    | add _ _ h k => simp [mul_add,h,k]
    | sym b l => rw [D_sym,lift_sym,lift_sym,List.map_cons,List.prod_cons,(h1 a b).left_comm]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
