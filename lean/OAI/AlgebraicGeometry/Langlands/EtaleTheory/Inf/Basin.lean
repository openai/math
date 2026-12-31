module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Grade
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Filtered relative forms

Forms on a thickening, quotient by total weight (ideal order + form degree).
We encode the weights inductively via multiplication by ideal elements and by
single differentials.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

structure Basin where
  n : ℕ
  B : Type
  T : Type
  [baseRing : CommRing B]
  [ring : CommRing T]
  f : B →+* T
  I : Ideal T

namespace Basin

attribute [instance] baseRing ring
open Forms
variable (P : Basin)

inductive Weight : ℕ → Forms P.f → Prop
  | any (x) : Weight 0 x
  | zero {k} : Weight k 0
  | add {k x y} : Weight k x → Weight k y → Weight k (x+y)
  | cmul {k x a} : a ∈ P.I → Weight k x → Weight (k+1) (C P.f a * x)
  | dmul {k x} (a) : Weight k x → Weight (k+1) (D P.f a * x)

variable {P} {k l : ℕ} {x y : Forms P.f}

namespace Weight

lemma right (h : P.Weight k x) (y : Forms P.f) : P.Weight k (x*y) := by
  induction h with
  | any => exact .any _
  | zero => rw [zero_mul]; exact .zero
  | add _ _ i j => rw [add_mul]; exact i.add j
  | cmul h _ i => rw [mul_assoc]; exact i.cmul h
  | dmul _ _ i => rw [mul_assoc]; exact i.dmul _

lemma mono (e : l ≤ k) (h : P.Weight k x) : P.Weight l x := by
  induction h generalizing l with
  | any => cases Nat.eq_zero_of_le_zero e; exact .any _
  | zero => exact .zero
  | add _ _ i j => exact (i e).add (j e)
  | cmul h _ i =>
    cases l
    · exact .any _
    · exact (i (Nat.le_of_succ_le_succ e)).cmul h
  | dmul _ _ i =>
    cases l
    · exact .any _
    · exact (i (Nat.le_of_succ_le_succ e)).dmul _

lemma left (h : P.Weight k y) (x : Forms P.f) : P.Weight k (x*y) := by
  induction x using Forms.induction with
  | add _ _ i j => rw [add_mul]; exact i.add j
  | sym a l =>
    induction l with
    | nil => rw [sym_nil,C_comm]; exact h.right _
    | cons b l i =>
      rw [← D_sym,mul_assoc]
      exact (i.dmul _).mono k.le_succ

lemma neg (h : P.Weight k x) : P.Weight k (-x) := by simpa using h.right (-1)

lemma mul (h : P.Weight k x) (g : P.Weight l y) : P.Weight (k+l) (x*y) := by
  induction h with
  | any => rw [zero_add]; exact g.left _
  | zero => rw [zero_mul]; exact .zero
  | add _ _ i j => rw [add_mul]; exact i.add j
  | cmul h _ i => rw [mul_assoc,add_right_comm]; exact i.cmul h
  | dmul _ _ i => rw [mul_assoc,add_right_comm]; exact i.dmul _

lemma slope (h : P.Weight k x) : P.Weight k (d P.f x) := by
  induction h with
  | any => exact .any _
  | zero => rw [map_zero]; exact .zero
  | add _ _ i j => rw [map_add]; exact i.add j
  | cmul h g i => rw [d_C_mul]; exact (g.dmul _).add (i.cmul h)
  | dmul _ _ i =>
    rw [d_mul (D_mem ..),d_D,zero_mul,zero_add,pow_one,neg_smul,one_smul]
    exact (i.dmul _).neg

lemma of_grade (hx : x ∈ Forms.grade P.f k) : P.Weight k x := by
  induction x,hx using grade_induction with
  | add _ _ _ _ i j => exact i.add j
  | sym _ l h =>
    subst k
    induction l with
    | nil => exact .any _
    | cons _ _ i => rw [← D_sym]; exact i.dmul _

end Weight

variable (P)

def filtration (k : ℕ) : Ideal (Forms P.f) where
  carrier := {x | P.Weight k x}
  zero_mem' := Weight.zero
  add_mem' := Weight.add
  smul_mem' x _ h := Weight.left h x

instance (k) : (P.filtration k).IsTwoSided := ⟨fun b h => Weight.right h b⟩

def FormsQ := Forms P.f ⧸ P.filtration P.n

instance : Ring P.FormsQ := inferInstanceAs (Ring (_ ⧸ P.filtration P.n))

def q : Forms P.f →+* P.FormsQ := Ideal.Quotient.mk _

lemma surj : Function.Surjective P.q := Ideal.Quotient.mk_surjective

lemma q_zero (x) : P.q x = 0 ↔ P.Weight P.n x :=
  Ideal.Quotient.eq_zero_iff_mem

def liftAdd {M : Type} [AddCommGroup M] (φ : Forms P.f →+ M)
    (h : ∀ x, P.Weight P.n x → φ x = 0) : P.FormsQ →+ M :=
  QuotientAddGroup.lift (P.filtration P.n).toAddSubgroup φ (fun x ↦ h x)

def lift {M : Type} [Ring M] (φ : Forms P.f →+* M)
    (h : ∀ x, P.Weight P.n x → φ x = 0) : P.FormsQ →+* M :=
  Ideal.Quotient.lift _ φ h

def c : P.T →+* P.FormsQ := P.q.comp (C P.f)

def slope : P.FormsQ →+ P.FormsQ :=
  P.liftAdd (P.q.toAddMonoidHom.comp (d P.f)) (fun _ h ↦ (P.q_zero _).mpr h.slope)

lemma slope_q (x) : P.slope (P.q x) = P.q (d P.f x) := rfl

lemma slope_slope (x) : P.slope (P.slope x) = 0 := by
  obtain ⟨x,rfl⟩ := P.surj x
  rw [slope_q,slope_q,d_d,map_zero]

lemma q_C (a) : P.q (C P.f a) = P.c a := rfl

lemma slope_c (a) : P.slope (P.c a) = P.q (D P.f a) := by
  rw [← q_C,slope_q,d_C]

lemma central (a x) : P.c a * x = x * P.c a := by
  obtain ⟨x,rfl⟩ := P.surj x
  rw [← q_C,← map_mul,← map_mul,C_comm]

instance : Algebra P.T P.FormsQ := P.c.toAlgebra' P.central

lemma c_mul (a x) : P.c a * x = a • x := rfl

def qLinear : Forms P.f →ₗ[P.T] P.FormsQ where
  toFun := P.q
  map_add' := map_add _
  map_smul' a x := map_mul P.q (C P.f a) x

def bit (i : ℕ) : Submodule P.T P.FormsQ :=
  (Forms.grade P.f i).map P.qLinear

lemma c_bit (a) : P.c a ∈ P.bit 0 := ⟨_,C_mem _ a,rfl⟩

lemma slope_const (b) : P.slope (P.c (P.f b)) = 0 := by
  rw [slope_c,D_const,map_zero]

def high (k : ℕ) : AddSubgroup P.FormsQ :=
  (P.filtration k).toAddSubgroup.map P.q.toAddMonoidHom

variable {P} {z w : P.FormsQ}

lemma bit_iff : z ∈ P.bit k ↔ ∃ x ∈ Forms.grade P.f k, P.q x = z := Iff.rfl

lemma high_iff : z ∈ P.high k ↔ ∃ x, P.Weight k x ∧ P.q x = z := Iff.rfl

lemma bit_high (h : z ∈ P.bit k) : z ∈ P.high k := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  exact ⟨_,Weight.of_grade hx,rfl⟩

lemma high_zero (h : z ∈ P.high k) (e : P.n ≤ k) : z = 0 := by
  obtain ⟨x,hx,rfl⟩ := high_iff.mp h
  exact (P.q_zero _).mpr (hx.mono e)

lemma high_mul (h : z ∈ P.high k) (g : w ∈ P.high l) :
    z * w ∈ P.high (k+l) := by
  obtain ⟨x,hx,rfl⟩ := high_iff.mp h
  obtain ⟨y,hy,rfl⟩ := high_iff.mp g
  exact ⟨_,hx.mul hy,map_mul P.q x y⟩

lemma high_any (z : P.FormsQ) : z ∈ P.high 0 := by
  obtain ⟨x,rfl⟩ := P.surj z
  exact high_iff.mpr ⟨x,.any _,rfl⟩

lemma high_c {a : P.T} (h : a ∈ P.I) : P.c a ∈ P.high 1 :=
  high_iff.mpr ⟨_,Weight.cmul h (.any 1),by rw [mul_one,q_C]⟩

lemma high_slope (h : z ∈ P.high k) : P.slope z ∈ P.high k := by
  obtain ⟨x,hx,rfl⟩ := high_iff.mp h
  exact high_iff.mpr ⟨_,hx.slope,rfl⟩

lemma bit_mul (h : z ∈ P.bit k) (g : w ∈ P.bit l) :
    z * w ∈ P.bit (k+l) := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  obtain ⟨y,hy,rfl⟩ := bit_iff.mp g
  exact bit_iff.mpr ⟨_,mul_mem_grade hx hy,map_mul ..⟩

lemma slope_mul (h : z ∈ P.bit k) (w) :
    P.slope (z*w) = P.slope z * w + ((-1 : ℤ)^k) • (z*P.slope w) := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  obtain ⟨y,rfl⟩ := P.surj w
  rw [← map_mul,slope_q,d_mul hx,map_add,map_mul,map_zsmul,map_mul,slope_q,slope_q]

lemma slope_bit (h : z ∈ P.bit k) : P.slope z ∈ P.bit (k+1) := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  exact ⟨_,d_mem hx,rfl⟩

lemma slope_c_mul (P : Basin) (a w) :
    P.slope (P.c a * w) = P.slope (P.c a) * w + P.c a * P.slope w := by
  rw [slope_mul (P.c_bit _),pow_zero,one_smul]

lemma bit_zero (h : z ∈ P.bit 0) : ∃ a, P.c a = z := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  obtain ⟨a,rfl⟩ := range_C hx
  exact ⟨a,rfl⟩

lemma bit_sq (h : z ∈ P.bit 1) : z * z = 0 := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  rw [← map_mul]
  suffices x * x = 0 by rw [this,map_zero]
  clear h
  induction x,hx using grade_induction with
  | sym _ l e =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp e
    rw [sym_mul_sym]
    exact (good P.f).alt _ [] _ []
  | add x y hx hy i j =>
    rw [add_mul,mul_add,mul_add,i,j,zero_add,add_zero,graded_comm hx hy,
      one_mul,pow_one,neg_smul,one_smul,neg_add_cancel]

lemma Weight.coeff (h : P.Weight k x) : Forms.coeff P.f x ∈ P.I^k := by
  induction h with
  | any => simp
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add _ _ i j => rw [map_add]; exact Ideal.add_mem _ i j
  | @cmul k x a h _ i =>
    have e : Forms.coeff _ (C P.f a * x) = a * Forms.coeff _ x :=
      C_injective P.f (by rw [map_mul (C _),C_coeff,C_coeff,C_mul,proj_smul,C_mul])
    rw [e,pow_succ']
    exact Ideal.mul_mem_mul h i
  | dmul a _ _ =>
    have e (x) : Forms.coeff _ (D P.f a * x) = 0 := by
      apply C_injective P.f
      rw [C_coeff,map_zero]
      induction x using Forms.induction with
      | add _ _ i j => rw [mul_add,map_add,i,j,add_zero]
      | sym => simp [D_sym,proj_sym]
    rw [e]
    exact Ideal.zero_mem _

lemma c_injective (h : P.I^P.n = ⊥) : Function.Injective P.c := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have e := ((P.q_zero (C P.f a)).mp ha).coeff
  rwa [h,coeff_C] at e

lemma Weight.proj_zero (h : P.Weight k x) (hI : P.I = ⊥)
    (hl : l < k) : proj P.f l x = 0 := by
  induction h generalizing l with
  | any => omega
  | zero => exact map_zero _
  | add _ _ i j => rw [map_add,i hl,j hl,add_zero]
  | cmul h _ _ => rw [hI,Ideal.mem_bot] at h; rw [h,map_zero,zero_mul,map_zero]
  | @dmul k x a _ i =>
    have e (x) :
        proj P.f l (D P.f a * x) =
        if l = 0 then 0 else D P.f a * proj P.f (l-1) x := by
      induction x using Forms.induction with
      | add _ _ i j => rw [mul_add,map_add,map_add,i,j]; split <;> simp [mul_add]
      | sym =>
        cases l with
        | zero => simp [D_sym,proj_sym]
        | succ l =>
          simp [D_sym,proj_sym]
    rw [e]
    split
    · rfl
    · rw [i (by omega),mul_zero]

end Basin
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

