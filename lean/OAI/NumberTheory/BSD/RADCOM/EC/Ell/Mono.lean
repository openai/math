module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space

/-!
# Monomials indexed by pole orders
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

/-- Pole orders possible up to n. -/
def Pole (n : ℕ) := {p : ℕ // p ≠ 1 ∧ p ≤ n}

namespace Pole

variable {n m : ℕ}

def val (p : Pole n) : ℕ := Subtype.val p

instance : CoeOut (Pole n) ℕ := ⟨val⟩

@[simp] theorem val_mk (p : ℕ) (h : p ≠ 1 ∧ p ≤ n) : val (n := n) ⟨p,h⟩ = p := rfl

@[ext] theorem ext {p q : Pole n} (h : p.val = q.val) : p = q := Subtype.ext h

theorem ne_one (p : Pole n) : p.val ≠ 1 := p.2.1
theorem le (p : Pole n) : p.val ≤ n := p.2.2

instance : LinearOrder (Pole n) := LinearOrder.lift' val fun _ _ => ext

instance : Zero (Pole n) := ⟨⟨0,by omega⟩⟩

@[simp] theorem val_zero : (0 : Pole n).val = 0 := rfl

def top (h : n ≠ 1) : Pole n := ⟨n,h,le_rfl⟩

@[simp] theorem val_top (h : n ≠ 1) : (top h).val = n := rfl

def lift (p : Pole n) (h : n ≤ m) : Pole m := ⟨p,p.ne_one,p.le.trans h⟩

@[simp] theorem val_lift (p : Pole n) (h : n ≤ m) : (p.lift h).val = p := rfl

def equivFin (n : ℕ) : Pole n ≃ Fin (max n 1) where
  toFun p := ⟨p.val - 1, by have := p.le; omega⟩
  invFun i := ⟨if i.val = 0 then 0 else i.val + 1, by split <;> omega⟩
  left_inv p := by
    apply ext
    simp only [val_mk]
    have := p.ne_one
    split <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [val_mk]
    split <;> omega

instance : Fintype (Pole n) := Fintype.ofEquiv _ (equivFin n).symm

@[simp] theorem card (n : ℕ) : Fintype.card (Pole n) = max n 1 :=
  (Fintype.card_congr (equivFin n)).trans (Fintype.card_fin _)

theorem card_of_pos (hn : 0 < n) : Fintype.card (Pole n) = n := by rw [card, max_eq_left hn]

end Pole

/-- Exponents of y and x at a possible pole order p. -/
def yp (p : ℕ) : ℕ := p % 2
def xp (p : ℕ) : ℕ := p / 2 - p % 2

theorem xp_yp {p : ℕ} (hp : p ≠ 1) : 2 * xp p + 3 * yp p = p := by unfold xp yp; omega

theorem yp_le (p : ℕ) : yp p ≤ 1 := by unfold yp; omega

@[simp] theorem xp_zero : xp 0 = 0 := rfl
@[simp] theorem yp_zero : yp 0 = 0 := rfl

theorem xp_even (i : ℕ) : xp (2*i) = i := by unfold xp; omega
theorem yp_even (i : ℕ) : yp (2*i) = 0 := by unfold yp; omega
theorem xp_odd (i : ℕ) : xp (2*i+3) = i := by unfold xp; omega
theorem yp_odd (i : ℕ) : yp (2*i+3) = 1 := by unfold yp; omega

@[elab_as_elim]
theorem pole_induction {motive : ℕ → Prop}
    (even : ∀ i, motive (2*i)) (odd : ∀ i, motive (2*i+3))
    (p : ℕ) (hp : p ≠ 1) : motive p := by
  have h := xp_yp hp
  have := yp_le p
  rcases (show yp p = 0 ∨ yp p = 1 by omega) with h0 | h1
  · rw [← h, h0, mul_zero, add_zero]; apply even
  · rw [← h, h1, mul_one]; apply odd

variable (E : Curve) (A : Type) [CommRing A] {n m : ℕ}

/-- Monomial section. -/
def mono (p : Pole n) : (E.X A).Fn :=
  E.sx A ^ xp p * E.sy A ^ yp p * E.sz A ^ (n-p.val)

theorem mono_mem (p : Pole n) :
    E.mono A p ∈ (n • E.theta A).sects := by
  have h := Line.mul_mem
    (Line.mul_mem (Line.pow_mem (E.sx_mem A) (xp p))
      (Line.pow_mem (E.sy_mem A) (yp p)))
    (Line.pow_mem (E.sz_mem A) (n-p.val))
  rw [← mul_nsmul, ← mul_nsmul, ← add_nsmul, ← add_nsmul,
    xp_yp p.ne_one,
    Nat.add_sub_of_le p.le] at h
  exact h

theorem mono_zero : E.mono A (0 : Pole n) = E.sz A ^ n := by
  simp [mono]

theorem mono_lift (p : Pole n) (h : n ≤ m) :
    E.mono A (p.lift h) = E.mono A p * E.sz A ^ (m-n) := by
  have he : m-p.val = (n-p.val)+(m-n) := by have := p.le; omega
  rw [mono, mono, Pole.val_lift, he, pow_add, ← mul_assoc]

variable {A}

theorem mono_apply (p : Pole n) {R : LR A} (P : E.X A R) :
    E.mono A p P = P.x ^ xp p * P.y ^ yp p * P.z ^ (n-p.val) := by
  simp [mono]

theorem mono_origin (p : Pole n) (R : LR A) :
    E.mono A p (R := R) 0 = if p.val = n then 1 else 0 := by
  rw [mono_apply]
  by_cases h : p.val = n
  · simp [h]
  · have he : n-p.val ≠ 0 := by have := p.le; omega
    simp [h, he]

theorem extend_mono {B : Type} [CommRing B] (φ : A →+* B) (p : Pole n) :
    (E.X A).extend φ (E.mono A p) = E.mono B p := by
  rfl

end OAI.NumberTheory.BSD.RADCOM.Curve
