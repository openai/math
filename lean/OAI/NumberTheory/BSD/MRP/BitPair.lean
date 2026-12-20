module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Hom.Defs

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.MRP

/-- A pair of off-diagonal matrix units, with the diagonal adding to 1. -/
@[ext] structure BitPair (R : Type*) [Ring R] where
  e : R
  f : R
  ee : e * e = 0
  ff : f * f = 0
  sum : e * f + f * e = 1

namespace BitPair

variable {R S : Type*} [Ring R] [Ring S] (b : BitPair R)

/-- Upper-left projection. -/
def p := b.e * b.f

/-- Lower-right projection. -/
def q := b.f * b.e

/-- Exchange the labels. -/
def flip : BitPair R :=
  ⟨b.f, b.e, b.ff, b.ee, (add_comm _ _).trans b.sum⟩

@[simp] theorem flip_e : b.flip.e = b.f := rfl
@[simp] theorem flip_f : b.flip.f = b.e := rfl
@[simp] theorem flip_p : b.flip.p = b.q := rfl
@[simp] theorem flip_q : b.flip.q = b.p := rfl
@[simp] theorem flip_flip : b.flip.flip = b := rfl

section map

/-- Map the pair under a ring homomorphism. -/
def map (g : R →+* S) : BitPair S where
  e := g b.e
  f := g b.f
  ee := by rw [← map_mul, b.ee, map_zero]
  ff := by rw [← map_mul, b.ff, map_zero]
  sum := by rw [← map_mul, ← map_mul, ← map_add, b.sum, map_one]

variable (g : R →+* S)

@[simp] theorem map_e : (b.map g).e = g b.e := rfl
@[simp] theorem map_f : (b.map g).f = g b.f := rfl
@[simp] theorem map_p : (b.map g).p = g b.p := (map_mul g _ _).symm
@[simp] theorem map_q : (b.map g).q = g b.q := (map_mul g _ _).symm
theorem map_flip : b.flip.map g = (b.map g).flip := rfl

theorem map_id : b.map (RingHom.id R) = b := rfl
theorem map_map {T : Type*} [Ring T] (h : S →+* T) :
    (b.map g).map h = b.map (h.comp g) := rfl

end map

section products

attribute [simp] ee ff

@[simp] theorem ef : b.e * b.f = b.p := rfl
@[simp] theorem fe : b.f * b.e = b.q := rfl
@[simp] theorem p_add_q : b.p + b.q = 1 := b.sum
@[simp] theorem q_add_p : b.q + b.p = 1 := b.flip.sum
@[simp] theorem one_sub_p : 1 - b.p = b.q := by rw [sub_eq_iff_eq_add, q_add_p]
@[simp] theorem one_sub_q : 1 - b.q = b.p := b.flip.one_sub_p

@[simp] theorem ep : b.e * b.p = 0 := by rw [p, ← mul_assoc, ee, zero_mul]
@[simp] theorem qe : b.q * b.e = 0 := by rw [q, mul_assoc, ee, mul_zero]

@[simp] theorem fq : b.f * b.q = 0 := b.flip.ep
@[simp] theorem pf : b.p * b.f = 0 := b.flip.qe
@[simp] theorem pe : b.p * b.e = b.e := by rw [← one_sub_q, sub_mul, qe, sub_zero, one_mul]
@[simp] theorem e_q : b.e * b.q = b.e := by rw [← one_sub_p, mul_sub, ep, sub_zero, mul_one]
@[simp] theorem qf : b.q * b.f = b.f := b.flip.pe
@[simp] theorem fp : b.f * b.p = b.f := b.flip.e_q
@[simp] theorem pp : b.p * b.p = b.p := by
  calc
    _ = b.p * (b.e * b.f) := rfl
    _ = _ := by rw [← mul_assoc, pe, ef]

@[simp] theorem qq : b.q * b.q = b.q := b.flip.pp
@[simp] theorem pq : b.p * b.q = 0 := by rw [q, ← mul_assoc, pf, zero_mul]
@[simp] theorem qp : b.q * b.p = 0 := b.flip.pq

variable (x : R)

@[simp] theorem pp_mul : b.p * (b.p * x) = b.p * x := by
  rw [← mul_assoc, pp]

@[simp] theorem pe_mul : b.p * (b.e * x) = b.e * x := by
  rw [← mul_assoc, pe]

@[simp] theorem pf_mul : b.p * (b.f * x) = 0 := by
  rw [← mul_assoc, pf, zero_mul]

@[simp] theorem pq_mul : b.p * (b.q * x) = 0 := by
  rw [← mul_assoc, pq, zero_mul]

@[simp] theorem ep_mul : b.e * (b.p * x) = 0 := by
  rw [← mul_assoc, ep, zero_mul]

@[simp] theorem ee_mul : b.e * (b.e * x) = 0 := by
  rw [← mul_assoc, ee, zero_mul]

@[simp] theorem ef_mul : b.e * (b.f * x) = b.p * x := by
  rw [← mul_assoc, ef]

@[simp] theorem e_q_mul : b.e * (b.q * x) = b.e * x := by
  rw [← mul_assoc, e_q]

@[simp] theorem fp_mul : b.f * (b.p * x) = b.f * x := by
  rw [← mul_assoc, fp]

@[simp] theorem fe_mul : b.f * (b.e * x) = b.q * x := by
  rw [← mul_assoc, fe]

@[simp] theorem ff_mul : b.f * (b.f * x) = 0 := by
  rw [← mul_assoc, ff, zero_mul]

@[simp] theorem fq_mul : b.f * (b.q * x) = 0 := by
  rw [← mul_assoc, fq, zero_mul]

@[simp] theorem qp_mul : b.q * (b.p * x) = 0 := by
  rw [← mul_assoc, qp, zero_mul]

@[simp] theorem qe_mul : b.q * (b.e * x) = 0 := by
  rw [← mul_assoc, qe, zero_mul]

@[simp] theorem qf_mul : b.q * (b.f * x) = b.f * x := by
  rw [← mul_assoc, qf]

@[simp] theorem qq_mul : b.q * (b.q * x) = b.q * x := by
  rw [← mul_assoc, qq]

@[simp] theorem p_add_q_mul : b.p * x + b.q * x = x := by rw [← add_mul, p_add_q, one_mul]
@[simp] theorem q_add_p_mul : b.q * x + b.p * x = x := b.flip.p_add_q_mul x
@[simp] theorem mul_p_add_q : x * b.p + x * b.q = x := by rw [← mul_add, p_add_q, mul_one]
@[simp] theorem mul_q_add_p : x * b.q + x * b.p = x := b.flip.mul_p_add_q x

@[simp] theorem exchange_sq : (b.e + b.f) * (b.e + b.f) = 1 := by simp [add_mul, mul_add]
@[simp] theorem sign_sq : (b.p - b.q) * (b.p - b.q) = 1 := by simp [sub_mul, mul_sub]

end products

/-- Centralizes the matrix units. -/
def Central (x : R) : Prop := Commute x b.e ∧ Commute x b.f

namespace Central

variable {b} {x y : R}

theorem e (h : b.Central x) : Commute x b.e := h.1
theorem f (h : b.Central x) : Commute x b.f := h.2
theorem p (h : b.Central x) : Commute x b.p := h.e.mul_right h.f
theorem q (h : b.Central x) : Commute x b.q := h.f.mul_right h.e
theorem flip (h : b.Central x) : b.flip.Central x := ⟨h.f, h.e⟩

/-- Push `x` past a matrix unit, including as a subword of a right-associated product.
The output is a conjunction to pass to `simp only`. -/
theorem push (h : b.Central x) :
    (x * b.e = b.e * x) ∧
    (∀ y, x * (b.e * y) = b.e * (x * y)) ∧
    (x * b.f = b.f * x) ∧
    (∀ y, x * (b.f * y) = b.f * (x * y)) ∧
    (x * b.p = b.p * x) ∧
    (∀ y, x * (b.p * y) = b.p * (x * y)) ∧
    (x * b.q = b.q * x) ∧
    (∀ y, x * (b.q * y) = b.q * (x * y)) :=
  ⟨h.e.eq, h.e.left_comm,
    h.f.eq, h.f.left_comm,
    h.p.eq, h.p.left_comm,
    h.q.eq, h.q.left_comm⟩

theorem pull (h : b.Central x) :
    (b.e * x = x * b.e) ∧
    (∀ y, b.e * (x * y) = x * (b.e * y)) ∧
    (b.f * x = x * b.f) ∧
    (∀ y, b.f * (x * y) = x * (b.f * y)) ∧
    (b.p * x = x * b.p) ∧
    (∀ y, b.p * (x * y) = x * (b.p * y)) ∧
    (b.q * x = x * b.q) ∧
    (∀ y, b.q * (x * y) = x * (b.q * y)) :=
  ⟨h.e.symm.eq, h.e.symm.left_comm,
    h.f.symm.eq, h.f.symm.left_comm,
    h.p.symm.eq, h.p.symm.left_comm,
    h.q.symm.eq, h.q.symm.left_comm⟩

theorem neg (h : b.Central x) : b.Central (-x) := ⟨h.e.neg_left, h.f.neg_left⟩

theorem add (h : b.Central x) (h' : b.Central y) : b.Central (x + y) :=
  ⟨h.e.add_left h'.e, h.f.add_left h'.f⟩

theorem sub (h : b.Central x) (h' : b.Central y) : b.Central (x - y) :=
  ⟨h.e.sub_left h'.e, h.f.sub_left h'.f⟩

theorem mul (h : b.Central x) (h' : b.Central y) : b.Central (x * y) :=
  ⟨h.e.mul_left h'.e, h.f.mul_left h'.f⟩

theorem map (h : b.Central x) (g : R →+* S) : (b.map g).Central (g x) := by
  constructor
  · show _ * _ = _ * _
    rw [map_e, ← map_mul, ← map_mul, h.e.eq]
  · show _ * _ = _ * _
    rw [map_f, ← map_mul, ← map_mul, h.f.eq]

end Central

@[simp] theorem central_zero : b.Central 0 := by simp [Central, Commute, SemiconjBy]
@[simp] theorem central_one : b.Central 1 := by simp [Central]

/-- Formal swap of two bits. Used for commuting frames. -/
def swap (c : BitPair R) : R :=
  b.p * c.p + b.e * c.f + b.f * c.e + b.q * c.q

theorem map_swap (c : BitPair R) (g : R →+* S) :
    g (b.swap c) = (b.map g).swap (c.map g) := by simp [swap]

theorem Central.commute_swap {b c : BitPair R} {x : R}
    (h : b.Central x) (h' : c.Central x) : Commute x (b.swap c) :=
  (((h.p.mul_right h'.p).add_right (h.e.mul_right h'.f)).add_right
    (h.f.mul_right h'.e)).add_right (h.q.mul_right h'.q)

/-- Frames commute. -/
structure Joint (c : BitPair R) : Prop where
  e : b.Central c.e
  f : b.Central c.f

namespace Joint

variable {b c : BitPair R}

theorem p (h : b.Joint c) : b.Central c.p := h.e.mul h.f
theorem q (h : b.Joint c) : b.Central c.q := h.f.mul h.e

theorem symm (h : b.Joint c) : c.Joint b :=
  ⟨⟨h.e.e.symm, h.f.e.symm⟩,⟨h.e.f.symm, h.f.f.symm⟩⟩

theorem map (h : b.Joint c) (g : R →+* S) : (b.map g).Joint (c.map g) :=
  ⟨h.e.map g,h.f.map g⟩

theorem swap_symm (h : b.Joint c) : b.swap c = c.swap b := by
  unfold swap
  rw [h.p.p.eq, h.e.f.eq, h.f.e.eq, h.q.q.eq, add_right_comm (_ * _) _ _]

theorem swap_e (h : b.Joint c) : b.swap c * b.e = c.e * b.swap c := by
  simp [swap, add_mul, mul_add, mul_assoc, h.p.push, h.e.push, h.f.push, h.q.push]

theorem swap_f (h : b.Joint c) : b.swap c * b.f = c.f * b.swap c := by
  simp [swap, add_mul, mul_add, mul_assoc, h.p.push, h.e.push, h.f.push, h.q.push]

theorem swap_p (h : b.Joint c) : b.swap c * b.p = c.p * b.swap c := by
  simp [swap, add_mul, mul_add, mul_assoc, h.p.push, h.e.push, h.f.push, h.q.push]

theorem swap_q (h : b.Joint c) : b.swap c * b.q = c.q * b.swap c := by
  simp [swap, add_mul, mul_add, mul_assoc, h.p.push, h.e.push, h.f.push, h.q.push]

theorem swap_sq (h : b.Joint c) : b.swap c * b.swap c = 1 := by
  simp [swap, add_mul, mul_add, mul_assoc, h.p.push, h.e.push, h.f.push, h.q.push]
  rw [add_assoc, p_add_q_mul, p_add_q]

end Joint


section onStages

open ShaFiniteness Stage Obj HeckeWeil.AR

noncomputable section

variable {C : Stage} {X : C.Obj}

/-- The standard bit on a doubled object. -/
def copies (X : C.Obj) : BitPair (X ×ₒ X ⟶ₒ X ×ₒ X) where
  e := (X.inl X).comp (X.snd X)
  f := (X.inr X).comp (X.fst X)
  ee := by ext; rfl
  ff := by ext; rfl
  sum := by
    apply Hom.ext
    rintro ⟨x, y⟩
    exact congrArg₂ Prod.mk (add_zero x) (zero_add y)

@[simp] theorem copies_e_apply (x : X ×ₒ X) : (copies X).e x = (x.2, 0) := rfl
@[simp] theorem copies_f_apply (x : X ×ₒ X) : (copies X).f x = (0, x.1) := rfl
@[simp] theorem copies_p_apply (x : X ×ₒ X) : (copies X).p x = (x.1, 0) := rfl
@[simp] theorem copies_q_apply (x : X ×ₒ X) : (copies X).q x = (0, x.2) := rfl

private theorem half_aux (b : BitPair (X ⟶ₒ X)) {U : X.Cut}
    (h : b.f.Stable U) :
    len (b.p.map U) ≤ len (b.q.map U) := by
  calc
    _ = len (b.e.map (b.q.map (b.f.map U))) := by rw [← Hom.mul_map, ← Hom.mul_map, e_q, ef]
    _ ≤ len (b.q.map (b.f.map U)) := b.e.len_map_le _
    _ ≤ _ := len_mono (b.q.map_mono h)

/-- Stable cuts halve at the two diagonal projections. -/
theorem half (b : BitPair (X ⟶ₒ X)) {U : X.Cut} (he : b.e.Stable U) (hf : b.f.Stable U) :
    2 * len (b.p.map U) = len U := by
  have heq : len (b.p.map U) = len (b.q.map U) := le_antisymm (half_aux b hf) (half_aux b.flip he)
  have hsum := Hom.len_add_map b.pp b.pq b.qp (he.mul hf)
  rw [b.p_add_q, Hom.one_map, ← heq] at hsum
  rw [two_mul]
  exact hsum.symm

/-- Half-rank calculation on endomorphisms. -/
theorem half_range (b : BitPair (X ⟶ₒ X)) {u} (h : b.Central u) :
    2 * len (b.p * u).range = len u.range := by
  have he : b.e.Stable (u.map ⊤) := Hom.Stable.top.map h.e.symm.eq
  have hf : b.f.Stable (u.map ⊤) := Hom.Stable.top.map h.f.symm.eq
  rw [← Hom.map_top (b.p * u), ← Hom.map_top u, Hom.mul_map]
  exact half b he hf

end
end onStages

end BitPair

end OAI.NumberTheory.BSD.MRP
