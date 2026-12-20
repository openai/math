module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Base-point-free pairs of sections

Bpf of two raw functions means they cover all test points; equivalently
coprime in the raw function ring. If sections of lines, implies left
exactness of Koszul on sections, a key input for pencil tests.

The two lines here need not be identical.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : Space A} {s t : X.Fn}

/-- Base-point-free: the pair covers all points, with at least one a unit. -/
def Bpf (s t : X.Fn) : Prop :=
  ∀ ⦃R : LR A⦄ (x : X R), IsUnit (s x) ∨ IsUnit (t x)

theorem Bpf.symm (h : Bpf s t) : Bpf t s :=
  fun _ x => (h x).symm

theorem Bpf.comap (h : Bpf s t) (f : Y ⟶ X) : Bpf (f.comap s) (f.comap t) :=
  fun _ x => h (f x)

theorem Bpf.extend (h : Bpf s t) (f : A →+* B) : Bpf (X.extend f s) (X.extend f t) :=
  fun R x => @h (R.restrict f) x

theorem Bpf.pow (h : Bpf s t) (m n : ℕ) : Bpf (s^m) (t^n) := by
  intro R x
  rw [Fn.pow_apply, Fn.pow_apply]
  exact (h x).imp (·.pow _) (·.pow _)

theorem Bpf.isCoprime (h : Bpf s t) : IsCoprime s t := by
  have k : ∀ (R : LR A) (x : X R), IsCoprime (s x) (t x) := by
    intro R x
    rcases h x with h | h
    · exact ⟨↑h.unit⁻¹, 0, by rw [zero_mul, add_zero]; exact h.val_inv_mul⟩
    · exact ⟨0, ↑h.unit⁻¹, by rw [zero_mul, zero_add]; exact h.val_inv_mul⟩
  choose f g e using k
  exact ⟨@f,@g, funext fun R => funext (e R)⟩

theorem bpf_iff_isCoprime : Bpf s t ↔ IsCoprime s t := by
  refine ⟨Bpf.isCoprime, ?_⟩
  intro h R x
  obtain ⟨a, b, e⟩ := h.map (Fn.eval x).toRingHom
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one e).imp
    isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

theorem Bpf.of_dvd (h : Bpf s t) {p q : X.Fn} (hs : p ∣ s) (ht : q ∣ t) : Bpf p q := by
  rw [bpf_iff_isCoprime]
  exact (h.isCoprime.of_isCoprime_of_dvd_left hs).of_isCoprime_of_dvd_right ht

variable {L M : Line X}

open IsLocalRing in
theorem bpf_of_field (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    (h : ∀ (K : Type) [Field K] [Algebra A K] (x : X (LR.of A K)),
      s x = 0 → t x ≠ 0) : Bpf s t := by
  intro R x
  by_contra! h0
  rw [← residue_ne_zero_iff_isUnit, ← residue_ne_zero_iff_isUnit] at h0
  let S := LR.of A (ResidueField R)
  let f : R →ₐ[A] S := Ideal.Quotient.mkₐ A (maximalIdeal R)
  let y : X S := X.mapOne f x
  have e : ∀ (L : Line X) (s : X.Fn), s ∈ L.sects → ¬ residue R (s x) ≠ 0 → s y = 0 := by
    intro L s hs h
    change s (X.map (.one f) _) = 0
    rw [Line.mem_sects_grid.mp hs]
    apply mul_eq_zero_of_right
    exact not_not.mp h
  exact h _ y (e _ _ hs h0.1) (e _ _ ht h0.2)

theorem bpf_iff_no_common_zero (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    Bpf s t ↔ ∀ ⦃R : LR A⦄ (x : X R), s x = 0 → t x ≠ 0 := by
  refine ⟨?_, fun h => bpf_of_field hs ht fun _ _ _ x => h x⟩
  intro h R x es et
  rcases h x with h | h
  · exact h.ne_zero es
  · exact h.ne_zero et

/-- Left arrow of Koszul injective, even on raw functions. -/
theorem Bpf.cancel (h : Bpf s t) {x y : X.Fn}
    (es : s*x = s*y) (et : t*x = t*y) : x = y := by
  obtain ⟨u,v,e⟩ := h.isCoprime
  rw [← one_mul x, ← one_mul y, ← e, add_mul, add_mul]
  rw [mul_assoc, es, mul_assoc v, et, mul_assoc, mul_assoc]

private theorem coprime_kernel {R : Type*} [CommRing R] {s t a b : R}
    (h : IsCoprime s t) (e : t*a = s*b) :
    ∃ x, a = s*x ∧ b = t*x := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨u*a+v*b, ?_, ?_⟩
  · calc
      a = (u*s+v*t)*a := by rw [h, one_mul]
      _ = s*(u*a+v*b) := by rw [add_mul, mul_assoc v, e, mul_add, mul_left_comm s v,
        mul_left_comm s u, mul_assoc]
  · calc
      b = (u*s+v*t)*b := by rw [h, one_mul]
      _ = t*(u*a+v*b) := by rw [add_mul, mul_assoc u, ← e, mul_add, mul_left_comm t v,
        mul_left_comm t u, mul_assoc]

private theorem bpf_div_one {N : Line X} {x : X.Fn} (hs : s ∈ L.sects)
    (h : s*x ∈ (L+N).sects) {R : LR A} (t : X.Test R) (hu : IsUnit (t.tgt s)) :
    t.tgt x = N.act t * t.src x := by
  apply hu.mul_left_cancel
  rw [← map_mul, h t, Line.add_act, Units.val_mul, map_mul, hs t, mul_mul_mul_comm]

variable {N : Line X}

theorem Bpf.mem_of_mul_mem (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    {x : X.Fn} (es : s*x ∈ (L+N).sects) (et : t*x ∈ (M+N).sects) : x ∈ N.sects := by
  intro R u
  rcases h (X.map u.grid u.x) with h | h
  · exact bpf_div_one hs es u h
  · exact bpf_div_one ht et u h

/-- Exactness at the middle of Koszul on sections. -/
theorem Bpf.kernel (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects) {a b : X.Fn}
    (ha : a ∈ (L+N).sects) (hb : b ∈ (M+N).sects) (e : t*a = s*b) :
    ∃ x ∈ N.sects, a = s*x ∧ b = t*x := by
  obtain ⟨x,rfl,rfl⟩ := coprime_kernel h.isCoprime e
  exact ⟨_, h.mem_of_mul_mem hs ht ha hb,rfl,rfl⟩

end OAI.NumberTheory.BSD.RADCOM.AG
