module

public import OAI.NumberTheory.BSD.C11.C.Axis.Prolong
import Mathlib.Tactic.NoncommRing

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Axis

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
variable {p : Frame k} {C : ℕ → AddSubgroup (Tors → R)}

structure RightLaw (p : Frame k) (B : ℕ) (C : ℕ → AddSubgroup (Tors → R)) : Prop
    extends Law p B C where
  right {n : ℕ} : B ≤ n → ∀ {f}, f ∈ C n → ∀ a : R, (fun r => f r * a) ∈ C n

lemma RightLaw.prolonged {B} (h : RightLaw p B C) : RightLaw p 0 (prolong p B C) where
  toLaw := h.toLaw.prolonged
  right _ _ hf a := prolong_map (fun f r => f r * a)
    (fun s f => funext fun r => (smul_mul_assoc (s r) (f r) a).symm)
    (fun _ hn _ hf => h.right hn hf a) _ _ hf

/-- Two coordinate operators plus two transport families. -/
@[ext] structure Packet (R : Type*) where
  X : R
  Y : R
  b : Tors → R
  c : Tors → R

local notation "σ" => algebraMap k R

/-- Chord identity in packet form. -/
structure Chord (p : Frame k) (v : Packet R) : Prop where
  b_zero : v.b 0 = 1
  c_zero : v.c 0 = -1
  eqn {r : Tors} : r ≠ 0 →
    v.c r * (σ (p.x r) - v.X) = v.b r * (σ (p.y r) - v.Y)

/-- Extracted packet. -/
structure Solution (p : Frame k) (C : ℕ → AddSubgroup (Tors → R))
    (v : Packet R) : Prop extends Chord p v where
  b_mem : v.b ∈ C 1
  c_mem : v.c ∈ C 2

variable {v w : Packet R}

/-- Geometric and invertibility conclusions. -/
structure Avoids (p : Frame k) (v : Packet R) : Prop where
  comm : Commute v.X v.Y
  cubic : v.Y ^ 2 = v.X ^ 3 - v.X
  b_unit (r : Tors) : IsUnit (v.b r)
  unit {r : Tors} : r ≠ 0 → IsUnit (σ (p.x r) - v.X)

/-- Pointwise intertwining. -/
structure Arrow (v w : Packet R) (H : Tors → R) : Prop where
  X : H 0 * v.X = w.X * H 0
  Y : H 0 * v.Y = w.Y * H 0
  b (r : Tors) : H r * v.b r = w.b r * H 0
  c (r : Tors) : H r * v.c r = w.c r * H 0

lemma Avoids.unique_c (hv : Avoids p v) (ch : Chord p v) (ch' : Chord p w)
    (hX : v.X = w.X) (hY : v.Y = w.Y) (hb : v.b = w.b) : v.c = w.c := by
  funext r
  by_cases hr : r = 0
  · rw [hr, ch.c_zero, ch'.c_zero]
  apply (hv.unit hr).mul_right_cancel
  rw [ch.eqn hr, hX, hY, hb, ch'.eqn hr]

private lemma smul_right (a : k) (u : R) : a • u = u * σ a :=
  (Algebra.smul_def ..).trans (Algebra.commutes ..)

namespace RightLaw

variable (h : RightLaw p 0 C)
include h

private lemma pad {n} {f} (hf : f ∈ C n) {m} (hm : n < m) : p.z • f ∈ C m := by
  induction m, hm using Nat.le_induction with
  | base => exact h.z (Nat.zero_le _) hf
  | succ m hm ih => simpa [← mul_smul] using h.z (Nat.zero_le _) ih

private lemma one {f g} (hf : f ∈ C 1) (hg : g ∈ C 1)
    (r) (eq : f r = g r) : f = g :=
  (h.mds (Nat.zero_le _)).unique (Finset.card_singleton r).ge hf hg (by simpa)

private lemma off {n} {f g} (hf : f ∈ C n) (hg : g ∈ C n)
    (eq : ∀ r : Tors, r ≠ 0 → f r = g r) : f = g :=
  (h.mds (Nat.zero_le _)).unique_infinite
    (Set.finite_singleton (0 : Tors)).infinite_compl hf hg eq

private lemma split₄ {f} (hf : f ∈ C 4) :
    ∃ c ∈ C 2, ∃ e ∈ C 2, f = p.x • c + p.z • e := by
  obtain ⟨a, ha, ha₀⟩ := (h.mds (Nat.zero_le 2)).interpolate_one (by decide) 0 (f 0)
  obtain ⟨g, hg, hg'⟩ := h.lift_zero (Nat.zero_le 3)
    ((C 4).sub_mem hf (h.x (Nat.zero_le _) ha)) (by simp [Pi.smul_apply', ha₀])
  obtain ⟨b, hb, hb₀⟩ := (h.mds (Nat.zero_le 1)).interpolate_one le_rfl 0 (g 0)
  obtain ⟨e, he, he'⟩ := h.lift_zero (Nat.zero_le 2)
    ((C 3).sub_mem hg (h.x (Nat.zero_le _) hb)) (by simp [Pi.smul_apply', hb₀])
  refine ⟨_, (C 2).add_mem ha (h.z (Nat.zero_le _) hb), e, he, ?_⟩
  rw [← sub_add_cancel f (p.x • a), ← hg', ← sub_add_cancel g (p.x • b), ← he',
    smul_add, ← mul_smul, p.z_mul_self, smul_add, smul_comm p.x p.z]
  abel

theorem exists_solution : ∃ v, Solution p C v := by
  obtain ⟨b, hb, hb₀⟩ := (h.mds (Nat.zero_le 1)).interpolate_one le_rfl 0 1
  obtain ⟨c, hc, e, he, eq⟩ := h.split₄ (h.y (Nat.zero_le 1) hb)
  have hc₀ : c 0 = -1 := by simpa [Pi.smul_apply', hb₀] using (congrFun eq 0).symm
  let X := e 0
  obtain ⟨a, ha, ha'⟩ := h.lift_zero (Nat.zero_le 1)
    ((C 2).add_mem he (h.right (Nat.zero_le _) hc X)) (by simp [hc₀, X])
  let Y := a 0
  have wa := h.one (h.right (Nat.zero_le _) hb Y) ha 0 (by simp [hb₀, Y])
  refine ⟨⟨X, Y, b, c⟩, ⟨hb₀, hc₀, ?_⟩, hb, hc⟩
  intro r hr
  change c r * (_ - X) = b r * (_ - Y)
  have eq₁ : b r * σ (p.y r) = c r * σ (p.x r) + e r := by
    simpa only [Pi.add_apply, Pi.smul_apply', p.z_eq_one hr, map_one, mul_one, smul_right]
      using congrFun eq r
  have eq₂ : b r * Y = e r + c r * X := by
    rw [← wa] at ha'
    simpa [Pi.smul_apply', p.z_eq_one hr] using congrFun ha' r
  rw [mul_sub, mul_sub, eq₁, eq₂]
  abel

/-- The basic degree estimate. -/
private lemma degree (X : R) {e} (he : e ∈ C 2) {n} {d} (hd : d ∈ C n)
    (eq : ∀ r, r ≠ 0 → d r * (σ (p.x r) - X) = e r) : d = 0 := by
  induction n generalizing d with
  | zero => exact (h.mds le_rfl).unique (I := ∅) (Nat.zero_le _) hd (C 0).zero_mem (by simp)
  | succ n ih =>
    have eq' : p.x • d = p.z • (fun r => d r * X) + p.z • e := by
      apply h.off (h.x (Nat.zero_le _) hd)
        ((C _).add_mem (h.pad (h.right (Nat.zero_le _) hd X) (by omega))
          (h.pad he (by omega)))
      intro r hr
      rw [Pi.smul_apply', Pi.add_apply, Pi.smul_apply', Pi.smul_apply',
        p.z_eq_one hr, one_smul, one_smul, smul_right, ← eq r hr, mul_sub]
      abel
    have d₀ : d 0 = 0 := by simpa [Pi.smul_apply'] using congrFun eq' 0
    obtain ⟨f, hf, rfl⟩ := h.lift_zero (Nat.zero_le _) hd d₀
    rw [ih hf, smul_zero]
    exact fun r hr => by simpa [Pi.smul_apply', p.z_eq_one hr] using eq r hr

private lemma rigid (hv : Solution p C v) {n} {d} (hd : d ∈ C n)
    (X E F : R)
    (eq : ∀ r, r ≠ 0 → d r * (σ (p.x r) - X) = v.b r * E + v.c r * F) :
    d = 0 ∧ E = 0 ∧ F = 0 := by
  let b := fun r => v.b r * E
  let e := p.z • b + (fun r => v.c r * F)
  have hb : b ∈ C 1 := h.right (Nat.zero_le _) hv.b_mem E
  have he : e ∈ C 2 := (C _).add_mem (h.z (Nat.zero_le _) hb)
    (h.right (Nat.zero_le _) hv.c_mem F)
  have eq' (r) (hr : r ≠ 0) : d r * (σ (p.x r) - X) = e r := by
    simp [eq _ hr, e, b, Pi.smul_apply', p.z_eq_one hr]
  have d0 := h.degree X he hd eq'
  have e0 : e = 0 := h.off he (C 2).zero_mem fun r hr => by simp [← eq' _ hr, d0]
  have f0 : F = 0 := by simpa [e, Pi.smul_apply', hv.c_zero] using congrFun e0 0
  have b0 : b = 0 := h.off hb (C 1).zero_mem fun r hr => by
    simpa [e, Pi.smul_apply', p.z_eq_one hr, f0] using congrFun e0 r
  exact ⟨d0, by simpa [b, hv.b_zero] using congrFun b0 0, f0⟩

omit h in
private lemma comm_diff (a : k) (u U U' : R) :
    u * (σ a - U) = (σ a - U') * u - (u * U - U' * u) := by
  rw [mul_sub, sub_mul, Algebra.commutes]; abel

theorem naturality {A : ℕ → AddSubgroup (Tors → R)}
    (hv : Solution p A v) (hw : Solution p C w) (H : Tors → R)
    (map : ∀ n f, f ∈ A n → H * f ∈ C n) : Arrow v w H := by
  have hb' := h.one (map _ _ hv.b_mem) (h.right (Nat.zero_le _) hw.b_mem (H 0))
    0 (by simp [hv.b_zero, hw.b_zero])
  have hb (r) : H r * v.b r = w.b r * H 0 := congrFun hb' r
  have hd := (C 2).sub_mem (map _ _ hv.c_mem) (h.right (Nat.zero_le _) hw.c_mem (H 0))
  suffices aux : ∀ r, r ≠ 0 →
      (H r * v.c r - w.c r * H 0) * (σ (p.x r) - v.X) =
        w.b r * -(H 0 * v.Y - w.Y * H 0) + w.c r * (H 0 * v.X - w.X * H 0) by
    obtain ⟨d0, e0, f0⟩ := h.rigid hw hd _ _ _ aux
    exact ⟨sub_eq_zero.mp f0, sub_eq_zero.mp (neg_eq_zero.mp e0), hb,
      congrFun (sub_eq_zero.mp d0)⟩
  intro r hr
  rw [sub_mul, mul_assoc, hv.eqn hr, ← mul_assoc, hb,
    mul_assoc (w.b r), comm_diff _ _ _ w.Y,
    mul_assoc (w.c r), comm_diff (p.x r) _ _ w.X,
    mul_sub (w.c r), ← mul_assoc (w.c r), hw.eqn hr,
    mul_sub (w.b r), ← mul_assoc (w.b r), mul_neg]
  abel

theorem unique (hv : Solution p C v) (hw : Solution p C w) : v = w := by
  have hw' := h.naturality hv hw 1 fun _ _ hf => by simpa using hf
  exact Packet.ext (by simpa using hw'.X) (by simpa using hw'.Y)
    (funext (by simpa using hw'.b)) (funext (by simpa using hw'.c))

lemma unit_b (hv : Solution p C v) (r : Tors) : IsUnit (v.b r) := by
  obtain ⟨a, ha, har⟩ := (h.mds (Nat.zero_le 1)).interpolate_one le_rfl r 1
  have ba := h.one (h.right (Nat.zero_le _) hv.b_mem (a 0)) ha 0 (by simp [hv.b_zero])
  have ab := h.one (h.right (Nat.zero_le _) ha (v.b r)) hv.b_mem r (by simp [har])
  exact ⟨⟨v.b r, a 0, (congrFun ba r).trans har, (congrFun ab 0).trans hv.b_zero⟩, rfl⟩

omit h in
private lemma error (x y X Y b c : R) (cyx : y * x = x * y) (cxX : Commute x X)
    (cxY : x * Y = Y * x) (cyX : y * X = X * y) (cyY : y * Y = Y * y)
    (cub : y ^ 2 = x ^ 3 - x) (eq : c * (x - X) = b * (y - Y)) :
    (c * (y + Y) - b * (x ^ 2 + x * X + X ^ 2 - 1)) * (x - X) =
      b * (X ^ 3 - X - Y ^ 2) + c * (X * Y - Y * X) := by
  have s : (y + Y) * (x - X) = (x - X) * (y + Y) + (X * Y - Y * X) := by
    noncomm_ring [cyx, cyX, cxY]
  have t : (y - Y) * (y + Y) = y ^ 2 - Y ^ 2 := by noncomm_ring [cyY]
  have u : (x ^ 2 + x * X + X ^ 2 - 1) * (x - X) = y ^ 2 - (X ^ 3 - X) := by
    rw [cub]
    noncomm_ring [cxX.eq, cxX.left_comm]
  rw [sub_mul, mul_assoc b, u, mul_assoc c, s, mul_add, ← mul_assoc, eq, mul_assoc, t]
  simp only [mul_sub]
  abel

private lemma relations (hv : Solution p C v) :
    Commute v.X v.Y ∧ v.Y ^ 2 = v.X ^ 3 - v.X ∧
    ∀ r, r ≠ 0 → v.c r * (σ (p.y r) + v.Y) =
      v.b r * ((σ (p.x r)) ^ 2 + σ (p.x r) * v.X + v.X ^ 2 - 1) := by
  let xb := p.x • v.b
  have hxb : xb ∈ C 3 := h.x (Nat.zero_le _) hv.b_mem
  let d := (p.y • v.c + p.z • (fun r => v.c r * v.Y)) -
    (p.x • xb + p.z • (fun r => xb r * v.X) +
      p.z • (fun r => v.b r * (v.X ^ 2 - 1)))
  have hd : d ∈ C 5 :=
    (C 5).sub_mem
      ((C 5).add_mem (h.y (Nat.zero_le _) hv.c_mem)
        (h.pad (h.right (Nat.zero_le _) hv.c_mem _) (by decide)))
      ((C 5).add_mem
        ((C 5).add_mem (h.x (Nat.zero_le _) hxb)
          (h.pad (h.right (Nat.zero_le _) hxb _) (by decide)))
        (h.pad (h.right (Nat.zero_le _) hv.b_mem _) (by decide)))
  have dd (r) (hr : r ≠ 0) :
      d r = v.c r * (σ (p.y r) + v.Y) -
        v.b r * ((σ (p.x r)) ^ 2 + σ (p.x r) * v.X + v.X ^ 2 - 1) := by
    simp only [d, xb, Pi.sub_apply, Pi.add_apply, Pi.smul_apply', p.z_eq_one hr,
      smul_right, map_one, mul_one, sq, mul_assoc, mul_add]
    simp only [mul_sub, mul_add, add_sub_assoc]
  obtain ⟨d0, e0, f0⟩ := h.rigid hv hd v.X (v.X ^ 3 - v.X - v.Y ^ 2)
    (v.X * v.Y - v.Y * v.X) fun r hr => by
      have cub : (σ (p.y r)) ^ 2 = (σ (p.x r)) ^ 3 - σ (p.x r) := by
        rw [← map_pow, p.cubic hr, map_sub, map_pow]
      rw [dd r hr]
      exact error _ _ _ _ _ _ (Algebra.commutes ..) (Algebra.commutes ..)
        (Algebra.commutes ..) (Algebra.commutes ..) (Algebra.commutes ..) cub (hv.eqn hr)
  exact ⟨sub_eq_zero.mp f0, (sub_eq_zero.mp e0).symm, fun r hr =>
    sub_eq_zero.mp ((dd r hr).symm.trans (congrFun d0 r))⟩

omit h in
private lemma deriv_ne [CharZero k] {x : k} (hx : x ^ 3 - x = 0) :
    3 * x ^ 2 - 1 ≠ 0 := by
  have : x * (x ^ 2 - 1) = 0 := by rwa [mul_sub, mul_one, ← pow_succ']
  rcases mul_eq_zero.mp this with rfl | he
  · simp
  · rw [sub_eq_zero.mp he]
    norm_num

omit h in
private lemma tangent (a x X Y : R)
    (comm : x * X = X * x)
    (ha : a * (x - X) = -Y)
    (hb : a * Y = x ^ 2 + x * X + X ^ 2 - 1) :
    (2 * x + X - a ^ 2) * (x - X) = 3 * x ^ 2 - 1 := by
  rw [sub_mul, sq a, mul_assoc a, ha, mul_neg, hb]
  noncomm_ring [comm]

theorem avoids [CharZero k] [IsDedekindFiniteMonoid R] (hv : Solution p C v) :
    Avoids p v := by
  obtain ⟨comm, cub, rel⟩ := h.relations hv
  have u := h.unit_b hv
  refine ⟨comm, cub, u, ?_⟩
  let a (r) : R := ↑(u r).unit⁻¹ * v.c r
  have eq (r) (hr : r ≠ 0) : a r * (σ (p.x r) - v.X) = σ (p.y r) - v.Y := by
    dsimp only [a]
    rw [mul_assoc, hv.eqn hr, ← mul_assoc, (u r).val_inv_mul, one_mul]
  intro r hr
  by_cases y : p.y r = 0
  · have eq' : a r * v.Y =
        (σ (p.x r)) ^ 2 + σ (p.x r) * v.X + v.X ^ 2 - 1 := by
      have e := rel r hr
      rw [y, map_zero, zero_add] at e
      dsimp only [a]
      rw [mul_assoc, e, ← mul_assoc, (u r).val_inv_mul, one_mul]
    apply isUnit_of_mul_isUnit_right (x := 2 * σ (p.x r) + v.X - (a r) ^ 2)
    rw [tangent _ _ _ v.Y (Algebra.commutes ..) (by simp [eq r hr, y]) eq']
    have ne := deriv_ne (x := p.x r) (by simp [← p.cubic hr, y])
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr ne).map σ
  · have eq' := eq (-r) (neg_ne_zero.mpr hr)
    rw [p.x_neg, p.y_neg hr, map_neg] at eq'
    apply isUnit_of_mul_isUnit_right (x := a r - a (-r))
    rw [sub_mul, eq _ hr, eq', sub_sub_sub_cancel_right, sub_neg_eq_add,
      ← map_add, ← two_mul]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero y)).map σ

end RightLaw

end OAI.NumberTheory.BSD.C11.Axis
