module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

variable {R : Type*} [Ring R]

/-- Clearance context: integral subring and a denominator base. -/
structure Chart (R : Type*) [Ring R] where
  A : Subring R
  d : ℕ
  pos : 0 < d

namespace Chart

variable (c : Chart R) [Algebra ℚ R]

/-- Scaling by the common denominator. -/
def dil (a : ℤ) (x : R) : R := ((c.d : ℚ) ^ a) • x

def Clears (a : ℤ) (x : R) : Prop := c.dil a x ∈ c.A

omit [Algebra ℚ R] in
theorem dne : (c.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'

@[simp] theorem zero_dil (x : R) : c.dil 0 x = x := by
  rw [dil, zpow_zero, one_smul]

theorem dil_nat (a : ℕ) (x : R) : c.dil a x = (c.d ^ a) • x := by
  rw [dil, zpow_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem dil_dil (a b : ℤ) (x : R) : c.dil a (c.dil b x) = c.dil (a+b) x := by
  unfold dil
  rw [smul_smul, zpow_add₀ c.dne]

theorem dil_mul (a b : ℤ) (x y : R) :
    c.dil (a+b) (x*y) = c.dil a x * c.dil b y := by
  unfold dil
  rw [smul_mul_smul_comm, zpow_add₀ c.dne]

@[simp] theorem dil_zero (a : ℤ) : c.dil a 0 = 0 := smul_zero _
theorem dil_add (a : ℤ) (x y : R) : c.dil a (x+y) = c.dil a x + c.dil a y := smul_add _ _ _
theorem dil_neg (a : ℤ) (x : R) : c.dil a (-x) = -(c.dil a x) := smul_neg _ _
theorem dil_sub (a : ℤ) (x y : R) : c.dil a (x-y) = c.dil a x - c.dil a y := smul_sub _ _ _

@[simp] theorem zero_clears (x : R) : c.Clears 0 x ↔ x ∈ c.A := by
  rw [Clears, zero_dil]

theorem clears_zero (a : ℤ) : c.Clears a 0 := by
  rw [Clears, dil_zero]
  exact c.A.zero_mem

variable {c} {a b : ℤ} {x y : R}

theorem Clears.add (hx : c.Clears a x) (hy : c.Clears a y) : c.Clears a (x+y) := by
  rw [Clears, dil_add]
  exact c.A.add_mem hx hy

theorem Clears.neg (hx : c.Clears a x) : c.Clears a (-x) := by
  rw [Clears, dil_neg]
  exact c.A.neg_mem hx

theorem Clears.sub (hx : c.Clears a x) (hy : c.Clears a y) : c.Clears a (x-y) := by
  rw [Clears, dil_sub]
  exact c.A.sub_mem hx hy

theorem Clears.mul (hx : c.Clears a x) (hy : c.Clears b y) : c.Clears (a+b) (x*y) := by
  rw [Clears, dil_mul]
  exact c.A.mul_mem hx hy

theorem Clears.mono (hx : c.Clears a x) (hab : a ≤ b) : c.Clears b x := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab
  rw [Clears, add_comm, ← dil_dil, dil_nat]
  exact nsmul_mem hx _

theorem clears_one (c : Chart R) (ha : 0 ≤ a) : c.Clears a 1 :=
  ((c.zero_clears _).mpr c.A.one_mem).mono ha

end Chart

variable {c : Chart R}

/-- Update at augmentation `s` (used for `1` and `0`). -/
def upd (p : R) (x : R) (s : R) : R := s*p + p*x*(1-p)

variable {a b : ℤ} {p q x y s : R}

theorem upd_shift (p x s : R) :
    upd p x s - s = (p*x-s)*(1-p) := by
  unfold upd
  grind

theorem upd_fact (x : R) (hc : Commute p s) :
    upd p x s = p*(s + x*(1-p)) := by
  rw [upd, mul_add, hc.eq, mul_assoc]

theorem upd_diff (p q x s : R) :
    upd p x s - upd q x s = (s-q*x)*(p-q) + (p-q)*x*(1-p) := by
  unfold upd
  grind

theorem upd_change (p x s : R) :
    upd p x s - x = (p-1)*x*(1-p) - (x-s)*p := by
  unfold upd
  grind

theorem upd_add (p x y s t : R) :
    upd p (x+y) (s+t) = upd p x s + upd p y t := by
  unfold upd
  grind

theorem upd_sub (p x y s t : R) :
    upd p (x-y) (s-t) = upd p x s - upd p y t := by
  unfold upd
  grind

@[simp] theorem upd_zero (p : R) : upd p 0 0 = 0 := by simp [upd]

section
variable [Algebra ℚ R]

theorem Chart.Clears.update (hp : c.Clears a p) (hx : c.Clears b x)
    (hs : c.Clears b s) (ha : 0 ≤ a) :
    c.Clears (2*a+b) (upd p x s) :=
  ((hs.mul hp).mono (by omega)).add
    (((hp.mul hx).mul ((c.clears_one ha).sub hp)).mono (by omega))

/-- Change in an integral update; used for a possibly very divisible difference. -/
theorem Chart.Clears.upd_diff_integral (hd : c.Clears a (p-q))
    (hp : c.Clears 0 p) (hq : c.Clears 0 q) (hx : c.Clears b x) (hs : c.Clears b s) :
    c.Clears (a+b) (upd p x s - upd q x s) := by
  rw [upd_diff]
  exact (((hs.sub ((hq.mul hx).mono (by omega))).mul hd).mono (by omega)).add
    (((hd.mul hx).mul ((c.clears_one le_rfl).sub hp)).mono (by omega))

end

/-- Prefix and tail projectors. -/
structure Flag (R : Type*) where
  k : R
  u : R

namespace Flag

/-- Flag constraint, exact (a simplification here). -/
structure Holds (f : Flag R) (x s : R) : Prop where
  head : f.k*x = f.k*s
  tail : x*f.u = 0

variable {f : Flag R} {t : R}

theorem holds_zero (f : Flag R) : f.Holds 0 0 := ⟨rfl, zero_mul _⟩

theorem Holds.add (hx : f.Holds x s) (hy : f.Holds y t) : f.Holds (x+y) (s+t) := by
  constructor
  · rw [mul_add, hx.head, hy.head, mul_add]
  · rw [add_mul, hx.tail, hy.tail, add_zero]

theorem Holds.sub (hx : f.Holds x s) (hy : f.Holds y t) : f.Holds (x-y) (s-t) := by
  constructor
  · rw [mul_sub, hx.head, hy.head, mul_sub]
  · rw [sub_mul, hx.tail, hy.tail, sub_self]

theorem Holds.update (hp : f.Holds p 1) (hx : f.Holds x s) :
    f.Holds (upd p x s) s := by
  constructor
  · rw [← sub_eq_zero, ← mul_sub, upd_shift, ← mul_assoc, mul_sub f.k, ← mul_assoc,
      hp.head, mul_one, hx.head, sub_self, zero_mul]
  · rw [upd, add_mul, mul_assoc, hp.tail, mul_zero, zero_add, mul_assoc, sub_mul, hp.tail,
      one_mul, sub_zero, mul_assoc, hx.tail, mul_zero]

end Flag

/-- A rank function (only the laws needed here). -/
structure Rk (R : Type*) [Ring R] where
  r : R → ℝ
  add : ∀ x y, r (x+y) ≤ r x + r y
  mul_left : ∀ x y, r (x*y) ≤ r x
  mul_right : ∀ x y, r (x*y) ≤ r y

namespace Rk

variable (rk : Rk R)

theorem update_diff (p q x s : R) :
    rk.r (upd p x s - upd q x s) ≤ 2*rk.r (p-q) := by
  rw [upd_diff, two_mul]
  exact (rk.add _ _).trans (add_le_add (rk.mul_right _ _)
    ((rk.mul_left _ _).trans (rk.mul_left _ _)))

theorem update_zero (p x : R) : rk.r (upd p x 0) ≤ rk.r x := by
  rw [upd, zero_mul, zero_add]
  exact (rk.mul_left _ _).trans (rk.mul_right _ _)

theorem update_lip (p q x y s : R) :
    rk.r (upd p x s - upd q y s) ≤ rk.r (x-y) + 2*rk.r (p-q) := by
  rw [← sub_add_sub_cancel (upd p x s) (upd p y s) (upd q y s), ← upd_sub, sub_self]
  exact (rk.add _ _).trans (add_le_add (rk.update_zero _ _) (rk.update_diff _ _ _ _))

end Rk

/-- One of the image length gauges in a test. -/
structure Gauge (c : Chart R) where
  f : R → ℝ
  add : ∀ {x y}, x ∈ c.A → y ∈ c.A → f (x+y) ≤ f x + f y
  neg : ∀ {x}, x ∈ c.A → f (-x) = f x
  nsmul : ∀ (n : ℕ) {x}, x ∈ c.A → f (n • x) ≤ f x

namespace Gauge
variable [Algebra ℚ R]

structure Bound (g : Gauge c) (a : ℤ) (x : R) (ε : ℝ) : Prop where
  clears : c.Clears a x
  le : g.f (c.dil a x) ≤ ε

variable {g : Gauge c} {ε δ : ℝ}

theorem Bound.weaken (h : g.Bound a x ε) (he : ε ≤ δ) : g.Bound a x δ :=
  ⟨h.clears, h.le.trans he⟩

theorem Bound.mono (h : g.Bound a x ε) (hab : a ≤ b) : g.Bound b x ε := by
  refine ⟨h.clears.mono hab, ?_⟩
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab
  rw [add_comm, ← c.dil_dil, c.dil_nat]
  exact (g.nsmul _ h.clears).trans h.le

theorem Bound.add (h : g.Bound a x ε) (h' : g.Bound a y δ) :
    g.Bound a (x+y) (ε+δ) := by
  refine ⟨h.clears.add h'.clears, ?_⟩
  rw [c.dil_add]
  exact (g.add h.clears h'.clears).trans (add_le_add h.le h'.le)

theorem Bound.neg (h : g.Bound a x ε) : g.Bound a (-x) ε := by
  refine ⟨h.clears.neg, ?_⟩
  rw [c.dil_neg, g.neg h.clears]
  exact h.le

theorem Bound.sub (h : g.Bound a x ε) (h' : g.Bound a y δ) :
    g.Bound a (x-y) (ε+δ) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

end Gauge

/-- The three gauges and their interplay under composition. Think
of `ξ` as output leakage after a quotient and `η` as input leakage on
the subobject. The `splice` inequality corresponds to factoring on
the preimage of that subobject (the rest costs at most `ξ`). -/
structure Test (c : Chart R) where
  ρ : Gauge c
  ξ : Gauge c
  η : Gauge c
  ρmul : ∀ {x y}, x ∈ c.A → y ∈ c.A → ρ.f (x*y) ≤ ρ.f x
  ξmul : ∀ {x y}, x ∈ c.A → y ∈ c.A → ξ.f (x*y) ≤ ξ.f x
  ηmul : ∀ {x y}, x ∈ c.A → y ∈ c.A → η.f (x*y) ≤ η.f y
  splice : ∀ {x y}, x ∈ c.A → y ∈ c.A → ρ.f (x*y) ≤ η.f x + ξ.f y

namespace Test

variable [Algebra ℚ R] {t : Test c} {ε δ : ℝ}

theorem rho_mul (hx : t.ρ.Bound a x ε) (hy : c.Clears b y) :
    t.ρ.Bound (a+b) (x*y) ε := by
  refine ⟨hx.clears.mul hy, ?_⟩
  rw [c.dil_mul]
  exact (t.ρmul hx.clears hy).trans hx.le

theorem xi_mul (hx : t.ξ.Bound a x ε) (hy : c.Clears b y) :
    t.ξ.Bound (a+b) (x*y) ε := by
  refine ⟨hx.clears.mul hy, ?_⟩
  rw [c.dil_mul]
  exact (t.ξmul hx.clears hy).trans hx.le

theorem mul_eta (hx : c.Clears a x) (hy : t.η.Bound b y ε) :
    t.η.Bound (a+b) (x*y) ε := by
  refine ⟨hx.mul hy.clears, ?_⟩
  rw [c.dil_mul]
  exact (t.ηmul hx hy.clears).trans hy.le

theorem spliced (hx : t.η.Bound a x ε) (hy : t.ξ.Bound b y δ) :
    t.ρ.Bound (a+b) (x*y) (ε+δ) := by
  refine ⟨hx.clears.mul hy.clears, ?_⟩
  rw [c.dil_mul]
  exact (t.splice hx.clears hy.clears).trans (add_le_add hx.le hy.le)

structure Pass (t : Test c) (a : ℤ) (x s : R) (ε : ℝ) : Prop where
  proj : t.ξ.Bound a x ε
  at_sub : t.η.Bound a (x-s) ε

theorem Pass.mono (h : t.Pass a x s ε) (hab : a ≤ b) : t.Pass b x s ε :=
  ⟨h.proj.mono hab, h.at_sub.mono hab⟩

theorem Pass.weaken (h : t.Pass a x s ε) (he : ε ≤ δ) : t.Pass a x s δ :=
  ⟨h.proj.weaken he, h.at_sub.weaken he⟩

theorem Pass.clears (h : t.Pass a x s ε) : c.Clears a x := h.proj.clears

/-- Updating by a trial passing at augmentation one achieves the same
error. (Factoring with `upd_shift` saves a factor of two.) -/
theorem Pass.update (hp : t.Pass a p 1 ε) (hx : c.Clears b x)
    (hs : c.Clears b s) (ha : 0 ≤ a) (hc : Commute p s) :
    t.Pass (2*a+b) (upd p x s) s ε := by
  have hp' : t.η.Bound a (1-p) ε := by
    rw [← neg_sub]
    exact hp.at_sub.neg
  constructor
  · rw [upd_fact x hc]
    have ht := hx.mul hp'.clears
    exact (xi_mul hp.proj ((hs.mono (by omega)).add ht)).mono (by omega)
  · rw [upd_shift]
    exact (mul_eta ((hp.clears.mul hx).sub (hs.mono (by omega))) hp').mono (by omega)

/-- If the input also passed the tests, the update changes it only a
little. In particular if both errors are zero we have literal stationarity
on clearing and reducing at this sensor. -/
theorem Pass.change (hp : t.Pass a p 1 ε) (hx : t.Pass b x s δ)
    (ha : 0 ≤ a) :
    t.ρ.Bound (2*a+b) (upd p x s - x) (2*(ε+δ)) := by
  have h₁ := rho_mul (spliced hp.at_sub hx.proj) ((c.clears_one ha).sub hp.clears)
  have h₂ := spliced hx.at_sub hp.proj
  rw [upd_change, show 2*(ε+δ) = ε+δ+(δ+ε) by grind]
  exact (h₁.mono (by omega)).sub (h₂.mono (by omega))

end Test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
