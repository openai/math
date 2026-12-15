module

public import OAI.NumberTheory.Beal.Jets.Valuation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

/-- Value and linear proxy for its jet at a given precision. -/
structure Proxy (j : Jet p) (x : PadicAlgCl p) (dx : ℂ_[p]) (a : ℝ) : Prop where
  val : VBound p x a
  err : VBound p (j.D x - dx) a

theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)

theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b :=
  ⟨hx.val.mono h, hx.err.mono h⟩

theorem zero : j.Proxy 0 0 a :=
  ⟨VBound.zero, by rw [D_zero, sub_zero]; exact VBound.zero⟩

theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring

theorem sub (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x-y) (dx-dy) a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

end Proxy

end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩

theorem JBound.tighten (hx : JBound x a d) (h : VBound p x b) : JBound x b d :=
  ⟨h, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.add_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x+y) (min a b) (min d e) :=
  (hx.mono (min_le_left ..) (min_le_left ..)).add
    (hy.mono (min_le_right ..) (min_le_right ..))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem JBound.sub_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x-y) (min a b) (min d e) := by
  rw [sub_eq_add_neg]
  exact hx.add_min hy.neg

theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x+y) a (min d e) :=
  (hx.bound.add_min hy).exact (hx.val.add_of_lt hy.val h)

theorem JExact.add_of_ne (hx : JExact x a d) (hy : JExact y b e) (h : a ≠ b) :
    JExact (x+y) (min a b) (min d e) :=
  (hx.bound.add_min hy.bound).exact (hx.val.add_of_ne hy.val h)

theorem JExact.sub_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x-y) a (min d e) :=
  (hx.bound.sub_min hy).exact (hx.val.sub_of_lt hy.val h)

theorem JExact.sub_of_ne (hx : JExact x a d) (hy : JExact y b e) (h : a ≠ b) :
    JExact (x-y) (min a b) (min d e) :=
  (hx.bound.sub_min hy.bound).exact (hx.val.sub_of_ne hy.val h)

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast; linarith)

theorem JBound.div (hx : JBound x a d) (hy : JExact y b e) :
    JBound (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JExact.div (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))

theorem JExact.div_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono (le_min (by linarith) (by linarith))

theorem JExact.inv_loss (hx : JExact x a (a-d)) : JExact x⁻¹ (-a) (-a-d) :=
  hx.inv.mono (by linarith)

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx

theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)

end OAI.NumberTheory.Beal
