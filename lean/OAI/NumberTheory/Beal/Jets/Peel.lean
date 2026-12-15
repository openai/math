module

public import OAI.NumberTheory.Beal.Jets.Cast

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}

/-- Keep full precision by not subtracting 1 after powering but using the
known proximity to 1 at the input. -/
theorem Jet.Proxy.pow_sub_one {j : Jet p} {dx : ℂ_[p]}
    (hx : j.Proxy (x - 1) dx h) (hh : 0 ≤ h) (n : ℕ) :
    j.Proxy (x^n - 1) (n * (x : ℂ_[p])^(n-1) * dx) h := by
  have hx' : j.Proxy x dx 0 := by simpa using (hx.mono hh).add one
  induction n with
  | zero => simpa using (zero (j:=j) (a:=h))
  | succ n ih =>
    have h₁ := ih.mul hx'
    rw [add_zero] at h₁
    convert h₁.add hx using 1
    · ring
    · simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Nat.cast_succ, Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem JBound.peel_one {n : ℕ} (hx : JBound (x^n - 1) m (m-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-1) (m-w)) (hm : w < m) :
    JBound (x-1) (m-w) (m-w-1) := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear (sub_pos.mpr hm)
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one (sub_nonneg.mpr hm.le) n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [show w + (m-w-1) = m-1 by ring]
  exact (hproxy.der_iff (by linarith)).mp (hx.der j)

theorem JBound.peel {n : ℕ} (hx : JBound (x^n - y^n) m (m-1))
    (hy : JExact y 0 (0-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-y) (m-w)) (hm : w < m) :
    JBound (x-y) (m-w) (m-w-1) := by
  have hne := hy.val.ne
  have hz := hx.div_loss (hy.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow, mul_zero, sub_zero] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (hz.peel_one hn hw hnear' hm).mul_loss hy.bound
  rwa [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero] at h

theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two

theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) :
    JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)

private theorem peel_sq_aux (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w)
    (hl : ‖x-y‖ ≤ ‖x+y‖) :
    JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1) := by
  have he : JExact (2*y) w (w-1) := by
    simpa only [add_zero] using (JExact.two_of ht).mul_loss hy
  have eq : x+y - (x-y) = 2*y := by ring
  have hle : ‖2*y‖ ≤ ‖x+y‖ := by
    rw [← eq, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, max_eq_left hl]
  have near : VBound p (x-y) (m-w) := by
    apply he.val.cancel_left
    rw [add_sub_cancel]
    apply hx.val.bound.of_norm_le
    rw [sq_sub_sq, norm_mul, norm_mul (x+y)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h₁ := hx.bound.peel hy (by simpa using ht) ht.two_le near hm
  have h₂ : JBound (x+y) w (w-1) := by
    rw [← sub_add_cancel (x+y) (x-y), eq]
    exact he.bound.add (h₁.mono hm' (by linarith))
  have h₂v : VExact p (x+y) w := le_antisymm h₂.val (by rwa [← he.val])
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact ⟨h₁.exact h₁v, h₂.exact h₂v⟩

theorem JExact.peel_sq (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1)) ∨
    (JExact (x+y) (m-w) (m-w-1) ∧ JExact (x-y) w (w-1)) := by
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · exact Or.inl (peel_sq_aux hx hy ht hm hm' h)
  · right
    rw [← sub_neg_eq_add, sub_eq_add_neg x y]
    exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm'
      (by rwa [sub_neg_eq_add, ← sub_eq_add_neg])

theorem JExact.peel_sq_one (hx : JExact (x^2 - 1) m (m-1))
    (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-1) (m-w) (m-w-1) ∧ JExact (x+1) w (w-1)) ∨
    (JExact (x+1) (m-w) (m-w-1) ∧ JExact (x-1) w (w-1)) :=
  peel_sq (by rwa [one_pow]) (one.mono (by norm_num)) ht hm hm'

end OAI.NumberTheory.Beal
