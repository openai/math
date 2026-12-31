module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-!
# The use of a good rational grid

Elementary arithmetic as in ADS `tglide` "Two rational grids for each stage".
A grid p/q with price −s denominator can afford a cost 2s to keep small
combinations of time drift and spin rotation off the grid. See `Gap`.
Higher charges in the oscillator, or higher spin multiples, won't cost
anything to *test individually* in the placement; we can apply this
arithmetic after the fact.

* `Gap.rational_fast` includes commensurable clocks.
* `Gap.fast_harmonic` includes the oscillator shift when the drift/spin
  pair is nonzero.
* `Gap.homogeneous` treats pure oscillator shifts. Here we can have a
  smaller gap (on the scale of the detuning).
* `Gap.stable` handles small changes of geometry.

These are in price notation. For example `Low (2*s) x` is a lower bound
on the size of x (an upper bound on valuation). `IntK` is integer in the
zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Grid

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Displacement of oscillator frequency from the rational point. -/
def dx {R : Type} [Field R] (g : Grid R) (Φ : R) : R := Φ - g.p / g.q

variable [Zoom]

/-- Good grid for (τ,Ω), independently of oscillator detuning.
`s` prices the denominator. -/
structure Gap (g : Grid K) (τ Ω : K) (s : ℝ) : Prop where
  sign : 0 < s
  p_int : IntK g.p
  q_int : IntK g.q
  q_pos : 0 < g.q
  q_exact : ExactPrice (-s) g.q
  bezout : ∃ u v, IntK u ∧ IntK v ∧ g.p*u + (2*g.q)*v = 1
  fast {a b j} : IntK a → IntK b → IntK j → (a ≠ 0 ∨ b ≠ 0) →
    Price (-s/1000) a → Price (-s/1000) b →
    Low (2*s) (τ*a + Ω*b + j/(2*g.q))

variable {g : Grid K} {τ Ω : K} {s : ℝ}

theorem Gap.stable {τ' Ω' : K} (h : g.Gap τ Ω s)
    (ht : High (2.001*s) (τ' - τ)) (ho : High (2.001*s) (Ω' - Ω)) :
    g.Gap τ' Ω' s := by
  refine { h with fast := ?_ }
  intro a b j ia ib ij ne ha hb
  have good := h.fast ia ib ij ne ha hb
  have err := (ht.mul_price ha).add (ho.mul_price hb)
  rw [show 2.001*s + -s/1000 = 2*s by ring] at err
  rw [show τ'*a + Ω'*b + j/(2*g.q) =
    τ*a + Ω*b + j/(2*g.q) + ((τ' - τ)*a + (Ω'-Ω)*b) by ring]
  exact good.add err

/-- The pair (a,b) may have a small common denominator d. -/
theorem Gap.rational_fast (h : g.Gap τ Ω s)
    {d a b j : K}
    (hd : d ≠ 0) (id : IntK d) (pd : Price (-s/2000) d)
    (ia : IntK (d*a)) (ib : IntK (d*b)) (ij : IntK j)
    (ne : a ≠ 0 ∨ b ≠ 0)
    (pa : Price (-s/2000) a) (pb : Price (-s/2000) b) :
    Low (2.001*s) (τ*a + Ω*b + j/(2*g.q)) := by
  intro he
  have w : -s/1000 ≤ -s/2000 + -s/2000 := (by ring : -s/1000 = _).le
  apply h.fast ia ib (id.mul ij)
    (ne.imp (mul_ne_zero hd) (mul_ne_zero hd)) ((pd.mul pa).mono w) ((pd.mul pb).mono w)
  rw [show τ*(d*a) + Ω*(d*b) + d*j/(2*g.q) =
    d * (τ*a + Ω*b + j/(2*g.q)) by ring]
  exact (pd.mul_high he).mono (by linarith only [h.sign])

private theorem two_int : IntK 2 := by
  simpa using IntK.natCast 2

private theorem two_exact : ExactPrice 0 (2:K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)

private theorem harmonic_eq (hq : g.q ≠ 0) (j ℓ Φ : K) :
    j + ℓ*Φ/2 = (2*g.q*j + g.p*ℓ)/(2*g.q) + ℓ*g.dx Φ/2 := by
  unfold dx
  field_simp
  ring

private theorem cheap_half {x : K} (h : High s x) : High s (x/2) := by
  simpa only [sub_zero] using h.div two_exact.low

/-- With oscillator shift. -/
theorem Gap.fast_harmonic (h : g.Gap τ Ω s)
    {d a b j ℓ Φ : K}
    (hd : d ≠ 0) (id : IntK d) (pd : Price (-s/2000) d)
    (ia : IntK (d*a)) (ib : IntK (d*b)) (ij : IntK j) (il : IntK ℓ)
    (ne : a ≠ 0 ∨ b ≠ 0)
    (pa : Price (-s/2000) a) (pb : Price (-s/2000) b)
    (small : High (2.001*s) (ℓ*g.dx Φ)) :
    Low (2.001*s) (τ*a + Ω*b + (j + ℓ*Φ/2)) := by
  rw [harmonic_eq h.q_pos.ne' j ℓ Φ, ← add_assoc]
  have ip := ((two_int.mul h.q_int).mul ij).add (h.p_int.mul il)
  exact (h.rational_fast hd id pd ia ib ip ne pa pb).add (cheap_half small)

private theorem int_low {x : K} (hi : IntK x) (hne : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [abs_of_neg h] using IntK.zero.add_one_le hi.neg (neg_pos.mpr h)
  · simpa [abs_of_pos h] using IntK.zero.add_one_le hi h

private theorem Gap.two_q (h : g.Gap τ Ω s) : ExactPrice (-s) (2*g.q) := by
  simpa only [zero_add] using two_exact.mul h.q_exact

/-- The homogeneous dichotomy. In the second case, if ℓ is
nonzero its magnitude is at least 2q. -/
theorem Gap.homogeneous (h : g.Gap τ Ω s)
    {j ℓ Φ : K} (ij : IntK j) (il : IntK ℓ) (small : High s (ℓ*g.dx Φ)) :
    Low s (j + ℓ*Φ/2) ∨
      (j + ℓ*Φ/2 = ℓ*g.dx Φ/2 ∧ ∃ k, IntK k ∧ ℓ = 2*g.q*k) := by
  rw [harmonic_eq h.q_pos.ne' j ℓ Φ]
  by_cases hz : 2*g.q*j + g.p*ℓ = 0
  · right
    refine ⟨by rw [hz, zero_div, zero_add], ?_⟩
    obtain ⟨u,v,iu,iv,e⟩ := h.bezout
    refine ⟨v*ℓ - u*j, (iv.mul il).sub (iu.mul ij), ?_⟩
    linear_combination -ℓ*e + u*hz
  · left
    refine Low.add ?_ (cheap_half small)
    have ip := ((two_int.mul h.q_int).mul ij).add (h.p_int.mul il)
    simpa using (int_low ip hz).div h.two_q.price h.two_q.ne_zero

/-- In particular small nonzero homogeneous shifts are cheap. -/
theorem Gap.small_homogeneous (h : g.Gap τ Ω s)
    {j ℓ Φ : K} (ij : IntK j) (il : IntK ℓ) (ne : ℓ ≠ 0)
    (short : High (-s) ℓ) (small : High s (ℓ*g.dx Φ)) :
    Low s (j + ℓ*Φ/2) := by
  rcases h.homogeneous ij il small with g | ⟨-, k, ik, rfl⟩
  · exact g
  have low : Low (-s) (2*g.q*k) := by
    simpa only [add_zero] using h.two_q.low.mul (int_low ik (right_ne_zero_of_mul ne))
  exact (low short).elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Grid
