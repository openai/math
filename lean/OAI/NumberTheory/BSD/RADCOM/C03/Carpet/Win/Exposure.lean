module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Tint
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Asymptotic exposure lemma

For a tilt of equal weight m on two regular endpoints, in the limit
m→∞ we can bound the shifted (and convolved) call via three intervals:
the first contributes its full linear asymptote; the middle contributes
its untilted call; the last contributes zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Tint

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {L : Type*} [RankLat L] {D : Deg L ℝ}

private lemma adjust (g : D.Full) (s : Tint L) {x y : L} (hx : D.Reg x)
    (hy : D.Reg y) (le : x ≤ y) (k : ℝ)
    (h : ∀ z, x ≤ z → z ≤ y → s.val z - s.val x = k * (len z - len x)) :
    ((s.add D).seg x y).CallLE ((D.seg x y).shift k) := by
  have a := g.segment hx hy le
  have b := (s.full g).segment hx hy le
  intro t
  rw [SLaw.call_shift, a.call, b.call, sub_le_iff_le_add, b.H_le_iff]
  intro z hz
  have test := a.score_le hz (t-k)
  rw [Deg.score] at test
  simp only [Deg.score, Tint.add_deg]
  linarith only [test, h z hz.2.1 hz.2.2]

private lemma three (g : D.Full) (s : Tint L) (hx : D.Reg s.u)
    (hy : D.Reg s.v) (le : s.u ≤ s.v) :
    (s.add D).slope.CallLE
      ((D.seg ⊥ s.u).shift (2*s.w) + (D.seg s.u s.v).shift s.w + D.seg s.v ⊤) := by
  have f := s.full g
  have a := f.left hx
  have b := f.segment hx hy le
  have c := f.right hy
  intro t
  rw [← f.seg, SLaw.call_add, SLaw.call_add]
  refine ((a.trans b).call_subadd c t).trans (add_le_add
    ((a.call_subadd b t).trans (add_le_add ?_ ?_)) ?_)
  · apply adjust g s g.bot hx bot_le
    intro z _ h
    rw [val_bot, val, inf_eq_left.mpr h, inf_eq_left.mpr (h.trans le), len_bot_eq]
    ring
  · apply adjust g s hx hy le
    intro z h k
    rw [val, val, inf_eq_right.mpr h, inf_eq_left.mpr k, inf_idem, inf_eq_left.mpr le]
    ring
  · rw [← (D.seg ..).shift_zero]
    apply adjust g s hy g.top le_top
    intro z h _
    rw [val, val, inf_eq_right.mpr (le.trans h), inf_eq_right.mpr h,
        inf_eq_right.mpr le, inf_idem, sub_self, zero_mul]

private lemma shift_mul (a : SLaw) (k) (b : SLaw) :
    a.shift k * b = (a*b).shift k := mul_right_comm ..

/-- If a number plus the explicit linear term m·|x|·|b| is bounded
above by the convolved call (tilted at weight m, convolved with b,
at shifted strike), for all m, the number is bounded above by the
residual: linear prediction on the prefix plus untilted convolved
middle call. -/
lemma exposure (g : D.Full) {x y : L} (hx : D.Reg x)
    (hy : D.Reg y) (le : x ≤ y) (b : SLaw) (t : ℝ) {v : ℝ}
    (h : ∀ s : Tint L, s.u = x → s.v = y →
      v + s.w * (len x * b.mass) ≤ ((s.add D).slope * b).call (t+s.w)) :
    v ≤ D.score t x * b.mass + len x * b.moment + (D.seg x y * b).call t := by
  let v₀ := D.score t x * b.mass + len x * b.moment + (D.seg x y * b).call t
  have lim1 : Tendsto (fun m : ℝ => t - m) atTop atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
  have lim2 : Tendsto (fun m : ℝ => t + m) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have lim : Tendsto (fun m => v₀ + (D.seg ⊥ x * b).put (t-m) +
      (D.seg y ⊤ * b).call (t+m)) atTop (𝓝 v₀) := by
    have l := ((tendsto_const_nhds (x := v₀)).add ((D.seg ⊥ x * b).put_tail.comp lim1)).add
      ((D.seg y ⊤ * b).call_tail.comp lim2)
    rw [add_zero, add_zero] at l
    exact l
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 0] with m hm
  let s : Tint L := { u := x, v := y, w := m, nonneg := hm }
  have q := (h s rfl rfl).trans (((three g s hx hy le).mul_right b) _)
  dsimp only [s] at q
  rw [add_mul, add_mul, shift_mul, shift_mul,
      SLaw.call_add, SLaw.call_add, SLaw.call_shift, SLaw.call_shift,
      show t + m - 2*m = t-m by ring, add_sub_cancel_right] at q
  have p := (D.seg ⊥ x * b).parity (t-m)
  rw [SLaw.mass_mul, SLaw.moment_mul, (g.left hx).moment, (g.left hx).mass,
      g.deg_bot, len_bot_eq, sub_zero, sub_zero] at p
  unfold v₀ Deg.score
  linarith only [p,q]

end OAI.NumberTheory.BSD.RADCOM.Carpet.Tint
