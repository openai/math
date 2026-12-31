module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Identifying a ray

Unique reader through clock and angular decks. Flat ray positions
are used because separation is a hypothesis about the flat parabolas.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

public section
variable [Zoom] [Request] [Design] [Forecast]
variable {C : Cast} {y : Slip} {b : Ann K} {mz lam : K} {w : ℝ}
variable {m : K} {r r' : C.Ray} {x ξ u v : K} {p q : KV 4}

omit [Request] [Design] [Forecast] in
theorem int_eq_zero (hu : IntK u) (e : |u| < 1) : u = 0 := by
  have h := abs_lt.mp e
  rcases lt_trichotomy u 0 with h' | h' | h'
  · exact False.elim (h.1.not_ge (le_neg_iff_add_nonpos_right.mpr (hu.add_one_le .zero h')))
  · exact h'
  · exact False.elim (h.2.not_ge (zero_add (1:K) ▸ IntK.zero.add_one_le hu h'))

theorem pulse_pos (y : Slip) : 0 < pulse y := mon_pos _

namespace Cast
open scoped ZoomCalc.KGrow

namespace Clear

variable (h : C.Clear y b mz lam w)
include h

theorem d_pos : 0 < d y := by eprice [h.lamp.small, h.lamp.nonneg]
theorem D_pos : 0 < C.lamp.D := pow_pos h.lamp.pos _
theorem D_price : ExactPrice (d y) C.lamp.D := by
  unfold Lamp.D
  kgrow [h.lamp.price]

theorem at_eye (r : C.Ray) : (C.pane r).y = C.eye r :=
  let ⟨_,_,_,_,_,a⟩ := h.array
  a.at_eye _ (h.eye r)

theorem lit (r : C.Ray) : (C.pane r).Lit b w (d y) C.lamp :=
  let ⟨_,_,_,_,_,a⟩ := h.array
  a.lit _ (h.eye r)

theorem α_bound (r : C.Ray) : |(C.pane r).α - 1| ≤ 1 / 100 := by
  simpa [Glass.α] using (h.lit r).fair.frame 2 2

theorem α_unit (r : C.Ray) : (C.pane r).α ≐ₖ 1 := by kgrow [h.α_bound r]
theorem β_unit (r : C.Ray) : (C.pane r).β ≐ₖ 1 := by kgrow [(h.lit r).β_bound]
theorem κ_unit (r : C.Ray) : (C.pane r).κ ≐ₖ 1 := by kgrow [(h.lit r).κ_bound]
theorem sign_unit (r : C.Ray) : C.sign r ≐ₖ 1 := by kgrow [h.sign r]

theorem α_price (r : C.Ray) : ExactPrice 0 (C.pane r).α := by kgrow [h.α_unit r]
theorem β_price (r : C.Ray) : ExactPrice 0 (C.pane r).β := by kgrow [h.β_unit r]
theorem κ_price (r : C.Ray) : ExactPrice 0 (C.pane r).κ := by kgrow [h.κ_unit r]
theorem sign_price (r : C.Ray) : ExactPrice 0 (C.sign r) := by kgrow [h.sign_unit r]
theorem sign_sq (r : C.Ray) : C.sign r ^ 2 = 1 := by rw [← sq_abs, h.sign, one_pow]

theorem port (hp : p ∈ Glass.patch) :
    (C.pane r).port p ∈ Glass.window (d y) (C.eye r) :=
  h.at_eye r ▸ (h.lit r).into hp

theorem angle (r : C.Ray) (hp : p ∈ Glass.patch) :
    Price (0.9*d y) (((C.pane r).port p 3 - C.eye r)/C.lamp.D - (C.pane r).β * p 3) := by
  simpa only [h.at_eye] using (h.lit r).angle hp

theorem back (hq : q ∈ Glass.window (d y) (C.eye r)) :
    (C.pane r).back q ∈ Glass.patch :=
  (h.lit r).into_back ((h.at_eye r).symm ▸ hq)

theorem right (hq : q ∈ Glass.window (d y) (C.eye r)) :
    (C.pane r).port ((C.pane r).back q) = q :=
  (h.lit r).right ((h.at_eye r).symm ▸ hq)

end Clear
/-! ## Reader -/

/-- Reader gates at a point in the window, in terms of flat positions. -/
structure Reader (C : Cast) (y : Slip) (m : K) (r : C.Ray) (ξ : K) (q : KV 4) : Prop where
  window : q ∈ Glass.window (d y) (C.eye r)
  slot : |ξ - C.slot r| ≤ 0.93 * pulse y
  error : |q 3 - C.angle r (q 2)| < m * C.lamp.D / 2

namespace Clear

variable (h : C.Clear y b mz lam w)
include h

theorem deck_turn (g : b.Regular w) (tv : Turn v) (cost : Price (d y) (b.a * v)) : v = 0 := by
  have c : v ≺ₖ 1 := by kgrow [g.a.pos, g.a.inv, h.lamp.small, h.lamp.nonneg, cost]
  have : v / (2*K.pi) = 0 := int_eq_zero tv (by kgrow [c])
  kgrow [this]

omit [Request] [Design] [Forecast] h in
private lemma tri {x y z e d : K} (a : |x - y| < d/2) (b : |x + e - z| < d/2) :
    |y - z + e| < d := by
  rw [show y - z + e = x + e - z - (x - y) by abel]
  exact lt_of_le_of_lt (abs_sub _ _) ((add_lt_add b a).trans_eq (add_halves _))

theorem unique (g : b.Regular w) (sep : C.Separated y b m)
    (sz : |q 2| ≤ 3*y.nextDial.Ldiam) (iu : IntK u) (tv : Turn v)
    (l : C.Reader y m r ξ q)
    (l' : C.Reader y m r' (ξ+u) (q + Pi.single 3 (b.a*v))) :
    r = r' ∧ u = 0 ∧ v = 0 := by
  have y' := l'.window.2
  have z := l'.error
  simp at y' z
  have clk : |C.slot r - C.slot r' + u| < 1.9 * pulse y := by
    have c : 0.93 * pulse y < 1.9 * pulse y / 2 := by kgrow [pulse_pos y]
    exact tri (lt_of_le_of_lt l.slot c) (lt_of_le_of_lt l'.slot c)
  have e : r = r' := by
    by_contra ne
    rcases sep.disjoint ne sz with a|a
    · exact (tri l.error z).not_ge (a v tv)
    · exact clk.not_ge (a u iu)
  subst r'
  simp only [sub_self, zero_add] at clk
  refine ⟨rfl, int_eq_zero iu (clk.trans ?_), h.deck_turn g tv ?_⟩
  · unfold pulse
    kgrow [y.pos]
  · convert y'.sub l.window.2 using 1
    abel

/-! ## Old ray algebra -/

theorem discr_less (r : C.Ray) (x : K) (p : KV 4) :
    C.discr r x - C.cross r p ^ 2 =
      -4*(C.pane r).κ*(
        (x/C.lamp.D^2 - ((C.pane r).α * p 2 - (C.pane r).κ * p 3^2)) +
        (C.pane r).α * C.offset r p) := by
  unfold discr cross Cast.offset
  rw [mul_pow (C.sign r), h.sign_sq]
  ring

theorem branch_sub (r : C.Ray) (x : K) (p : KV 4) :
    C.branch r x - p 3 =
      C.sign r * (C.cross r p - K.sqrt (C.discr r x)) / (2*(C.pane r).κ) := by
  have hk : (C.pane r).κ ≠ 0 := by kgrow [h.κ_unit r]
  unfold branch cross
  field_simp
  linear_combination (2*(C.pane r).κ*p 3 - (C.pane r).α * C.vx r) * h.sign_sq r

theorem error_eq (r : C.Ray) (x Y s : K) :
    Y - C.angle r x = C.lamp.D *
      (((Y-C.eye r)/C.lamp.D - (C.pane r).β * s) -
        (C.pane r).β * (C.branch r x - s)) := by
  have := h.D_pos.ne'
  unfold Cast.angle
  field_simp
  ring

omit [Request] [Design] [Forecast] h in
private theorem sqrt_sub {a c : K} {p : ℝ}
    (pos : 0 < m) (low : ExactPrice 0 m) (disc : m^2 ≤ a)
    (cpos : 0 ≤ c) (err : Price p (a - c^2)) : Low 0 (K.sqrt a) ∧ Price p (c - K.sqrt a) := by
  have a0 : 0 < a := (pow_pos pos 2).trans_le disc
  have ll : m ≤ K.sqrt a := by
    rwa [← sq_le_sq₀ pos.le a.sqrt_nonneg, K.sq_sqrt a0.le]
  have top : Low 0 (K.sqrt a) := by kgrow [ll, pos, low]
  refine ⟨top, ?_⟩
  have : Price p ((c - K.sqrt a) * (K.sqrt a + c)) := by
    convert err.neg using 1
    linear_combination -K.sq_sqrt a0.le
  kgrow [this, top, (K.sqrt_pos.mpr a0), cpos]

theorem branch_old (hp : p ∈ Glass.patch) (here : x = (C.pane r).port p 2)
    (pos : 0 < m) (margin : ExactPrice 0 m) (disc : m^2 ≤ C.discr r x)
    (cross : 0 ≤ C.cross r p) (err : Price (pinch y) (C.offset r p)) :
    Low 0 (C.cross r p) ∧ Price (pinch y) (C.branch r x - p 3) := by
  have : Price (pinch y) (C.discr r x - C.cross r p ^ 2) := by
    rw [h.discr_less, here]
    have t : Price (pinch y) ((C.pane r).port p 2 / C.lamp.D^2 -
        ((C.pane r).α * p 2 - (C.pane r).κ * p 3^2)) := by
      exact ((h.lit r).depth hp).mono (by eprice [y.pos])
    ezprice [err, h.κ_price r, h.α_price r, t]
  obtain ⟨a,b⟩ := sqrt_sub pos margin disc cross this
  rw [h.branch_sub _ _ p]
  constructor
  · ezprice [a,b, y.pos]
  · ezprice [h.sign_price r, h.κ_price r, b]

theorem angle_old (hp : p ∈ Glass.patch) (here : q = (C.pane r).port p)
    (pos : 0 < m) (margin : ExactPrice 0 m) (disc : m^2 ≤ C.discr r (q 2))
    (cross : 0 ≤ C.cross r p) (err : Price (pinch y) (C.offset r p)) :
    Price (d y + pinch y) (q 3 - C.angle r (q 2)) := by
  subst q
  rw [h.error_eq _ _ _ (p 3)]
  have t := (h.branch_old hp rfl pos margin disc cross err).2
  have s := h.angle r hp
  refine h.D_price.1.mul ((s.mono (by eprice [y.pos])).sub ?_)
  simpa only [zero_add] using (h.β_price r).1.mul t

theorem reader_old
    (pos : 0 < m) (margin : ExactPrice 0 m) (sep : C.Separated y b m)
    (sz : |q 2| ≤ 3*y.nextDial.Ldiam) (l : C.Lives y r ξ q) :
    C.Reader y m r ξ q := by
  refine ⟨l.window, ?_, ?_⟩
  · kgrow [l.slot 0.92 (by norm_num), pulse_pos y]
  · have a := h.angle_old (h.back l.window) (h.right l.window).symm pos margin
      (sep.discr _ sz) l.cross l.offset
    kgrow [a, margin, pos, h.D_price, h.D_pos, y.pos]

theorem lives_unique (g : b.Regular w)
    (sz : |q 2| ≤ 3*y.nextDial.Ldiam) (iu : IntK u) (tv : Turn v)
    (l : C.Lives y r ξ q)
    (l' : C.Lives y r' (ξ+u) (q + Pi.single 3 (b.a*v))) :
    r = r' ∧ u = 0 ∧ v = 0 := by
  obtain ⟨m, pos, margin, sep⟩ := h.separated
  exact h.unique g sep sz iu tv (h.reader_old pos margin sep sz l)
    (h.reader_old pos margin sep (by simpa) l')

end Clear
end Cast

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
