module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
import Mathlib.Tactic.Linarith

/-!
# Radial doors

ADS `dann`, annulus accuracy bookkeeping. The L-area solver earns a price on a
radial *door*, from a moving lower test to a fixed upper test. The test includes
a relative infinitesimal halo on each side (so one can move the observation
point, differentiate, etc.). Thus it keeps the same form from the first
earnings onward.

We give some API for this relative order, also for negative-side tests used
in the optical plate edits.
And we collect aperture test geometry. See:

* `Door` namespace: level perturbation, door width, pocket coordinates.
* `Dial.Ap` (in the chart angle): monotonicity, perturbation, turns,
  reversal, pocket test.
* `Dial.Admit` (in spacetime): detection by chart, perturbation,
  rotation and reversal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide

variable [Zoom]

/-- Less than or equal, also allowing an infinitesimal *relative* overstep. -/
def Fuzzy (a b : K) : Prop := ∀ ε : ℝ, 0 < ε → a ≤ b + K.real ε * |b|

/-- Rear region in which we charge a price. `φ` is the lower test level. -/
def Dial.door (d : Dial K) (b : Ann K) (φ : K) : Set (Fin 4 → K) :=
  {X | Fuzzy φ (b.level X) ∧ Fuzzy (b.level X) (2 * d.Ldiam)}

namespace Fuzzy

variable {u v w : K} {p : ℝ}

private theorem posK {ε : ℝ} (h : 0 < ε) : 0 < K.real ε :=
  (map_zero K.real).symm.trans_lt (K.real_strictMono h)

theorem of_le (h : u ≤ v) : Fuzzy u v :=
  fun _ he => h.trans (le_add_of_nonneg_right (mul_nonneg (posK he).le (abs_nonneg _)))

theorem refl (u : K) : Fuzzy u u := .of_le le_rfl

theorem trans_left (h : Fuzzy v w) (g : u ≤ v) : Fuzzy u w :=
  fun _ he => g.trans (h _ he)

private theorem half (h : Fuzzy u v) : u ≤ v + |v| / 2 := by
  simpa [map_ofNat, div_eq_mul_inv, mul_comm] using h (1/2) (by norm_num)

private theorem scale (h : Fuzzy u v) (g : v ≤ u) : |u| ≤ 2 * |v| :=
  abs_le.mpr ⟨by linarith [neg_abs_le v, abs_nonneg v],
    by linarith [h.half, le_abs_self v, abs_nonneg v]⟩

theorem neg (h : Fuzzy u v) : Fuzzy (-v) (-u) := by
  rcases le_total u v with r|r
  · exact .of_le (neg_le_neg r)
  have s : |v| ≤ 2 * |u| := by
    rcases abs_choice v with e|e <;> linarith [h.half, le_abs_self u, neg_abs_le u]
  intro ε he
  have l := h (ε / 2) (half_pos he)
  rw [map_div₀, map_ofNat] at l
  rw [abs_neg]
  linarith only [l, mul_le_mul_of_nonneg_left s (posK he).le]

theorem trans_right (h : Fuzzy u v) (g : v ≤ w) : Fuzzy u w := by
  simpa only [neg_neg] using (h.neg.trans_left (neg_le_neg g)).neg

theorem trans (h : Fuzzy u v) (g : Fuzzy v w) : Fuzzy u w := by
  rcases le_total v w with r|r
  · exact h.trans_right r
  intro ε he
  have l := h (ε / 3) (by positivity)
  have m := g (ε / 3) (by positivity)
  rw [map_div₀, map_ofNat] at l m
  linarith only [l, m, mul_le_mul_of_nonneg_left (g.scale r) (posK he).le]

theorem nonneg (h : Fuzzy u v) (g : 0 ≤ u) : 0 ≤ v := by
  simpa using (h.trans_left g).neg.half

theorem pos (h : Fuzzy u v) (g : 0 < u) : 0 < v := by
  by_contra! hv
  exact g.not_ge (by simpa using (h.trans_right hv).half)

theorem coeff (h : Fuzzy u v) (g : 0 ≤ v) {a : ℝ} (ha : 1 < a) :
    u ≤ K.real a * v := by
  have l := h _ (sub_pos.mpr ha)
  rw [map_sub, map_one, abs_of_nonneg g, sub_mul, one_mul, add_sub_cancel] at l
  exact l

theorem two_mul (h : Fuzzy u v) (g : 0 ≤ v) : u ≤ 2 * v := by
  simpa only [map_ofNat] using h.coeff g (show (1:ℝ) < 2 by norm_num)

theorem mul_right (h : Fuzzy u v) (g : 0 ≤ w) : Fuzzy (u*w) (v*w) := by
  intro ε he
  rw [abs_mul, abs_of_nonneg g, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (h _ he) g

theorem mul_left (h : Fuzzy u v) (g : 0 ≤ w) : Fuzzy (w*u) (w*v) := by
  rw [mul_comm w, mul_comm w]; exact h.mul_right g

theorem low (h : Fuzzy u v) (hu : 0 ≤ u) (l : Low p u) : Low p v := by
  intro hv
  have g := h.nonneg hu
  have m : Low p (2*v) := l.of_abs_le (by
    rw [abs_of_nonneg hu, abs_of_nonneg (mul_nonneg (by norm_num) g)]
    exact h.two_mul g)
  rw [_root_.two_mul] at m
  exact m (hv.add hv)

theorem high (h : Fuzzy u v) (hu : 0 ≤ u) (l : High p v) : High p u :=
  by_contra fun z => h.low hu z l

theorem price (h : Fuzzy u v) (hu : 0 ≤ u) (l : Price p v) : Price p u :=
  Price.close fun _ e => (h.high hu (l.high e)).price

/-- Move the LHS for free at a price above the RHS scale. -/
theorem perturb (h : Fuzzy u v) (g : Low p v) (d : High p (w-u)) : Fuzzy w v := by
  intro ε he
  have m : Low p (K.real (ε/2) * |v|) := by
    simpa only [zero_add] using (ExactPrice.real (half_pos he).ne').low.mul g.abs
  have r := (le_abs_self _).trans (d.abs_lt m).le
  rw [abs_of_nonneg (mul_nonneg (posK (half_pos he)).le (abs_nonneg _))] at r
  have l := h _ (half_pos he)
  rw [map_div₀, map_ofNat] at r l
  linarith only [l, r]

theorem perturb_right (h : Fuzzy u v) (g : Low p u) (d : High p (w-v)) : Fuzzy u w := by
  simpa only [neg_neg] using
    (h.neg.perturb g.neg (show High p (-w - -v) by simpa [sub_eq_add_neg,
       add_comm] using d.neg)).neg

end Fuzzy

namespace Dial

variable {d : Dial K} {b : Ann K} {φ ψ : K} {X Y : Fin 4 → K}

theorem door_anti (h : Fuzzy φ ψ) : d.door b ψ ⊆ d.door b φ :=
  fun _ hx => ⟨h.trans hx.1, hx.2⟩

theorem mem_door (lo : φ ≤ b.level X) (hi : b.level X ≤ 2 * d.Ldiam) :
    X ∈ d.door b φ := ⟨.of_le lo, .of_le hi⟩

theorem door_perturb {p : ℝ} (f : Low p φ) (g : Low p d.Ldiam)
    (h : X ∈ d.door b φ) (e : High p (b.level Y - b.level X)) : Y ∈ d.door b φ := by
  have l : Low p (2 * d.Ldiam) := g.of_abs_le (by
    rw [abs_mul 2, abs_of_pos (show (0 : K) < 2 by norm_num)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
  exact ⟨h.1.perturb_right f e, h.2.perturb l e⟩

end Dial

/-! ## Standard multiples

When working around either sign of level, one can test against a scale
times **all** standard constants strictly beyond a level requested in
units of that scale (for nonzero level).
-/

namespace Fuzzy

variable {u v : K} {a : ℝ}

theorem upper (hv : 0 ≤ v) (ha : a ≠ 0) :
    Fuzzy u (K.real a * v) ↔ ∀ ε : ℝ, 0 < ε → u ≤ K.real (a+ε) * v := by
  have ea : 0 < |a| := abs_pos.mpr ha
  have r : |K.real a * v| = K.real |a| * v := by
    rw [abs_mul, abs_of_nonneg hv]
    congr 1
    rcases lt_or_ge a 0 with h|h
    · rw [abs_of_neg h, abs_of_neg, map_neg]
      simpa only [map_zero] using K.real_strictMono h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      simpa only [map_zero] using K.real_strictMono.monotone h
  constructor
  · intro h ε he
    have l := h _ (div_pos he ea)
    rw [r, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ ea.ne', ← add_mul, ← map_add] at l
    exact l
  · intro h ε he
    rw [r, ← mul_assoc, ← add_mul, ← map_mul, ← map_add]
    exact h _ (mul_pos he ea)

theorem neg_iff : Fuzzy (-u) (-v) ↔ Fuzzy v u :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, neg⟩

theorem lower (hv : 0 ≤ v) (ha : a ≠ 0) :
    Fuzzy (K.real a * v) u ↔ ∀ ε : ℝ, 0 < ε → K.real (a-ε) * v ≤ u := by
  rw [← neg_iff]
  rw [← neg_mul, ← map_neg, upper hv (neg_ne_zero.mpr ha)]
  apply forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [neg_le, ← neg_mul, ← map_neg, neg_add_rev, neg_neg, add_comm]
  rfl

theorem range {b : ℝ} (hv : 0 ≤ v) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ ε : ℝ, 0 < ε → K.real (a-ε) * v ≤ u ∧ u ≤ K.real (b+ε) * v) ↔
      Fuzzy (K.real a * v) u ∧ Fuzzy u (K.real b * v) := by
  rw [upper hv hb, lower hv ha]
  simp only [forall_and]

theorem lt_coeff (h : Fuzzy u (K.real a * v)) (hv : 0 < v) {b : ℝ} (hab : a < b) :
    u < K.real b * v := by
  by_cases ha : a = 0
  · subst a
    apply lt_of_le_of_lt ?_ (mul_pos (posK hab) hv)
    simpa using h.half
  obtain ⟨c, l, r⟩ := exists_between hab
  have m := (upper hv.le ha).mp h _ (sub_pos.mpr l)
  rw [add_sub_cancel] at m
  exact m.trans_lt (mul_lt_mul_of_pos_right (K.real_strictMono r) hv)

theorem coeff_lt (h : Fuzzy (K.real a * v) u) (hv : 0 < v) {b : ℝ} (hab : b < a) :
    K.real b * v < u := by
  have g := h.neg
  rw [← neg_mul, ← map_neg] at g
  have j := g.lt_coeff hv (neg_lt_neg hab)
  rwa [map_neg, neg_mul, neg_lt_neg_iff] at j

end Fuzzy

/-! ## Geometry for detecting doors -/

namespace Door

variable {d : Dial K} {b : Ann K} {w p : ℝ} (h : b.Regular w)
  {x y : KV 4} {q : KV 4}

include h

private theorem high_r (k : High (p+w) (x-y)) :
    ∃ r, High p (100*r/b.len) ∧ ∀ i, |x i - y i| ≤ r := by
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => |(x-y) i|) Finset.univ_nonempty
  refine ⟨|(x-y) j|, ?_, fun i => hj i (Finset.mem_univ _)⟩
  simpa only [zero_add, add_neg_cancel_right, div_eq_mul_inv] using
    ((Price.ofNat 100).mul_high (high_pi_iff.mp k j).abs).mul_price h.len.inv

theorem high_level (k : High (p+w) (x-y)) : High p (b.level x - b.level y) := by
  obtain ⟨r, hr, e⟩ := high_r h k
  have a : High p (b.pitch x - b.pitch y) :=
    hr.of_abs_le ((h.pitch_lip x y _ e).trans (le_abs_self _))
  rw [Ann.level, Ann.level, Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
  exact a.of_abs_le (by rw [abs_mul, abs_of_pos h.a.pos]
                        exact mul_le_of_le_one_left (abs_nonneg _) h.a_le)

theorem door_wide {φ : K} (f : Low p φ) (g : Low p d.Ldiam) (hx : x ∈ d.door b φ) :
    disc (p+w) x ⊆ d.door b φ :=
  fun _ e => Dial.door_perturb f g hx (high_level h e)

theorem chart_near (hp : 0 ≤ p) (hq : q ∈ b.band) (hx : x ∈ b.tube)
    (k : High (p+w) (x-b.chart q)) :
    ∃ q' ∈ b.band, b.chart q' = x ∧ High p (q'-q) := by
  obtain ⟨r, hr, e⟩ := high_r h k
  have m : 100*r/b.len < (1:K) := by
    have l := (hr.mono hp).abs_lt ExactPrice.one.low
    rw [abs_one] at l
    exact (le_abs_self _).trans_lt l
  obtain ⟨q', hq', eq, sz⟩ := h.branch_near r hq hx e ((div_lt_one h.len.pos).mp m)
  exact ⟨q', hq', eq, high_pi_iff.mpr (fun i =>
    hr.of_abs_le ((sz i).trans (le_abs_self _)))⟩

theorem quiet {t : K} (k : |b.x t| ≤ b.a*b.quiet/2) : b.Quiet t := by
  rw [Ann.x, abs_mul, abs_of_pos h.a.pos, mul_div_assoc, mul_le_mul_iff_right₀ h.a.pos] at k
  exact (abs_sub_le t b.pdag b.p₀).trans_lt (by linarith only [k, h.pdag, h.quiet.pos])

theorem tube (k : |b.level x| ≤ b.a*b.quiet/2) : x ∈ b.tube :=
  h.near_wide (h.quiet_near (quiet h k))

theorem band (k : |q 2| ≤ b.a*b.quiet/2) : q ∈ b.pocketBand :=
  h.near_wide (h.quiet_near (quiet h (by rwa [b.x_atDepth h.a.pos.ne'])))

theorem level_chart (hq : q ∈ b.pocketBand) :
    b.level (b.pocketChart q) = q 2 := by
  have qb : b.pocket q ∈ b.band := hq
  rw [Ann.level, Ann.pocketChart, Function.comp_apply, h.pitch_chart qb]
  exact b.x_atDepth h.a.pos.ne' _

theorem exists_pocket (hx : x ∈ b.tube) :
    ∃ q ∈ b.pocketBand, b.pocketChart q = x := by
  obtain ⟨q, hq, rfl⟩ := h.onto hx
  have hb : b.pocket (b.unpocket q) ∈ b.band := by rwa [h.pocket_unpocket]
  exact ⟨_, hb, congrArg b.chart (h.pocket_unpocket _)⟩

end Door

/-! ## Aperture tests -/

namespace Dial

variable {d : Dial K} {b : Ann K} {p w : ℝ} {q : KV 4} {y y' t t' : K}

/-- Apertures narrow as the rung increases. -/
theorem Ap.mono (h : d.Ap b t y) (g : 0 ≤ d.Δ) (e : t' ≤ t) : d.Ap b t' y := by
  rcases h with o | ⟨i, v, hv, L⟩
  · exact Or.inl o
  refine Or.inr ⟨i, v, hv, fun r hr => (L r hr).trans ?_⟩
  gcongr
  unfold edge
  gcongr

theorem Ap.perturb (h : d.Ap b t y) (g : 0 ≤ d.Δ)
    (l : Low p d.Δ) (e : High p (y'-y)) : d.Ap b t y' := by
  rcases h with o | ⟨i, v, hv, L⟩
  · exact Or.inl o
  refine Or.inr ⟨i, v, hv, fun r hr => (abs_sub_le _ y _).trans ?_⟩
  have m : Low p (K.real (r/2) * d.Δ) := by
    simpa only [zero_add] using (ExactPrice.real (half_pos hr).ne').low.mul l
  have k := (e.abs_lt m).le
  rw [abs_of_nonneg (mul_nonneg (Fuzzy.posK (half_pos hr)).le g)] at k
  refine (add_le_add k (L _ (half_pos hr))).trans ?_
  rw [add_left_comm, ← add_mul, ← map_add, add_halves]

theorem Ap.turn (h : d.Ap b t y) {z : K} (k : Turn z) :
    d.Ap b t (y+b.a*z) := by
  rcases h with o | ⟨i, v, hv, L⟩
  · exact Or.inl o
  refine Or.inr ⟨i, v+z, ?_, ?_⟩
  · rw [Turn, add_div]; exact hv.add k
  · rw [← add_assoc, mul_add, add_sub_add_right_eq_sub]
    exact L

/-- Spend part of an aperture gap. -/
theorem Ap.move (h : d.Ap b t y) (k : |y'-y| ≤ (t-t')*d.Δ) :
    d.Ap b t' y' := by
  rcases h with o | ⟨i, v, hv, L⟩
  · exact Or.inl o
  refine Or.inr ⟨i, v, hv, fun r hr => (abs_sub_le _ y _).trans ?_⟩
  refine (add_le_add k (L r hr)).trans ?_
  unfold edge
  rw [sub_mul, ← add_assoc, add_comm (_ - _) (_ - _), sub_add_sub_cancel]

variable {x x' : KV 4}

theorem Admit.mono (h : d.Admit b t x) (g : 0 ≤ d.Δ) (e : t' ≤ t) :
    d.Admit b t' x :=
  let ⟨_, hq, eq, l⟩ := h; ⟨_, hq, eq, l.mono g e⟩

theorem Admit.tube (h : d.Admit b t x) (m : b.Regular w) : x ∈ b.tube := by
  obtain ⟨q, hq, rfl, -⟩ := h
  exact m.toCharted.into hq

theorem admit_chart (m : b.Regular w) (hq : q ∈ b.band) :
    d.Admit b t (b.chart q) ↔ d.Ap b t (b.a*q 3) := by
  refine ⟨?_, fun h => ⟨q, hq, rfl, h⟩⟩
  rintro ⟨q', hq', eq, k⟩
  have j := ((m.chart_eq hq hq').mp eq.symm).2.2.2
  have l := k.turn (show Turn (q 3 - q' 3) from j)
  rwa [← mul_add, add_sub_cancel] at l

theorem admit_pocket (m : b.Regular w) (hq : q ∈ b.pocketBand) :
    d.Admit b t (b.pocketChart q) ↔ d.Ap b t (q 3) := by
  have hb : b.pocket q ∈ b.band := hq
  rw [Ann.pocketChart, Function.comp_apply, admit_chart m hb]
  change d.Ap b t (b.a * (q 3 / b.a)) ↔ _
  rw [mul_div_cancel₀ _ m.a.pos.ne']

theorem Admit.perturb (h : d.Admit b t x) (m : b.Regular w) (hp : 0 ≤ p) (g : 0 ≤ d.Δ)
    (l : Low p d.Δ) (e : High (p+w) (x'-x)) (hx : x' ∈ b.tube) : d.Admit b t x' := by
  obtain ⟨q, hq, rfl, k⟩ := h
  obtain ⟨q', hq', eq, u⟩ := Door.chart_near m hp hq hx e
  refine ⟨q', hq', eq, k.perturb g l ?_⟩
  rw [← mul_sub]
  exact (high_pi_iff.mp u 3).of_abs_le (by
    rw [abs_mul, abs_of_pos m.a.pos]
    exact mul_le_of_le_one_left (abs_nonneg _) m.a_le)

theorem admit_shift (m : b.Regular w) (r z : K) :
    d.Admit b t (AxK.shiftT r (AxK.rot z x)) ↔ d.Admit b t x := by
  by_cases hx : x ∈ b.tube
  · obtain ⟨q, hq, rfl⟩ := m.onto hx
    have hb : slide r z q ∈ b.band := by
      change b.Wide (q 2 + 0)
      rw [add_zero]
      exact hq
    rw [← m.chart_slide hq, admit_chart m hb, admit_chart m hq]
    change d.Ap b t (b.a * (q 3 + 0)) ↔ _
    rw [add_zero]
  refine iff_of_false (fun k => hx ?_) (fun k => hx (k.tube m))
  have f : b.Wide (b.pitch (AxK.shiftT r (AxK.rot z x))) := k.tube m
  rwa [m.pitch_time, m.pitch_rot] at f

theorem center_rev (b : Ann K) (i : Fin 4) :
    b.center i.rev = 2*K.pi - b.center i := by
  fin_cases i
  · rfl
  · change K.pi + _ = _ - (K.pi - _)
    ring
  · change K.pi - _ = _ - (K.pi + _)
    ring
  · exact (sub_sub_cancel ..).symm

theorem Ap.neg (h : d.Ap b t y) : d.Ap b t (-y) := by
  rcases h with o | ⟨i, v, hv, L⟩
  · exact Or.inl o
  refine Or.inr ⟨i.rev, -(2*K.pi+v), ?_, ?_⟩
  · rw [Turn, neg_div, add_div, div_self (mul_pos (by norm_num) K.pi_pos).ne']
    exact (IntK.one.add hv).neg
  rw [center_rev, neg_add_rev, add_comm (-v), ← add_assoc, sub_add_eq_add_sub,
    add_neg_cancel, zero_sub, ← neg_add, mul_neg, neg_sub_neg, abs_sub_comm _ y]
  exact L

theorem ap_neg : d.Ap b t (-y) ↔ d.Ap b t y :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, Ap.neg⟩

theorem admit_rev (m : b.Regular w) : d.Admit b t (AxK.rev x) ↔ d.Admit b t x := by
  by_cases hx : x ∈ b.tube
  · obtain ⟨q, hq, rfl⟩ := m.onto hx
    have hb : T.Glide.flip q ∈ b.band := hq
    rw [← m.chart_flip hq, admit_chart m hb, admit_chart m hq]
    change d.Ap b t (b.a * -q 3) ↔ _
    rw [mul_neg, ap_neg]
  refine iff_of_false (fun k => hx ?_) (fun k => hx (k.tube m))
  have f : b.Wide (b.pitch (AxK.rev x)) := k.tube m
  rwa [m.pitch_rev] at f

theorem Ap.pocket (h : d.Ap b t y) (a : 0 < b.a)
    {r : ℝ} (hr : 0 < r) (g : d.edge b t + K.real r*d.Δ < b.a*b.door) :
    b.Pocket (y/b.a) := by
  rcases h with o | ⟨i, v, hv, L⟩
  · exact Or.inl o
  refine Or.inr ⟨i, v, hv, (mul_lt_mul_iff_right₀ a).mp ?_⟩
  conv_lhs => lhs; rw [← abs_of_pos a]
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ a.ne']
  exact (L r hr).trans_lt g

theorem Ap.pocket_of_one_le (h : d.Ap b t y) (m : b.Regular w)
    (g : 0 ≤ d.Δ) (k : 1 ≤ t) : b.Pocket (y/b.a) := by
  apply h.pocket m.a.pos zero_lt_one
  rw [edge, map_one, one_mul]
  apply lt_of_le_of_lt _ (half_lt_self (mul_pos m.a.pos m.door.pos))
  rw [sub_add_eq_add_sub, sub_le_iff_le_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left g k)

end Dial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
