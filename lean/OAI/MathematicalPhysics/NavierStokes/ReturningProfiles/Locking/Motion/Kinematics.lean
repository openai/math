module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.EchoTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.InteriorEstimates
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sync
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle.Rise
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Envelope
import OAI.Analysis.AsymptoticField.RealDiffRules.DifferenceEstimates
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Kinematics and physical readout of differences

Paper V §§12.3–14. From comparison of the spot data within a matched
pair of epochs we obtain a comparison of the full frame rigs (`Switch`).

Physical velocity comparison in epoch coordinates (`GI.Pair`) allows us
to take differences of the local readouts in moving slot coordinates:
not only the velocity jets themselves but the defects in the Euler step
for vorticity. The latter difference is proportional to *both* the
comparison normalization and the slot step duration, and still small
relative to this product.

Comparing two epochs: `h` is history one (the tip), `g` history zero
(the base). Local units in `Switch` and step prices in `Read` use history
one's scales.
-/

open OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade
open OAI.Analysis.AsymptoticField
open SeparatedParameters Tropical OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Motion

open scoped Analysis.VectorCalculus.FastVector

@[expose] public section

open Analysis.AsymptoticField ReturningProfiles StableCascade.Calendar Chronicle

variable [Scale] [Params] [Calendar] [Almanac] [Markers] [Cinema]

/-- Physical curl step defect at a slot step
(cf. `Chronicle.stepError`). -/
def defect {i : ℕ} (p : GeoBudget) (h : History i) (e a j : ℕ) : Flow :=
  let u := h.u e a j
  Cubature.defect p.ν (h.spot e a j).duration u (curl u) (curl (h.u e a (j + 1)))

/-- Physical readout charges, to supply `Chronicle.Duet.Pair`. -/
structure Read {i : ℕ} (p : GeoBudget) (h : History i) (e : ℕ)
    (g : History i) (f : ℕ) (σ : ℝ) : Prop where
  jet {a j} : a ≤ maxAge → j ≤ K i →
    JetBoundOn (m + 3) 1 1 (rise σ (g.u f a j) (h.u e a j))
      (Lens.arena i a j) (high 951.9 i)
  step {a j} : a ≤ maxAge → Positive i j → ∀ x ∈ Lens.arena i a j,
    ‖rise σ (defect p g f a j) (defect p h e a j) x‖ ≤
      (h.spot e a j).duration * chilly 0.0055 i

class Equipped (i : ℕ) : Prop where
  loose {p} {h g : History i} {e f} : h.Good p → g.Good p → Near h e g f (high 951 i)
  switch {p} {h g : History i} {e f σ} :
    h.Good p → g.Good p →
    (∀ a ≤ maxAge, ∀ j ≤ K i, Echo.Bond i a j σ (h.spot e a j) (g.spot f a j)) →
    Switch i σ h e g f
  read {p} {h g : History i} {e f σ} :
    h.Good p → g.Good p → 0 < σ → σ ≤ 1 →
    Switch i σ h e g f →
    GI.Pair p h e g f σ →
    Read p h e g f σ

class Licensed : Prop where
  good : Ev i, Equipped i

end

/-!
## Frame comparison across the chain of ages

Compare placement in two epochs; the knots
are matched directly, without time interpolation. No re-rooting from
the past enters here: we induce *within each column*, even for the
physical-frame boost.

For length and rotation we go youngest to oldest, accumulating
relative errors, then for boost we come back down to youngest. To
compare centers we do have to use the march from the start of the
epoch: at age zero. We can then work back up to the oldest center.
Through the chain we can afford a fixed factor (like two) per edge,
but **not** a general polynomial per edge. The bounds maintain units
of the first frame.
-/

section

open StableCascade.Frame
open scoped Analysis.AsymptoticField.RealDiffRules

/-- Pair of epochs with closeness of local frame and clock data. -/
structure Matched (r t : SlotFrame) (W K : ℕ) (n p s : ℝ) : Prop where
  left : r.Good W K n p
  right : t.Good W K n p
  nonneg : 0 ≤ s
  arm {j a} : j ≤ K → a ≤ W →
    Locks (r.knots j a).arm (t.knots j a).arm s
  duration {j} : j ≤ K →
    |(r.knots j 0).duration - (t.knots j 0).duration| ≤ s * (r.knots j 0).duration

namespace Matched

lemma rot_norm (f : Frame) : ‖f.R‖ = 1 := f.rot.op_norm

lemma pos (f : Frame) : Tropical.Trop.Trigger f.l (0 < f.l) := f.pos

attribute [local trop_rule] Matched.pos rot_norm norm_transp_diff norm_transp

variable {r t : SlotFrame} {W K j a : ℕ} {n p s : ℝ}

lemma axes_zero (h : r.Good W K n p) (hj : j ≤ K) :
    (r.place W j 0).R = Frame.refl.R := by
  induction j with
  | zero => rw [← r.anchor W]; rfl
  | succ j ih => exact (h.advance _ hj 0 (Nat.zero_le _)).rot.trans (ih (Nat.le_of_succ_le hj))

lemma up (r : SlotFrame) (j : ℕ) (ha : a < W) :
    r.place W j (a + 1) = (r.place W j a).comp (r.knots j (a + 1)).arm.symm := by
  rw [r.place_link ha, Frame.comp_assoc, self_comp_symm, comp_refl]

variable (m : Matched r t W K n p s)

local notation "f" => r.place W
local notation "g" => t.place W

include m

lemma four : 4 ≤ p := m.left.n_lb.trans m.left.p_lb

lemma linear_aux (hj : j ≤ K) (ha : a ≤ W) :
    |(f j a).l - (g j a).l| ≤ (2 ^ a) ^ 3 * s * (f j a).l ∧
      ‖(f j a).R - (g j a).R‖ ≤ (2 ^ a) ^ 3 * s := by
  induction a with
  | zero =>
    simpa [m.left.len_zero j hj, m.right.len_zero j hj, axes_zero m.left hj,
      axes_zero m.right hj] using m.nonneg
  | succ a ih =>
    obtain ⟨hl, hr⟩ := ih (Nat.le_of_succ_le ha)
    have hd := m.arm hj ha
    have h2 : 1 ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    rw [up r j ha, up t j ha, pow_succ _ a]
    simp only [l_comp, l_symm, R_comp, R_symm]
    constructor
    · pay [hd.len, hl, h2, (m.left.knot j hj _ ha).len.2,
        (m.right.knot j hj _ ha).len.1, m.left.n_pos, m.nonneg]
    · pay [hd.rot, hr, h2, m.nonneg]

lemma linear (hj : j ≤ K) (ha : a ≤ W) :
    |(f j a).l - (g j a).l| ≤ s * p ^ 3 * (f j a).l ∧
      ‖(f j a).R - (g j a).R‖ ≤ s * p ^ 3 := by
  have h2 : (2 : ℝ) ^ a ≤ p :=
    (pow_le_pow_right₀ (by norm_num) ha).trans m.left.width
  have hp : 0 < (2 : ℝ) ^ a := by positivity
  obtain ⟨hl, hr⟩ := m.linear_aux hj ha
  refine ⟨hl.trans ?_, hr.trans ?_⟩ <;> pay [m.nonneg, hp, h2]

lemma ratio (hj : j ≤ K) (ha : a ≤ W) :
    (f j a).l ≤ p ^ 2 * (g j a).l := by
  pay [(m.left.len j hj a ha).2, (m.right.len j hj a ha).1, m.left.p_pos]

lemma boost (hj : j ≤ K) (ha : a ≤ W) :
    ‖(f j a).u - (g j a).u‖ ≤ s * p ^ 12 / (f j a).l := by
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [(m.left.column j hj).top, (m.right.column j hj).top, sub_self, norm_zero]
    pay [m.four, m.nonneg]
  | of_succ a ha ih =>
    have hs : a + 1 ≤ W := ha
    rw [r.place_link ha, t.place_link ha, l_comp, u_comp, u_comp]
    pay [ih, m.left.shrink hj hs, m.linear hj hs, m.ratio hj hs,
      (m.right.knot j hj _ hs).boost, (m.arm hj hs).boost,
      m.four, m.nonneg]

lemma center_zero (hj : j ≤ K) :
    ‖(f j 0).c - (g j 0).c‖ ≤ s * p ^ 14 * r.time j := by
  induction j with
  | zero =>
    have h (u : SlotFrame) : (u.place W 0 0).c = 0 := congrArg Frame.c (u.anchor W)
    simp [h]
  | succ j ih =>
    have hj' : j ≤ K := Nat.le_of_succ_le hj
    have hw := Nat.zero_le W
    rw [(m.left.advance j hj 0 hw).center, (m.right.advance j hj 0 hw).center,
      r.time_succ, mul_add, add_sub_add_comm]
    refine norm_add_le_of_le (ih hj') ?_
    pay [m.boost hj' hw, m.left.len_zero j hj', m.right.len_zero j hj',
      m.duration hj', m.right.boost j hj' 0 hw, (m.left.knot j hj' 0 hw).nonneg,
      m.four, m.nonneg]

lemma clock_le (hj : j ≤ K) : r.time j ≤ p :=
  (m.left.time_mono j K hj le_rfl).trans m.left.total

lemma center (hj : j ≤ K) (ha : a ≤ W) :
    ‖(f j a).c - (g j a).c‖ ≤ s * p ^ 15 * (f j a).l := by
  induction a with
  | zero =>
    pay [m.center_zero hj, m.clock_le hj, (m.left.time_mem hj).1,
      m.left.len_zero j hj, m.four, m.nonneg]
  | succ a ih =>
    have hc (u : SlotFrame) : (u.place W j (a + 1)).c = (u.place W j a).c -
        (u.place W j (a + 1)).l • (u.place W j (a + 1)).R (u.knots j (a + 1)).arm.c := by
      rw [u.place_link ha, c_comp, space, add_sub_cancel_right]
    have hp := ih (Nat.le_of_succ_le ha)
    have hl : (f j a).l = (f j (a + 1)).l * (r.knots j (a + 1)).arm.l := by
      rw [r.place_link ha, l_comp]
    rw [hc r, hc t]
    pay [hp, hl, m.left.shrink hj ha, m.linear hj ha,
      (m.right.knot j hj _ ha).center,
      (m.arm hj ha).center, m.four, m.nonneg]

theorem place (hj : j ≤ K) (ha : a ≤ W) :
    Locks (f j a) (g j a) (s * p ^ 15) := by
  obtain ⟨hl, hr⟩ := m.linear hj ha
  refine ⟨hl.trans ?_, hr.trans ?_, m.center hj ha, (m.boost hj ha).trans ?_⟩ <;>
    pay [m.four, m.nonneg]

lemma impulse (hj : j ≤ K) (ha : a ≤ W) :
    ‖(f j a).boost - (g j a).boost‖ ≤ s * p ^ 22 := by
  unfold Frame.boost
  pay [m.linear hj ha, m.boost hj ha, m.right.boost _ hj _ ha, m.ratio hj ha,
    m.nonneg, m.four]

/-- One extra link for placement of the next epoch's static chart. -/
theorem out :
    Locks (r.out W K) (t.out W K) (s * p ^ 22) := by
  have h := m.place le_rfl (Nat.zero_le W)
  have h₁ := m.left.len_zero K le_rfl
  have h₂ := m.right.len_zero K le_rfl
  have hd := m.arm le_rfl (Nat.zero_le W)
  have hl := m.left.shrink le_rfl (Nat.zero_le W)
  have arm := m.right.knot K le_rfl 0 (Nat.zero_le W)
  constructor <;>
    simp only [SlotFrame.out, l_comp, R_comp, c_comp, space, u_comp, h₁, h₂,
      one_mul, one_smul, inv_one]
  · pay [hd.len, m.nonneg, m.four]
  · pay [h.rot, hd.rot, m.nonneg, m.four]
  · pay [h.center, hd.center, h₁, hl, h.rot, arm.center,
      (m.left.knot K le_rfl 0 (Nat.zero_le W)).len.1, m.nonneg, m.four,
      m.left.p_lb, m.left.n_pos]
  · pay [h.boost, hd.boost, h₁, hl, h.rot, arm.boost, m.nonneg, m.four]

lemma elapsed (hj : j ≤ K) :
    |r.time j - t.time j| ≤ s * r.time j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.le_of_succ_le hj
    rw [r.time_succ, t.time_succ, mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ih h) (m.duration h))

theorem time (hj : j ≤ K) :
    |r.time j - t.time j| ≤ s * p :=
  (m.elapsed hj).trans (mul_le_mul_of_nonneg_left (m.clock_le hj) m.nonneg)

end Matched

end

/-!
## Within-epoch kinematic comparison from spot secants
-/

section

open Analysis.AsymptoticField ReturningProfiles StableCascade.Calendar

variable [Scale] [w : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} [Separated w]

variable {p : GeoBudget} {h g : History i} {e f : ℕ} {σ : ℝ}
    (hh : h.Good p) (hg : g.Good p)
include hh hg

theorem near_of_local [Funded i] (pos : 0 < σ)
    (b : ∀ a ≤ maxAge, ∀ j ≤ K i,
      let s := h.spot e a j
      let t := g.spot f a j
      Locks s.arm t.arm σ ∧
      |s.duration - t.duration| ≤ σ * s.duration) :
    Near h e g f (σ * high 950 i) := by
  have m : Matched (h.rig e) (g.rig f) maxAge (K i) (ratio i) p.B σ :=
    ⟨hh.rig e, hg.rig f, pos.le,
      fun hj ha => (b _ ha _ hj).1,
      fun hj => (b _ (Nat.zero_le _) _ hj).2⟩
  have bc := hh.cost.B
  refine ⟨fun _ ha _ hj => (b _ ha _ hj).1.weaken (by bank [pos]),
    fun _ ha _ hj => (m.place hj ha).weaken (by bank [pos, bc]),
    fun _ ha _ hj => (m.impulse hj ha).trans (by bank [pos, bc]),
    m.out.weaken (by bank [pos, bc]),
    fun _ hj => (m.time hj).trans (by bank [pos, bc]), ?_⟩
  intro a ha j hj
  exact (b a ha j hj).2.trans (mul_le_mul_of_nonneg_right (by bank [pos])
    ((hh.rig e).knot j hj a ha).nonneg)

variable [Funded i] [Snapshots i]

theorem switch (b : ∀ a ≤ maxAge, ∀ j ≤ K i, Echo.Bond i a j σ (h.spot e a j) (g.spot f a j)) :
    Switch i σ h e g f := by
  have pσ := (b _ le_rfl _ le_rfl).pos
  exact (near_of_local hh hg (σ := σ / high 951.1 i) (by bank [pσ]) fun _ ha _ hj =>
    ⟨(b _ ha _ hj).arm_locks, (b _ ha _ hj).duration_diff⟩).mono hh (by bank [pσ])

theorem loose : Near h e g f (high 951 i) := by
  refine (near_of_local hh hg (σ := high 950 i) (by bank []) ?_).mono hh (by bank [])
  intro a ha j hj s t
  have hs : Armed i a j s := Snapshots.armed (hh.seen e ha hj)
  have ht : Armed i a j t := Snapshots.armed (hg.seen f ha hj)
  have s' := hs.prices
  have t' := ht.prices
  constructor
  · obtain ⟨lo, hi⟩ := s'.len
    constructor
    · bank [lo, hi, t'.len.2, t.arm.pos]
    · bank [s.arm.rot.op_norm, t.arm.rot.op_norm]
    · bank [s'.center, t'.center, lo]
    · bank [s'.boost, t'.boost, lo, hi]
  · bank [(duration_cost hs.duration_price (by bank [])).1,
      (duration_cost ht.duration_price (by bank [])).2, s'.nonneg, t'.nonneg]

end

/-!
## Step comparison on paired slices

Difference version of IV's vorticity step.
The single-slice hypotheses are IV's `SlotFrame.Slice`, on the velocity
seen in static charts through the step. Here the vorticity equation
has zero defect, as we compare actual solutions.

Again glide over one step. The bill for the velocity *increment*
difference in these gliding frames depends crucially on one for the
static charts. This gives a similar bill for rate increments, using
the exact quadratic form of the vorticity equation.
-/

section

open Analysis.IncompressibleFlow.Cubature Set StableCascade.SlotFrame
open scoped Analysis.AsymptoticField.RealDiffRules

/-- Data for one matched step. `w` is the tip, `v` the base.
`τ` controls both velocity increments; here the increment comparison
also pays it, on top of the comparison price `σ`. -/
structure Paired (M ν h k τ σ : ℝ) (w v : ℝ → R3 → R3) (a b x : R3) : Prop where
  tip : Slice M ν h 0 τ w a x
  base : Slice M ν k 0 τ v b x
  pos : 0 < σ
  step : |h - k| ≤ σ * M * h
  boost : ‖a - b‖ ≤ σ * M
  gap : JetBoundOn 4 1 1 (w 0 - v 0) (Metric.closedBall x (1 / M)) (σ * M)
  mix {t} : t ∈ Icc (0 : ℝ) 1 →
    JetBoundOn 3 1 1 ((w t - w 0) - (v t - v 0)) (Metric.closedBall x (1 / M))
      (σ * M * τ)

namespace Paired

variable {M ν h k τ σ : ℝ} {w v : ℝ → R3 → R3} {a b x : R3}

def rhs (ν : ℝ) (x : R3) (u : R3 → R3) :=
  rate ν u (curl u) x

lemma path (E : Equation ν h 0 w x) {t} (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => curl (w s) x) (h • rhs ν x (w t)) (Iic t) t := by
  obtain ⟨r, hr, err⟩ := E.2 t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at err
  exact err ▸ hr

/-! ### Glide rate comparison -/

variable (P : Paired M ν h k τ σ w v a b x)
local notation "W" => glide h w a
local notation "V₀" => glide k v b

lemma initial_jet {n : ℕ} {A : ℝ} (hj : JetBoundAt n 1 1 (w 0 - v 0) x A)
    (hb : ‖a - b‖ ≤ A) :
    JetBoundAt n 1 1 (W 0 - V₀ 0) x (2 * A) := by
  have eq : W 0 - V₀ 0 = fun y => (w 0 - v 0) y - (a - b) := by
    ext1; simp [glide]; abel
  rw [eq, two_mul]
  exact hj.sub ((JetBoundAt.const _).weaken hb)

include P

lemma initial :
    JetBoundAt 3 1 1 (W 0 - V₀ 0) x (2 * (σ * M)) :=
  initial_jet ((P.gap _ P.tip.center).order (by decide)) P.boost

lemma moving_mix {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    JetBoundAt 3 1 1 ((W t - W 0) - (V₀ t - V₀ 0)) x
      (σ * M ^ 5 * τ) := by
  -- Mixed static increment + translation of gap + moving the translation.
  have d₁ := translate_diff P.gap (P.tip.shift ht) (P.tip.shift unitInterval.zero_mem)
  have d₂ := translate_diff (P.base.jet _ ht) (P.tip.shift ht) (P.base.shift ht)
  simp only [zero_smul, zero_add, sub_zero] at d₁
  have hj := ((P.mix ht _ (P.tip.shift ht)).shift.add d₁).add d₂
  refine (hj.congr ?_).weaken ?_
  · filter_upwards with y
    simp only [glide, Pi.sub_apply, zero_smul, zero_add]
    abel
  · pay [P.tip.large, P.pos, P.step, P.tip.short, ht.1, ht.2,
      P.tip.nonneg, P.tip.boost, P.base.boost, P.boost]

lemma moving_gap {t} (ht : t ∈ Icc (0 : ℝ) 1) (hτ : τ ≤ 1) :
    JetBoundAt 3 1 1 (W t - V₀ t) x (σ * M ^ 6) := by
  have m := P.moving_mix ht
  rw [sub_sub_sub_comm] at m
  have j : JetBoundAt 3 1 1
      ((W t - V₀ t - (W 0 - V₀ 0)) + (W 0 - V₀ 0)) x (σ * M ^ 6) :=
    (m.add P.initial).weaken (by pay [P.tip.large, P.pos, P.tip.nonneg, P.tip.short, hτ])
  rwa [sub_add_cancel] at j

/-- Rate increment difference from mixed velocity increments.
Write each rate increment as the operator with final velocity applied
to the curl increment, plus the transport/stretching action of the
velocity increment on the initial curl. Compare these across the pair
with the rate difference estimate. -/
lemma rate_mix {t} (ht : t ∈ Icc (0 : ℝ) 1) (hτ : τ ≤ 1) :
    ‖(rhs ν x (W t) - rhs ν x (W 0)) -
      (rhs ν x (V₀ t) - rhs ν x (V₀ 0))‖ ≤ σ * M ^ 12 * τ := by
  have w₁ := P.tip.moving ht
  have w₀ := P.tip.moving unitInterval.zero_mem
  have v₁ := P.base.moving ht
  have v₀ := P.base.moving unitInterval.zero_mem
  have wd := P.tip.increment ht
  have vd := P.base.increment ht
  have d₁ := P.tip.regular ht
  have d₀ := P.tip.regular unitInterval.zero_mem
  have e₁ := P.base.regular ht
  have e₀ := P.base.regular unitInterval.zero_mem
  unfold rhs
  rw [rate_sub ν (d₁ x) (d₀ x) (curl_jet w₁).smooth (curl_jet w₀).smooth,
    rate_sub ν (e₁ x) (e₀ x) (curl_jet v₁).smooth (curl_jet v₀).smooth,
    ← curl_sub d₁ d₀, ← curl_sub e₁ e₀, add_sub_add_comm]
  have hm := P.moving_mix ht
  have cm := curl_jet hm
  have c₀ := curl_jet P.initial
  rw [curl_sub (d₁.sub d₀) (e₁.sub e₀)] at cm
  rw [curl_sub d₀ e₀] at c₀
  refine (norm_add_le_of_le
    (rate_lip ν (w₁.order (by decide)) (curl_jet vd)
      ((P.moving_gap ht hτ).order (by decide)) cm)
    (rate_lip 0 (wd.order (by decide)) (curl_jet v₀)
      (hm.order (by decide)) c₀)).trans ?_
  rw [abs_zero]
  pay [P.tip.large, P.tip.visc.1, P.tip.visc.2, P.pos, P.tip.short, P.tip.nonneg]

/-- Difference of Euler step defects, priced proportionally to
both the reference duration `h` and the comparison scale `σ`. -/
theorem error (hτ : τ ≤ 1) :
    ‖(curl (W 1) x - curl (W 0) x - h • rate ν (W 0) (curl (W 0)) x) -
      (curl (V₀ 1) x - curl (V₀ 0) x - k • rate ν (V₀ 0) (curl (V₀ 0)) x)‖ ≤
      σ * h * M ^ 13 * τ := by
  rw [sub_sub_sub_comm, sub_sub_sub_comm (curl (W 1) x)]
  apply increment_left (P.tip.equation.1.sub P.base.equation.1)
  intro t ht
  refine ⟨_, (path P.tip.equation ht).sub (path P.base.equation ht), ?_⟩
  change ‖_ - (h • rhs ν x (W 0) - k • rhs ν x (V₀ 0))‖ ≤ _
  rw [sub_sub_sub_comm, ← smul_sub, ← smul_sub]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have base : ‖rhs ν x (V₀ t) - rhs ν x (V₀ 0)‖ ≤ M ^ 5 * τ :=
    P.base.rate_change ht
  pay [P.tip.nonneg, P.pos, P.tip.large, P.tip.short, P.rate_mix ht hτ, base, P.step]

end Paired
end

/-!
## Physical readout comparison

Putting the kinematics, chart transport, and Euler step comparison
together at a knot.
-/

open Analysis.AsymptoticField ReturningProfiles StableCascade.PhysicalRecovery
  StableCascade.Calendar StableCascade.SlotFrame Chronicle Set
open Recovery StableCascade.GeoBudget

attribute [local trop_rule] length_pos

section

variable [Scale] [wages : Params] [Calendar] {i : ℕ} {p : GeoBudget} {σ : ℝ} {x : R3}

/-- From the pair estimate, used to price the static difference slots. -/
abbrev fare (i : ℕ) (σ : ℝ) := σ * high 951.6 i

/-! ### Transport from epoch to slot

Also applies to temporal increments; `c` is an extra factor in both
jet prices, and passes through unchanged. Need the quote for the
field which will be read at a moving frame, and the quote for the gap
(already getting the discrepancy factor).
-/

section

variable [Separated wages] [Funded i] (hp : Cost i p) {f g : Frame}
    (F : p.Focus f x) (q : FramePair i σ f g)
include hp F q

lemma compare_pull {u v c} (base : p.Quote (m + 4) c v)
    (diff : p.Quote (m + 3) (fare i σ * c) (u - v)) :
    JetBoundAt (m + 3) 1 1 (f.pull u - g.pull v) x (fare i σ * p.reserve * c) := by
  have rp := p.core.pos (f.space x)
  have seg : JetBoundOn (m + 4) 1 (2 * f.l) v (segment ℝ (g.space x) (f.space x))
      (p.reserve / 32 * c / f.l) := by
    intro z hz
    have near : z ∈ Metric.closedBall (f.space x) (p.core (f.space x) / 2) := by
      refine (convex_closedBall ..).segment_subset ?_
        (Metric.mem_closedBall_self (by positivity)) hz
      rw [Metric.mem_closedBall', dist_eq_norm]
      exact (q.locks.space_gap x).trans (by bank [F.scale, F.norm, q.le, q.nonneg, hp.B, rp])
    rw [Metric.mem_closedBall', dist_eq_norm] at near
    have half : p.core (f.space x) ≤ 2 * p.core z := by
      linarith only [near, p.core.triangle (f.space x) z]
    exact base.zoom (by pay [p.B_pos, F.scale, half, rp, f.pos])
  have len : g.l * 1 ≤ 2 * f.l := by
    have : |f.l - g.l| ≤ f.l := q.locks.len.trans (by bank [q.le])
    linarith only [(abs_le.mp this).1]
  rw [← sub_add_sub_cancel _ (f.pull v), ← Frame.pull_sub]
  refine ((diff.pull F).add (q.locks.jet_pull_sub zero_le_one
    (by bank []) (by bank []) len seg)).weaken ?_
  norm_num [m]
  bank [q.nonneg, F.norm, hp.B, base.nonneg, p.reserve_pos]

end

/-! ### A single knot

`F` is the placement in static epoch coordinates, `D` the step
duration (slot units; `Δ` in epoch units), `T` the initial epoch
time. The epoch field `U` pulled to the static frame is `w`.
The next node's curl is read exactly in the gliding frame; the Euler
analysis requires no differentiation through changes of boost.
-/

omit [Scale] [Params] [Calendar] in
lemma center : x ∈ Metric.closedBall x (1 / p.reserve) :=
  Metric.mem_closedBall_self (one_div_pos.mpr p.reserve_pos).le

variable [Almanac] [Markers] [Cinema]

/-- A single snapshot. -/
structure Slot (i : ℕ) (p : GeoBudget) (a j : ℕ) where
  h : History i
  e : ℕ
  good : h.Good p
  age : a ≤ maxAge
  index : j ≤ Calendar.K i

variable {a j : ℕ}

namespace Slot

variable (s : Slot i p a j)

abbrev F := s.h.place s.e a j
abbrev D := (s.h.spot s.e a j).duration
abbrev Δ := (s.h.spot s.e 0 j).duration
abbrev T := s.h.time s.e j
abbrev U := s.h.U s.e
abbrev clock := s.h.sliceTime s.e j

def w (t : ℝ) := s.F.pull (s.U (s.clock t))

lemma start : s.T ∈ Icc 0 (s.h.span s.e) := s.good.time_mem s.e s.index

lemma later (hj : j < Calendar.K i) {t} (ht : t ∈ Icc 0 1) :
    s.clock t ∈ Icc s.T (s.h.span s.e) :=
  ⟨((s.good.rig s.e).sliceTime_mem hj.le ht).1,
    (s.good.sliceTime_mem _ hj ht).2⟩

lemma elapsed {t} (ht : t ∈ Icc 0 1) : |s.clock t - s.T| ≤ p.Lmesh :=
  (s.good.verified s.e).since_start (s.index.trans s.good.cost.K.ge) ht

lemma part (t) : s.clock t - s.T = t * s.Δ := add_sub_cancel_left ..

lemma nonneg : 0 ≤ s.D := (s.good.ok s.e s.age s.index).knot.nonneg

lemma initial : s.w 0 = s.F.pull (s.U s.T) := by simp [Slot.w, clock, History.sliceTime, T]

lemma start_vel : s.h.u s.e a j = glide s.D s.w s.F.boost 0 :=
  (s.h.rig s.e).beginning _ _ _ _ _

include s in
lemma age' : a ≤ p.W := s.age.trans s.good.cost.W.ge

lemma end_curl (hj : j < Calendar.K i) :
    curl (s.h.u s.e a (j + 1)) = curl (glide s.D s.w s.F.boost 1) := by
  have h := (s.good.verified s.e).ending (s.good.trace s.e)
    (hj.trans_le s.good.cost.K.ge) s.age' (s.good.time_mem s.e hj).2
  rw [s.good.cost.W] at h
  exact h

lemma focus (hx : x ∈ Lens.arena i a j)
    {y} (hy : y ∈ Metric.closedBall x (1 / p.reserve)) : p.Focus s.F y := by
  have h := (s.good.verified s.e).focus (s.index.trans s.good.cost.K.ge) s.age' hx hy
  rw [s.good.cost.W] at h
  exact h

lemma slice (hx : x ∈ Lens.arena i a j) (hj : j < Calendar.K i) :
    Slice p.reserve p.ν s.D 0 p.Lmesh s.w s.F.boost x := by
  have h := (s.good.verified s.e).slice (s.good.trace s.e)
    (hj.trans_le s.good.cost.K.ge) s.age' (s.good.time_mem s.e hj).2 hx
  rw [s.good.cost.W, zero_div] at h
  exact h

lemma snap : p.Quote (m + 4) 1 (s.U s.T) :=
  snapshot (s.good.trace s.e) (by rw [s.good.cost.k]; decide) s.start

lemma tick (hj : j < Calendar.K i) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    p.Quote (m + 4) p.Lmesh (s.U (s.clock t) - s.U s.T) :=
  GeoBudget.tick (s.good.trace s.e) (by rw [s.good.cost.k]; decide) s.start
    (s.good.sliceTime_mem _ hj ht) (s.elapsed ht)

end Slot

/-! ### A matched pair -/

/-- A matched pair of snapshots. -/
structure Twin (σ : ℝ) (s r : Slot i p a j) : Prop where
  pos : 0 < σ
  le : σ ≤ 1
  kin : Switch i σ s.h s.e r.h r.e
  pair : GI.Pair p s.h s.e r.h r.e σ

namespace Twin

variable {s r : Slot i p a j} (q : Twin σ s r)
include q

lemma frames : Recovery.FramePair i σ s.F r.F :=
  ⟨q.pos.le, q.le, q.kin.place a s.age j s.index⟩

variable [Separated wages] [Funded i]

-- The local Funded instance is used by `bank` even in lemmas where
-- its proof term does not use the instance.
omit [Funded i] in
lemma time : |s.T - r.T| ≤ σ * high 951.1 i :=
  (q.kin.time j s.index).trans (by bank [q.pos])

omit [Funded i] in
lemma elapsed {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(s.clock t - s.T) - (r.clock t - r.T)| ≤
      σ * high 951.1 i * (s.clock t - s.T) := by
  rw [s.part, r.part, ← mul_sub, abs_mul, abs_of_nonneg ht.1]
  have st : |s.Δ - r.Δ| ≤ _ := q.kin.step 0 (Nat.zero_le _) j s.index
  have n : 0 ≤ s.Δ := (s.good.ok s.e (Nat.zero_le _) s.index).knot.nonneg
  bank [ht.1, q.pos, st, n]

omit [Funded i] in
lemma gap_quote : p.Quote (m + 3) (fare i σ * 1) (s.U s.T - r.U r.T) :=
  ⟨by rw [s.good.cost.k]; decide,
    by bank [q.pos], fun z =>
      ((q.pair.jet s.start r.start q.time z).order (by decide)).weaken
        (by bank [q.pos, p.one_le_core z, p.one_le_J])⟩

omit [Funded i] in
lemma mix_quote (hj : j < Calendar.K i) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    p.Quote (m + 3) (fare i σ * p.Lmesh)
      ((s.U (s.clock t) - s.U s.T) - (r.U (r.clock t) - r.U r.T)) := by
  refine ⟨by rw [s.good.cost.k]; decide, by bank [q.pos, p.mesh_pos], fun z => ?_⟩
  refine ((q.pair.inc s.start r.start q.time (s.later hj ht) (r.later hj ht)
    (q.elapsed ht) z).order (by decide)).weaken ?_
  bank [q.pos, (abs_le.mp (s.elapsed ht)).2, sub_nonneg.mpr (s.later hj ht).1,
    p.one_le_core z, p.one_le_J]

omit [Funded i] in
lemma boost_gap : ‖s.F.boost - r.F.boost‖ ≤ fare i σ * p.reserve :=
  (q.kin.impulse a s.age j s.index).trans (by bank [q.pos, p.B_reserve, p.one_le_B])

variable (hx : x ∈ Lens.arena i a j)
include hx

/-- Static comparison at initial time. -/
lemma gap :
    JetBoundOn (m + 3) 1 1 (s.w 0 - r.w 0) (Metric.closedBall x (1 / p.reserve))
      (fare i σ * p.reserve) := by
  rw [s.initial, r.initial]
  intro y hy
  simpa only [mul_one] using
    compare_pull s.good.cost (s.focus hx hy) q.frames r.snap q.gap_quote

lemma jet : JetBoundAt (m + 3) 1 1 (rise σ (r.h.u r.e a j) (s.h.u s.e a j)) x (high 951.9 i) := by
  rw [s.start_vel, r.start_vel]
  refine ((Paired.initial_jet (q.gap hx _ center) q.boost_gap).const_smul σ⁻¹).weaken ?_
  bank [q.pos, p.reserve_pos, s.good.cost.payroll]

/-- Through a step. For the critical *mixed* price we use the
GI increment comparison at paired fractional times; elapsed
times have a small relative gap. -/
lemma paired (hj : j < Calendar.K i) :
    Paired p.reserve p.ν s.D r.D p.Lmesh (fare i σ) s.w r.w s.F.boost r.F.boost x where
  tip := s.slice hx hj
  base := r.slice hx hj
  pos := by bank [q.pos]
  step := (q.kin.step a s.age j s.index).trans
    (by bank [q.pos, p.B_reserve, p.one_le_B, s.nonneg])
  boost := q.boost_gap
  gap := (q.gap hx).order (by decide)
  mix ht _ hy := by
    rw [s.initial, r.initial, Slot.w, Slot.w, ← Frame.pull_sub, ← Frame.pull_sub]
    exact (compare_pull s.good.cost (s.focus hx hy) q.frames
      (r.tick hj ht) (q.mix_quote hj ht)).order (by decide)

lemma step (hj : j < Calendar.K i) :
    ‖rise σ (defect p r.h r.e a j) (defect p s.h s.e a j) x‖ ≤ s.D * chilly 0.0055 i := by
  rw [rise_apply, norm_rise _ _ _ q.pos.le]
  have h : ‖defect p s.h s.e a j x - defect p r.h r.e a j x‖ ≤
      fare i σ * s.D * p.reserve ^ 13 * p.Lmesh := by
    simp only [defect, s.start_vel, r.start_vel, s.end_curl hj, r.end_curl hj]
    exact (q.paired hx hj).error (by bank [s.good.cost.Lmesh])
  bank [h, q.pos, p.reserve_pos, s.good.cost.payroll, s.good.cost.Lmesh, s.nonneg]

end Twin

lemma equipped [Separated wages] [Funded i] [Snapshots i] : Equipped i where
  loose hh hg := loose hh hg
  switch hh hg := switch hh hg
  read {p h g e f σ} hh hg pos le kin pair := by
    have q : ∀ a j (ha : a ≤ maxAge) (hj : j ≤ Calendar.K i),
        Twin σ (p := p) ⟨h, e, hh, ha, hj⟩ ⟨g, f, hg, ha, hj⟩ :=
      fun _ _ _ _ => ⟨pos, le, kin, pair⟩
    refine ⟨fun ha hj _ hx => (q _ _ ha hj).jet hx, fun ha hj _ hx => ?_⟩
    simpa only [Slot.D] using (q _ _ ha hj.lt.le).step hx hj.lt

end

public theorem license : WStep (Recorded) (: Licensed) := by
  filter_upwards [eventually_isSeparated] with w hw
  intros
  constructor
  filter_upwards [eventually_funded, Recorded.good] with i _ _
  exact equipped

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Motion
