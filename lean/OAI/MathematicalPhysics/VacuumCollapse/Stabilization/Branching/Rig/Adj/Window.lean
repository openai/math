module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Frequency weights, middle and border windows; application to the escape symbols.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra _root_.Filter _root_.Set
open Complex (I)
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Zoom Branching.Rig.Adj.Mode SmoothBranching.Rig.Adj.Mode SmoothBranching.Rig.Spaces

def onLog (σ : ℝ → ℝ) : ℝ → ℝ := σ ∘ Real.exp

structure Window where
  lo : ℝ
  hi : ℝ
  σ : ℝ → ℝ

/-- Including all standard factors from the endpoints. -/
structure Active (w : Hy Window) (k : Hy ℝ) : Prop where
  pos : Ev (0 < k)
  lo : w.lo ≲ k
  hi : k ≲ w.hi

structure Bulk (w : Hy Window) (k : Hy ℝ) : Prop where
  pos : Ev (0 < k)
  lo : w.lo ≺ k
  hi : k ≺ w.hi

def Border (w : Hy Window) (k : Hy ℝ) :=
  Ev (0 < k) ∧ (k ≐ w.lo ∨ k ≐ w.hi)

variable {w : Hy Window} {k t : Hy ℝ}

lemma Bulk.active (h : Bulk w k) : Active w k := ⟨h.pos, h.lo.bound, h.hi.bound⟩

lemma Active.shift (h : Active w k) (hp : Ev (0 < t)) (he : t ≐ k) : Active w t :=
  ⟨hp, by ugrow [h.lo, he], by ugrow [h.hi, he]⟩

lemma Bulk.shift (h : Bulk w k) (hp : Ev (0 < t)) (he : t ≐ k) : Bulk w t :=
  ⟨hp, by ugrow [h.lo, he], by ugrow [h.hi, he]⟩

lemma Border.shift (h : Border w k) (hp : Ev (0 < t)) (he : t ≐ k) : Border w t :=
  ⟨hp, h.2.imp (fun g => by ugrow [g, he]) (fun g => by ugrow [g, he])⟩

lemma Active.cases (h : Active w k) : Bulk w k ∨ Border w k := by
  by_cases hlo : w.lo ≺ k
  · by_cases hhi : k ≺ w.hi
    · exact .inl ⟨h.pos, hlo, hhi⟩
    exact .inr ⟨h.pos, .inr (by ugrow [hhi, h.hi])⟩
  exact .inr ⟨h.pos, .inl (by ugrow [hlo, h.lo])⟩

section
variable [Zoom] [Depth] {c : Mode}

/-- The weight has controlled logarithmic derivatives.
In rough mode we require it flat through polynomial pulse frequencies. -/
structure Lazy (c : Mode) (σ : Hy (ℝ → ℝ)) : Prop extends Moderate σ where
  jet (x : Hy ℝ) : AllJetAt Budget.base (onLog σ x) (onLog σ) x
  flat : c = .wild → ∀ x : Hy ℝ, r * Real.exp x ≲[poly] 1 →
    Ev (onLog σ =ᶠ[𝓝 x] fun _ => 1)

structure LiveRange (c : Mode) (w : Hy Window) : Prop extends Lazy c w.σ where
  high : c.High w.lo
  orderEnds : Ev (w.lo ≤ w.hi)
  mild : c = .mild → r*w.hi ≲[poly] 1

lemma Mode.High.one (h : c.High k) : Ev (1 ≤ k) := by ugrow [h.huge, h.pos]

namespace LiveRange

variable (h : LiveRange c w)
include h

lemma high_of (g : Active w k) : c.High k :=
  h.high.mono g.pos (by ugrow [g.lo])

lemma hi_pos : Ev (0 < w.hi) := by ugrow [h.orderEnds, h.high.pos]

lemma border_active (g : Border w k) : Active w k := by
  rcases g with ⟨hp, hk⟩
  exact ⟨hp, by ugrow [hk, h.orderEnds, h.high.pos], by ugrow [hk, h.orderEnds, h.high.pos]⟩

lemma pos_of (g : Active w k) : Ev (0 < w.σ k) :=
  h.pos (h.high_of g).one

variable [Early] [Slow] [Deep]

/-- Dyadic summability. Our errors will be bounded by `1/L`
at cost budget; they are thus small even after paying for dyadic summation. -/
lemma fee (g : Active w k) : logFee k ^ 2 ≺[c.cost k] c.L k := by
  have hk := h.high_of g
  cases c with
  | mild =>
    have b : r*k ≲[poly] 1 := by ugrow [g.hi, h.mild rfl]
    ugrow [hk.l, logFee_poly hk.one b, Mode.mild.subp_cost k]
  | wild =>
    have t : logFee k ≲[subp] (1+r*k) ^ (0.001:ℝ) := logFee_tau hk.one (by norm_num)
    have l := hk.l
    simp only [L, q, δ] at *
    ugrow [l, t, Mode.wild.subp_cost k, hk.pos, r_pos]

end LiveRange

lemma Lazy.mul {σ τ : Hy (ℝ → ℝ)} (h : Lazy c σ) (g : Lazy c τ) :
    Lazy c (σ * τ) where
  toModerate := h.toModerate.mul g.toModerate
  jet x := (h.jet x).mul (g.jet x)
  flat hc x hx := by
    filter_upwards [h.flat hc x hx, g.flat hc x hx] with _ h g
    simpa only [mul_one] using! h.fun_mul g

lemma Lazy.deriv_bound {σ : Hy (ℝ → ℝ)} (h : Lazy c σ) (x : Hy ℝ) :
    deriv (onLog σ) x ≲ onLog σ x := by
  have t := (((h.jet x 1).fderiv (k := 0)).map (.apply ℝ ℝ (1 : ℝ))).val
  change ‖deriv (onLog σ) x‖ ≲[Budget.base] onLog σ x at t
  ugrow [t]

end

/-! ## Scalar tapers on log scale -/

def ramp (x : ℝ) := Real.smoothTransition x

lemma ramp_cd (n : ℕ) : ContDiff ℝ n ramp := Real.smoothTransition.contDiff

lemma ramp_zero {x : ℝ} (hx : x < 0) : ramp =ᶠ[𝓝 x] fun _ => 0 :=
  (gt_mem_nhds hx).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le

lemma ramp_one {x : ℝ} (hx : 1 < x) : ramp =ᶠ[𝓝 x] fun _ => 1 :=
  (lt_mem_nhds hx).mono fun _ h => Real.smoothTransition.one_of_one_le h.le

lemma ramp_jet (x : Hy ℝ) : AllJetAt Budget.base 1 ramp x := by
  by_cases h : Ev (x < 0)
  · exact AllJetAt.zero.congr (h.mono ramp_zero)
  by_cases g : Ev (1 < x)
  · exact (AllJetAt.const (.const _)).congr (g.mono ramp_one)
  have hx : Ev (0 ≤ x ∧ x ≤ 1) := by ugrow [h, g]
  exact fun n => JetAt.of_compact isCompact_Icc (fun _ _ => (ramp_cd n).contDiffAt) hx

def Window.cut (w : Window) (x : ℝ) := ramp (x - Real.log w.lo) * (1 - ramp (x - Real.log w.hi))

lemma cut_jet (w : Hy Window) (x : Hy ℝ) : AllJetAt Budget.base 1 w.cut x := by
  unfold Window.cut
  simp only [sub_eq_neg_add]
  have t := (ramp_jet (-Real.log w.lo+x)).comp_add_left _
  have u := (ramp_jet (-Real.log w.hi+x)).comp_add_left _
  exact (t.mul (u.neg.add (.const (.const _)))).mono (by ugrow [])

variable {x : Hy ℝ}

lemma log_zero (p : Ev (0 < k)) (h : Real.exp x ≺ k) :
    Ev ((fun y => ramp (y - Real.log k)) =ᶠ[𝓝 x] fun _ => 0) := by
  have e : Ev (Real.exp x < k) := by ugrow [p, h]
  filter_upwards [p, e] with _ p e
  exact (ramp_zero (sub_neg.mpr ((Real.lt_log_iff_exp_lt p).mpr e))).comp_tendsto
    (continuousAt_id.sub continuousAt_const)

lemma log_one (p : Ev (0 < k)) (h : k ≺ Real.exp x) :
    Ev ((fun y => ramp (y - Real.log k)) =ᶠ[𝓝 x] fun _ => 1) := by
  have hp : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
  have e : Ev (Real.exp 1 * k < Real.exp x) := by ugrow [h, hp]
  filter_upwards [p, e] with _ p e
  have t : 1 < x - Real.log k := by
    rwa [lt_sub_iff_add_lt, ← Real.exp_lt_exp, Real.exp_add, Real.exp_log p]
  exact (ramp_one t).comp_tendsto (continuousAt_id.sub continuousAt_const)

namespace LiveRange

variable [Zoom] [Depth] {c : Mode} (h : LiveRange c w)
include h

lemma cut_one (hx : Bulk w (Real.exp x)) : Ev (w.cut =ᶠ[𝓝 x] fun _ => 1) := by
  filter_upwards [log_one h.high.pos hx.lo, log_zero h.hi_pos hx.hi] with _ h g
  filter_upwards [h, g] with y hy gy
  rw [Window.cut, hy, gy, sub_zero, mul_one]

lemma cut_zero (hx : ¬ Active w (Real.exp x)) : Ev (w.cut =ᶠ[𝓝 x] fun _ => 0) := by
  by_cases l : w.lo ≲ Real.exp x
  · have u : w.hi ≺ Real.exp x := fun g => hx ⟨.of_forall (Real.exp_pos _), l, g⟩
    filter_upwards [log_one h.hi_pos u] with _ h
    filter_upwards [h] with y hy
    rw [Window.cut, hy, sub_self, mul_zero]
  · filter_upwards [log_zero h.high.pos (show Real.exp x ≺ w.lo from l)] with _ h
    filter_upwards [h] with y hy
    rw [Window.cut, hy, zero_mul]

end LiveRange

/-! ### A lazy power -/

def bend (s x : ℝ) := Real.exp (ramp x * x * s)

def taper (d s k : ℝ) := bend s (Real.log (d*k))

lemma bend_cd (n : ℕ) (s : ℝ) : ContDiff ℝ n (bend s) :=
  (((ramp_cd n).mul contDiff_id).mul contDiff_const).exp

lemma bend_low {x : ℝ} (hx : x < 0) (s : ℝ) :
    bend s =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [ramp_zero hx] with y hy
  simp [bend, hy]

lemma bend_high {x : ℝ} (hx : 1 < x) (s : ℝ) :
    bend s =ᶠ[𝓝 x] fun y => Real.exp (y*s) := by
  filter_upwards [ramp_one hx] with y hy
  simp [bend, hy]

lemma bend_compact (s : ℝ) (hx : Ev (0 ≤ x ∧ x ≤ 1)) :
    AllJetAt Budget.base 1 (bend s) x :=
  fun n => JetAt.of_compact isCompact_Icc (fun _ _ => (bend_cd n s).contDiffAt) hx

lemma bend_same (s : ℝ) (hx : Ev (0 ≤ x ∧ x ≤ 1)) : bend s x ≐ 1 := by
  have e : Ev ((bend s x)⁻¹ = bend (-s) x ∧ 0 < bend s x) :=
    .of_forall ⟨by simp [bend, Real.exp_neg], Real.exp_pos _⟩
  ugrow [(bend_compact s hx 0).val, (bend_compact (-s) hx 0).val, e]

lemma bend_jet (s : ℝ) (x : Hy ℝ) :
    AllJetAt Budget.base (bend s x) (bend s) x := by
  by_cases l : Ev (x < 0)
  · have e : Ev (bend s x = 1) := l.mono fun h => (bend_low h s).eq_of_nhds
    exact (AllJetAt.const (by ugrow [e])).congr (l.mono fun h => bend_low h s)
  by_cases u : Ev (1 < x)
  · have j : AllJetAt Budget.base 1 (fun y : ℝ => Real.exp (y * s)) (-x + x) :=
      .of_compact (s := {0}) isCompact_singleton
        (fun _ _ => (contDiffAt_id.mul contDiffAt_const).exp) (.of_forall (by simp))
    refine (((j.comp_add_left (-x)).const_smul (.refl (bend s x))).mono (by ugrow [])).congr ?_
    filter_upwards [u] with _ u
    filter_upwards [bend_high u s] with y hy
    rw [hy, (bend_high u s).eq_of_nhds, smul_eq_mul, ← Real.exp_add, ← add_mul, add_neg_cancel_left]
  have h : Ev (0 ≤ x ∧ x ≤ 1) := by ugrow [l, u]
  exact (bend_compact s h).mono (by ugrow [bend_same s h])

lemma rpow_same {x y : Hy ℝ} (h : x ≐ y) (p : Ev (0 < x)) (q : Ev (0 < y)) (s : ℝ) :
    x ^ s ≐ y ^ s := by
  have g : x ≐[Budget.base] y := by ugrow [h]
  ugrow [g.rpow (Moderate.powers0 _) (.const s) p q]

lemma bend_exp (s : ℝ) (x : Hy ℝ) : bend s x ≐ (1 + Real.exp x) ^ s := by
  have p : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
  by_cases u : Ev (1 < x)
  · have e : Ev (bend s x = Real.exp x ^ s ∧ 1 ≤ Real.exp x) := u.mono fun h =>
      ⟨by rw [(bend_high h s).eq_of_nhds, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp],
        Real.one_le_exp (zero_le_one.trans h.le)⟩
    have he : Real.exp x ≐ 1 + Real.exp x := by ugrow [e]
    ugrow [e, rpow_same he p (by ugrow [p]) s]
  have g : Ev (Real.exp x ≤ Real.exp 1) :=
    (ev_not.mpr u).mono fun h => Real.exp_le_exp.mpr (not_lt.mp h)
  have he : 1 + Real.exp x ≐ 1 := by ugrow [p, g]
  have a := rpow_same he (by ugrow [p]) (.of_forall one_pos) s
  simp only [Real.one_rpow] at a
  by_cases l : Ev (x < 0)
  · have e : Ev (bend s x = 1) := l.mono fun h => (bend_low h s).eq_of_nhds
    ugrow [e, a]
  · ugrow [a, bend_same (x := x) s (by ugrow [u, l])]

lemma onLog_taper {d : ℝ} (p : 0 < d) (s : ℝ) (x : ℝ) :
    onLog (taper d s) x = bend s (Real.log d + x) := by
  simp [onLog, taper, Real.log_mul p.ne' (Real.exp_pos x).ne']

section
variable {d : Hy ℝ}

lemma taper_same (p : Ev (0 < d)) (s : ℝ) (q : Ev (0 < k)) :
    taper d s k ≐ tw d s k := by
  have e : Ev ((1+Real.exp (Real.log (d*k))) ^ s = tw d s k) := by
    filter_upwards [p, q] with _ p q
    rw [Real.exp_log (mul_pos p q)]; rfl
  unfold taper
  ugrow [bend_exp s (Real.log (d*k)), e]

lemma lazy_taper [Zoom] [Depth] [Early] (c : Mode)
    (p : Ev (0 < d)) (s : ℝ) (h : c = .wild → d ≺[poly] r) :
    Lazy c (taper d s) where
  toModerate := (Moderate.tw (p.mono le_of_lt) s).congr
    (fun _ _ => .of_forall (Real.exp_pos _)) (fun k q => by
      have t := taper_same p s (q.mono (lt_of_lt_of_le one_pos))
      ugrow [t])
  jet x := by
    have e : Ev (onLog (taper d s) x = bend s (Real.log d + x)) :=
      p.mono fun g => onLog_taper g s x
    exact (((bend_jet s (Real.log d + x)).comp_add_left _).mono (by ugrow [e])).congr
      (p.mono fun g => .of_forall (onLog_taper g s))
  flat hc x hx := by
    have t : Ev (d * Real.exp x < 1) := by ugrow [h hc, hx]
    filter_upwards [p, t] with _ p t
    have e : Real.log d + x < 0 := by rwa [← Real.exp_lt_exp, Real.exp_add, Real.exp_log p, Real.exp_zero]
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually (bend_low e s)]
      with y hy
    exact (onLog_taper p s y).trans hy

end

/-! ## Invariant cutoff -/

open SmoothBranching.Cyl

def center (z : Phase) := Cyl.ell z.1 + Cyl.ell z.2

lemma Live.center_cont {z} (h : Live z) : ContinuousAt center z :=
  ((contDiffAt_ell (m := 1) h.1).continuousAt.comp continuous_fst.continuousAt).add
    ((contDiffAt_ell (m := 1) h.2).continuousAt.comp continuous_snd.continuousAt)

def Window.zeta (w : Window) : Scalar := w.cut ∘ center

variable {z : Hy Phase}

lemma Node.rad2 (q : Node k z) : rad z.2 ≐ k := by ugrow [q.ξ, rad_same z.2]
lemma Node.rad2pos (q : Node k z) : Ev (0 < rad z.2) := q.ne.mono rad_pos

lemma Node.center_exp (q : Node k z) : Real.exp (center z) ≐ k := by
  have e : Ev (Real.exp (center z) = rad z.1 * rad z.2) := by
    filter_upwards [q.live] with _ g
    rw [center, Cyl.ell, Cyl.ell, Real.exp_add, Real.exp_log (rad_pos g.1), Real.exp_log (rad_pos g.2)]
  ugrow [e, q.rad2, ann_same q.x]

section
variable [Zoom] [Depth] {c : Adj.Mode}

lemma LiveRange.zeta_bulk (h : LiveRange c w) (q : Node k z) (g : Bulk w k) :
    Ev (w.zeta =ᶠ[𝓝 z] fun _ => 1) := by
  filter_upwards [h.cut_one (g.shift (.of_forall (Real.exp_pos _)) q.center_exp), q.live] with _ e l
  exact e.comp_tendsto l.center_cont

lemma LiveRange.zeta_inactive (h : LiveRange c w) (q : Node k z) (g : ¬ Active w k) :
    Ev (w.zeta =ᶠ[𝓝 z] fun _ => 0) := by
  have n : ¬ Active w (Real.exp (center z)) :=
    fun t => g (t.shift q.pos (by ugrow [q.center_exp]))
  filter_upwards [h.cut_zero n, q.live] with _ e l
  exact e.comp_tendsto l.center_cont

/-! ## Symbols (local, before wrapping) -/

namespace Profile

def wtFreq (d : Profile) (w : Window) (z : Phase) := onLog w.σ (d.f z)

def amplitude (d : Profile) (w : Window) (z : Phase) :=
  w.zeta z * (d.sign z * d.carry z.1 * d.wtFreq w z ^ 2)

end Profile

/-- Local penalty before frequency taper. -/
def penalty (L : ℝ → ℝ) (d : Profile) (w : Window) (z : Phase) :=
  w.zeta z * (d.wtFreq w z ^ 2 * d.w z.1 *
    (L (rad z.2) / rad z.2 ^ 3))

def localSym (L : ℝ → ℝ) (d : Profile) (w : Window) : SymData :=
  ⟨d.P, part, d.amplitude w, d.off, d.inv, penalty L d w⟩

namespace Sound

variable {d : Hy Profile}
variable (h : Sound c d) (q : Node k z)
include h q

lemma center_macro (n : ℕ) :
    SJ mac n (sc2 1 k) z 1 (fun y => center y - Real.log k) := by
  refine (h.through_ref q (fun y => center (y.1, y.2.2.2)) (.const _) ?_).congr ?_
  · exact .of_forall fun y g =>
      (ContDiffAt.comp (g := Cyl.ell) y (contDiffAt_ell (ann_ne g.1)) contDiffAt_id.fst).add
        (ContDiffAt.comp (g := Cyl.ell) y (contDiffAt_ell g.2.2.2) contDiffAt_id.snd.snd.snd)
  · filter_upwards [q.live, q.pos] with _ l hp
    filter_upwards [l.near] with y g
    simp only [param, center, Cyl.ell, rad_smul, abs_of_pos (inv_pos.mpr hp)]
    rw [Real.log_mul (inv_ne_zero hp.ne') (rad_pos g.2).ne', Real.log_inv]
    ring

variable [Early] [Slow]

lemma zeta (w : Hy Window) :
    Amp subp c.δ k z (d.w z.1) 1 w.zeta :=
  Amp.shift_through (f := center) (Real.log k) (h.amp_macro q (h.center_macro q))
    ((cut_jet w _).mono_budget (Budget.base_le _))

variable (l : LiveRange c w) (g : Active w k)
include l

omit [Early] [Slow] in
lemma weight (g : Active w k) : d.wtFreq w z ≐[subp] w.σ k := by
  have e : Ev (1 ≤ Real.exp (d.f z)) := by
    have p : Ev (0 < Real.exp (d.f z)) := .of_forall (Real.exp_pos _)
    ugrow [p, h.exp_f q, (l.high_of g).huge, subp_poly]
  exact l.same e (l.high_of g).one (h.exp_f q)

omit [Early] [Slow] in
lemma weight_flat (c' : c = .wild) (p : r*k ≲[poly] 1) :
    Ev (d.wtFreq w =ᶠ[𝓝 z] fun _ => 1) := by
  have t := l.flat c' (d.f z) (by ugrow [p, h.exp_f q, subp_poly])
  filter_upwards [t, h.flight, q.live] with _ e h q
  exact e.comp_tendsto (h.f_diff q).continuousAt

include g

omit [Slow] in
lemma weight_amp : Amp (c.cost k) c.δ k z (d.w z.1) (w.σ k) (d.wtFreq w) := by
  by_cases t : c = .wild ∧ r*k ≲[poly] 1
  · have e := h.weight_flat q l t.1 t.2
    have b : Ev (d.wtFreq w z = 1) := e.mono EventuallyEq.eq_of_nhds
    exact (Amp.const (by ugrow [h.weight q l g, b, c.subp_cost k])).congr e
  have a : c.coarse ≤ c.cost k := by
    cases c
    · exact le_rfl
    · rw [cost, ite_eq_right (fun p => t ⟨rfl, p⟩)]
      exact le_rfl
  exact (Amp.shift_through (Real.log k) ((h.amp_f q).mono_budget a)
    ((l.jet (d.f z)).mono_budget (Budget.base_le _))).mono
      ((h.weight q l g).1.mono (c.subp_cost k))

lemma amplitude :
    Amp (c.cost k) c.δ k z (d.w z.1) (w.σ k ^ 2) (d.amplitude w) := by
  have b := c.subp_cost k
  have a := h.weight_amp q l g
  unfold Profile.amplitude; simp only [sq]
  exact (((h.zeta q w).mono_budget b).mul
    ((((h.amp_sign q).mul (h.amp_carry q)).mono_budget b).mul (a.mul a))).mono (by ugrow [])

end Sound

def Mode.slope : Mode → ℝ
  | .mild => 0
  | .wild => 0.01

lemma Mode.L_scale [Early] (c : Mode) (hp : Ev (0 < k)) :
    Ev (∀ t : ℝ, 0 ≤ t → c.L (k*t) = c.L k * t ^ c.slope) := by
  cases c
  · exact .of_forall (fun t _ => by simp [L, slope])
  · filter_upwards [hp, Mode.wild.δpos] with _ hp hd t ht
    simp only [L, q, slope, ← mul_assoc]
    rw [Real.mul_rpow (mul_pos hd hp).le ht]

omit [Zoom] [Depth] in
lemma rad_pow_cd {n : ℕ} {ξ : X4} (hx : ξ ≠ 0) (s : ℝ) :
    ContDiffAt ℝ n (fun y => rad y ^ s) ξ := by
  refine (((contDiffAt_ell hx).mul (contDiffAt_const (c := s))).exp).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy using Real.rpow_def_of_pos (rad_pos hy) s

lemma Node.pen_rad [Early] (q : Node k z) (c : Mode) (n : ℕ) :
    SJ mac n (sc k) z.2 (c.L k / k^3) (fun y => c.L (rad y) / rad y ^ 3) := by
  refine (SJ.sc_dilate q.kne (q.kne.mono (fun h => smul_inv_smul₀ h z.2))).mpr ?_
  have hj : JetAt mac n 1 (fun y => rad y ^ c.slope / rad y ^ 3) (k⁻¹ • z.2) :=
    q.fits_ξ.jet (.const _) (.of_forall fun _ g => (rad_pow_cd g _).div
      ((contDiffAt_rad g).pow 3) (pow_ne_zero _ (rad_pos g).ne'))
  refine ((hj.const_smul (.refl (c.L k / k^3))).mono (by ugrow [])).congr ?_
  filter_upwards [q.pos, c.L_scale q.pos] with _ p e
  exact .of_forall fun y => by
    dsimp only
    rw [rad_smul, abs_of_pos p, e _ (rad_nonneg _), mul_pow, smul_eq_mul,
      div_mul_div_comm]

variable [Early] [Slow]

namespace Sound

variable {d : Hy Profile}
variable (h : Sound c d) (q : Node k z) (l : LiveRange c w)
include h q l

lemma penalty_sj (g : Active w k) (n : ℕ) :
    SJ (c.cost k) n (sc2 c.δ k) z (k * w.σ k ^ 2 * d.w z.1 * c.L k / k^4)
      (penalty c.L d w) := by
  have b := c.subp_cost k
  have v := ((q.pen_rad c n).mono_budget (mac_subp.trans b)).of_snd (z := z) (δ := c.δ)
  have a := (h.weight_amp q l g).sj n
  unfold penalty; simp only [sq]
  exact ((((h.zeta q w).sj n).mono_budget b).mul
    (((a.mul a).mul (((h.w_sj q.x n).mono_budget b).of_fst)).mul v)).mono (by ugrow [q.kne])

omit [Slow] in
lemma penalty_pos (g : Bulk w k) :
    Positive subp (k * w.σ k ^ 2 * d.w z.1 * c.L k / k^4)
      (penalty c.L d w z) := by
  have e : Ev (w.zeta z = 1) := (l.zeta_bulk q g).mono EventuallyEq.eq_of_nhds
  unfold Positive penalty
  ugrow [h.weight q l g.active, q.rad2pos, q.rad2, q.pos,
    c.L_same q.rad2pos q.pos (by ugrow [q.rad2]), e, c.Lpos q.rad2pos,
    l.pos_of g.active, h.wpos q.x]

lemma bracket (g : Bulk w k) (hp : Ev (d.p z = 0)) :
    Positive subp (k * w.σ k ^ 2 * d.w z.1)
      (pb d.p (d.amplitude w) z) := by
  refine h.escape_pb q hp ((l.pos_of g.active).mono ne_of_gt)
    ((l.jet (d.f z) 1).cd.mono (fun e => e.differentiableAt (by decide)))
    (h.weight q l g.active) (l.deriv_bound (d.f z)) ?_
  filter_upwards [l.zeta_bulk q g] with _ e
  filter_upwards [e] with y e
  rw [Profile.amplitude, e, one_mul]
  rfl

lemma bulk_region (g : Bulk w k) :
    c.E ≲[c.cost k] 1 ∨ Ev (d.off =ᶠ[𝓝 z] fun _ => 1) ∨ Ev (FlatFreq (d.amplitude w) z) := by
  cases c
  · exact .inl (.refl _)
  by_cases p : r*k ≲[poly] 1
  swap
  · exact .inl (Mode.tame p)
  right
  refine ev_or.mp ?_
  filter_upwards [h.region q, h.weight_flat q l rfl p, l.zeta_bulk q g] with _ r t e
  apply r.imp_right
  intro s
  have u : d.amplitude w =ᶠ[𝓝 z] fun y => d.sign z * d.carry y.1 := by
    filter_upwards [t, e, s] with y t e s
    rw [Profile.amplitude, e, s, t, one_pow, mul_one, one_mul]
  exact u.trans (u.symm.comp_tendsto (continuous_fst.prodMk continuous_const).continuousAt)

variable (hx : Ev (z.1 ∈ heart))

omit [Zoom] [Depth] [Early] [Slow] h l q in
lemma heart_w (d : Hy Profile) (hx : Ev (z.1 ∈ heart)) :
    Ev (d.W z.1 = d.w z.1) :=
  hx.mono fun g => (W_eq (middle_inside (heart_inside g))).eq_of_nhds

open SmoothBranching.Render
include hx

lemma symAt [Gravity.API] (g : Active w k) :
    SymAt (c.cost k) c.δ k (c.q k) c.E (c.L k) (w.σ k) (d.W z.1) (c.eps (d.W z.1))
      z (localSym c.L d w) := by
  have e := heart_w d hx
  have a := h.amplitude q l g
  have b := mac_subp.trans (c.subp_cost k)
  exact
    { toOpAt := h.opAt (l.high_of g) z.1 (l.pos_of g)
      freq := by ugrow [q.ξ]
      χ := JetAt.of_compact (ring_compact ..) (fun _ _ =>
        (part_cut.smooth.of_le (by decide)).contDiffAt) hx
      A := a.sj 200
      dxA := fun i => (a.dx 200 i).mono (by ugrow [e])
      inv := (h.inv_sj q).lower.mono_budget b
      off := (h.off_sj q).lower.mono_budget b
      cancel := h.cancel q hx
      pen := (h.penalty_sj q l g 200).mono (by ugrow [e]) }

open SmoothBranching.EAlg SmoothBranching.Render.Gravity in
omit hx l [Slow] in
lemma V_nonneg (hp : Ev (d.p z = 0)) : Ev (Adj.Nonneg (d.V z)) := by
  filter_upwards [hp, q.ne, h.lor_g q.x, h.block_pos q.x] with _ hp hz hg hb
  have hd : dir z.2 ≠ 0 := fun e => by simpa [e] using rad_dir hz
  have hh : quadChar (d.g z.1) (dir z.2) = 0 := by
    unfold Profile.p at hp
    rw [dir, quad_smul, hp, mul_zero]
  constructor
  · rw [Profile.V, vv, star_cx, (TT.residue_sym hg.det hh ..).eq]
  · intro v
    have a := TT.residue_nonneg hg.toLorentz (gaugeSymbol_pos hb hd).det_ne hb.1.det_ne hh
    rw [Profile.V, vv, cv_inner, re_cx, im_cx]
    exact add_nonneg (a _) (a _)

lemma coreAt [Gravity.API] (g : Bulk w k) :
    CoreAt subp (c.cost k) c.δ k (c.q k) c.E (c.L k) (w.σ k) (d.W z.1) (c.eps (d.W z.1))
      z (localSym c.L d w) d.p d.V := by
  have b := c.subp_cost k
  have e := heart_w d hx
  have e' : Ev (c.eps (d.W z.1) = c.eps (d.w z.1)) := e.mono (congrArg c.eps)
  refine
    { toSymAt := h.symAt q l hx g.active
      budget := b
      star_lead := ?_
      p_diff := (h.p_sj q).cd.mono fun t => t.differentiableAt (by decide)
      factor := (h.factor_near q hx).mono fun t => t.mono fun _ e => e.1
      V_sub := (h.V_sj q).val.mono mac_subp
      V_bound := (h.V_sj q).lower.mono_budget (mac_subp.trans b)
      dxV := fun i => (((h.V_dx q i).lower).mono_budget b).mono (by ugrow [e'])
      penalty := ?_
      cone := fun hp => ⟨(h.cone_off q hp).and (h.V_nonneg q hp), ?_⟩
      adjust := h.adjust q
      region := h.bulk_region q l g }
  · filter_upwards [hx, h.lor_g q.x] with _ hx hg
    change star (d.P.lead z) = d.P.lead z
    rw [lead_core _ ((ann_norm (heart_ann hx)).le.trans (by norm_num))
      (inner_cut.on_ hx).eq_of_nhds]
    exact star_ell hg _ _
  · exact ⟨(h.penalty_pos q l g).1, Budget.Bound.trans (by ugrow [e])
      ((h.penalty_pos q l g).2.mono b)⟩
  · exact ⟨(h.bracket q l g hp).1, Budget.Bound.trans (by ugrow [e]) (h.bracket q l g hp).2⟩

end Sound

end

/-! ## Support and the two parts of the flux -/

inductive Side
  | inner
  | outer

namespace Side

def scale : Side → ℝ
  | .inner => 1
  | .outer => 4

def lo (s : Side) := s.scale * 0.020
def hi (s : Side) := s.scale * 0.026

def strip (s : Side) := ring s.lo s.hi
def cut (s : Side) := rise s.lo s.hi

variable (s : Side)
lemma params : 1/64 < s.lo ∧ s.lo < s.hi ∧ s.hi < 1/8 := by
  cases s <;> norm_num [lo, hi, scale]

lemma heart : s.strip ⊆ heart := ring_mono s.params.1.le s.params.2.2.le

lemma cd : ContDiff ℝ ∞ s.cut :=
  rise_cd (lt_trans (by norm_num) s.params.1) s.params.2.1

lemma off {x : X4} (hx : x ∉ s.strip) (i : Ix4) : pd i s.cut x = 0 := by
  unfold strip at hx
  rw [mem_ring, mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with l|h
  · exact (rise_low s.params.2.1 l).pd_eq.trans (pd_const _)
  · exact (rise_high s.params.2.1 h).pd_eq.trans (pd_const _)

end Side

lemma part_eq : part = Side.inner.cut - Side.outer.cut := by
  unfold part mask
  norm_num [Side.cut, Side.lo, Side.hi, Side.scale]
  rfl

namespace SymData
open SmoothBranching.Rig.Adj.SymData
variable (d : SymData)

def piece (s : Side) (z : Phase) : CM :=
  d.A z • ∑ i : Ix4, pd i s.cut z.1 • dv i d.P.lead z

lemma flux_eq (h : d.χ = part) : d.flux = d.piece .inner - d.piece .outer := by
  rw [part_eq] at h
  funext z
  simp only [flux, h, piece, Pi.sub_apply,
    pd_sub (Side.inner.cd.differentiable (by decide) _) (Side.outer.cd.differentiable (by decide) _),
    sub_smul, Finset.sum_sub_distrib, smul_sub]

variable {z : Phase}

lemma piece_off (s : Side) (hx : z.1 ∉ s.strip) : d.piece s z = 0 := by
  simp [piece, s.off hx]

structure Blank (z : Phase) : Prop where
  t : d.T z = 0
  u : d.U z = 0
  j : d.J z = 0
  piece (s : Side) : d.piece s z = 0

lemma blank_x (h : d.χ = part) (hx : z.1 ∉ heart) : d.Blank z :=
  have e : d.χ =ᶠ[𝓝 z.1] fun _ => 0 := h.symm ▸ part_cut.off hx
  ⟨T_zero e.eq_of_nhds, U_zero e.eq_of_nhds, J_zero e,
    fun s => d.piece_off s (fun t => hx (s.heart t))⟩

lemma blank_freq (ha : d.A =ᶠ[𝓝 z] fun _ => 0) (hp : d.pen =ᶠ[𝓝 z] fun _ => 0) :
    d.Blank z := by
  have hi : d.iA =ᶠ[𝓝 z] fun _ => 0 :=
    ha.mono fun _ e => by rw [iA, e, map_zero]
  have t : d.T =ᶠ[𝓝 z] fun _ => 0 :=
    hi.mono fun _ e => by rw [SymData.T, e, smul_zero]
  have u : d.U =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hi, hp] with y hi hp
    change d.iA =ᶠ[𝓝 y] fun _ => 0 at hi
    have h : sharp d.iA d.P.sym y = 0 :=
      (sharp_congr_v (p := fun _ => 0)
        (hi.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt)).trans
        (sharp_zero_left ..)
    rw [sharp, hi.eq_of_nhds, zero_mul, zero_add] at h
    rw [U, C, D, h, hi.eq_of_nhds, hp]
    simp
  refine ⟨t.eq_of_nhds, u.eq_of_nhds, ?_, fun s => by simp [piece, ha.eq_of_nhds]⟩
  rw [J, sharp_congr_x (q := fun _ => 0)
    (t.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt),
    sharp_congr_v (p := fun _ => 0)
    (u.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt),
    sharp_zero_left, sharp_zero_right, flux, ha.eq_of_nhds]
  simp

end SymData

lemma blank_inactive [Zoom] [Depth] {c : Mode} (h : LiveRange c w) (d : Hy Profile)
    (kp : Ev (0 < k)) (g : ¬ Active w k) (hz : ‖z.2‖ ≐ k) :
    Ev ((localSym c.L d w).Blank z) := by
  by_cases hx : Ev (z.1 ∈ heart)
  · have q : Node k z := ⟨hx.mono (fun e => heart_ann e), hz, kp⟩
    filter_upwards [h.zeta_inactive q g] with _ he
    apply SymData.blank_freq
    · exact he.mono fun _ e => by simp [localSym, Profile.amplitude, e]
    · exact he.mono fun _ e => by simp [localSym, penalty, e]
  · exact (ev_not.mpr hx).mono fun e => SymData.blank_x _ rfl e

lemma SymAt.piece {B : Budget} {δ q E L a W ε : Hy ℝ} {d : Hy SymData}
    (h : SymAt B δ k q E L a W ε z d) (hx : Ev (z.1 ∈ heart)) (s : Side) :
    SJ B 199 (sc2 δ k) z (a^2*k) (d.piece s) := by
  have c : JetAt B 200 1 s.cut z.1 := JetAt.of_compact (ring_compact ..)
    (fun _ _ => (s.cd.of_le (by decide)).contDiffAt) hx
  apply h.A.lower.smul
  apply SJ.total
  intro i
  have r := SJ.sc_macro (c.pd i) h.δne (by ugrow [h.w])
  exact (r.of_fst.smul (h.lead.dv h.kne i)).mono (by ugrow [])

/-! ## Flux transformation laws -/

section

lemma pd_dilate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) (x : X4)
    (f : X4 → F) (i : Ix4) :
    pd i (fun y => f (a • y)) x = a • pd i f (a • x) := by
  rw [pd, fderiv_comp_smul]; rfl

def Profile.move (d : Profile) (j : ℤ) : Profile :=
  ⟨recenter j d.B, recenter j d.ref, recenter j d.g, recenter j d.w, recenter j d.a,
    Exit.F j d.f⟩

lemma move_add (d : Profile) (i j : ℤ) :
    d.move (i+j) = (d.move i).move j := by
  have h : Exit.F (i+j) d.f = Exit.F j (Exit.F i d.f) := by
    funext; simp only [Exit.F, neg_add, dy_add]
  rw [Profile.move, add_comm i j, recenter_add, recenter_add, recenter_add, recenter_add, recenter_add,
    add_comm j i, h]
  rfl

open Side

variable {x ξ : X4}

local notation "four" => (4:ℝ)

lemma strip_scale (x : X4) : four • x ∈ Side.outer.strip ↔ x ∈ inner.strip := by
  simp only [strip, lo, hi, scale, mem_ring, mem_Icc, rad_smul, abs_of_pos (by norm_num : 0 < four),
    one_mul, mul_le_mul_iff_of_pos_left (by norm_num : 0 < four)]

lemma cut_pd_scale (x : X4) (i : Ix4) :
    pd i inner.cut x = four * pd i Side.outer.cut (four • x) := by
  have e : inner.cut = fun x => Side.outer.cut (four • x) := by
    funext x
    simp only [Side.cut, rise, lo, hi, scale, rad_smul, abs_of_pos (by norm_num : 0 < four)]
    congr 1; ring
  rw [e, pd_dilate]; rfl

lemma center_scale (hx : x ≠ 0) (hz : ξ ≠ 0) :
    center (x, four • ξ) = center (four • x, ξ) := by
  have p : four ≠ 0 := by norm_num
  simp only [center, Cyl.ell, rad_smul, Real.log_mul (abs_ne_zero.mpr p) (rad_pos hx).ne',
    Real.log_mul (abs_ne_zero.mpr p) (rad_pos hz).ne']
  abel

lemma dy_two (x : X4) : dy 2 x = four • x := by norm_num [dy]

namespace Profile

variable (d : Profile)

lemma amplitude_scale (w : Window) (hx : x ≠ 0) (hz : ξ ≠ 0) :
    d.amplitude w (four • x, ξ) = four^2 * (d.move 2).amplitude w (x, four • ξ) := by
  have e : dy (-2) (four • ξ) = ξ := by rw [← dy_two]; exact dy_neg_dy ..
  simp only [amplitude, move, carry, rad_smul, Window.zeta, wtFreq, sign, look,
    recenter_apply, Function.comp_apply, Exit.F, dy_two, e, center_scale hx hz,
    ang_scale (by norm_num : 0 < four), abs_of_pos (by norm_num : 0 < four)]
  ring

lemma lead_here (hx : x ∈ heart) (ξ : X4) :
    d.P.lead (x, ξ) = ell (d.g x) (d.B x) ξ :=
  lead_core d ((ann_norm (heart_ann hx)).le.trans (by norm_num))
    (inner_cut.on_ hx).eq_of_nhds

lemma lead_scale (hx : x ∈ heart) (hx' : four • x ∈ heart) (i : Ix4) (ξ : X4) :
    dv i (d.move 2).P.lead (x, four • ξ) =
      four • dv i d.P.lead (four • x, ξ) := by
  let f := fun y => (d.move 2).P.lead (x, y)
  let g := fun y => d.P.lead (four • x, y)
  have e : (fun y => f (four • y)) = (four^2) • g := by
    funext y
    rw [Pi.smul_apply]
    unfold f g
    rw [lead_here _ hx, lead_here _ hx', ell_smul]
    simp only [move, recenter_apply, dy_two]
  have t := pd_dilate four ξ f i
  rw [e, pd_const_smul, sq, mul_smul] at t
  exact smul_right_injective _ (by norm_num : four ≠ 0) t.symm

lemma piece_scale (w : Window) (L : ℝ → ℝ) (x : X4) (hz : ξ ≠ 0) :
    (localSym L (d.move 2) w).piece .inner (x, four • ξ) =
    (localSym L d w).piece .outer (four • x, ξ) := by
  by_cases h : x ∈ inner.strip
  swap
  · rw [SymData.piece_off _ _ h, SymData.piece_off _ _ (mt (strip_scale x).mp h)]
  have hx := inner.heart h
  have hx' := Side.outer.heart ((strip_scale x).mpr h)
  simp only [SymData.piece, localSym, d.lead_scale hx hx', cut_pd_scale,
    d.amplitude_scale w (ann_ne (heart_ann hx)) hz, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

/-- Echo through a period step. -/
structure Repeats (p : ℕ) : Prop where
  B : Echo p d.B
  ref : Echo p d.ref
  g : Echo p d.g
  w : Echo p d.w
  a : Echo p d.a
  f {x ξ : X4} : x ≠ 0 → ξ ≠ 0 → d.f (dy p x, dy (-(p : ℤ)) ξ) = d.f (x, ξ)

end Profile

namespace Profile.Repeats

variable {p : ℕ} {d : Profile}

lemma step {E : Type} [AddCommMonoid E] [Module ℝ E] {f : X4 → E}
    (h : Echo p f) (i : ℤ) : recenter (i+p) f = recenter i f := by
  ext x
  rw [add_comm, recenter_apply, recenter_apply, dy_add, h]

variable (h : d.Repeats p)
include h

lemma f_step (i : ℤ) (hx : x ≠ 0) (hz : ξ ≠ 0) :
    (d.move (i+p)).f (x, ξ) = (d.move i).f (x, ξ) := by
  rw [add_comm]
  simp only [move, Exit.F, neg_add, dy_add]
  exact h.f (by simpa) (by simpa)

lemma W_step (i : ℤ) : (d.move (i+p)).W = (d.move i).W := by
  simp only [W, move, step h.w]

lemma amplitude_step (w : Window) (i : ℤ) (hx : x ≠ 0) (hz : ξ ≠ 0) :
    (d.move (i+p)).amplitude w (x, ξ) = (d.move i).amplitude w (x, ξ) := by
  rw [amplitude, amplitude, wtFreq, wtFreq, h.f_step i hx hz]
  simp only [sign, carry, move, step h.a, step h.ref]

lemma piece_step (w : Window) (L : ℝ → ℝ) (i : ℤ) (s : Side) (x : X4) (hz : ξ ≠ 0) :
    (localSym L (d.move (i+p)) w).piece s (x, ξ) =
    (localSym L (d.move i) w).piece s (x, ξ) := by
  by_cases e : x ∈ s.strip
  swap
  · rw [SymData.piece_off _ _ e, SymData.piece_off _ _ e]
  have eP : (d.move (i+p)).P = (d.move i).P := by
    simp only [P, move, step h.g, step h.B]
  simp only [SymData.piece, localSym,
    h.amplitude_step w i (ann_ne (heart_ann (s.heart e))) hz, eP]

end Profile.Repeats
end

/-- Unrecentered profile. Its move is definitionally the profile atIndex. -/
def Atlas.source (a : Atlas) : Hy Profile := ⟨a.B, a.ref, a.metField, a.w, a.a, a.f⟩

lemma Valid.repeats [Zoom] [Depth] {a : Atlas} (h : Valid a) :
    Ev (a.source.Repeats a.p) := by
  filter_upwards [h.echo, h.cert.echo, h.cert.escape] with _ e w t
  refine ⟨e.2.2, e.1, ?_, w, t.echo_a, fun hx hz => t.echo_f hx hz⟩
  simp only [Atlas.source, Atlas.metField]
  cases a.c
  · exact e.1
  · exact e.2.1

lemma Node.side {B : Budget} (q : Node k z) {ξ : Hy X4} (hz : ‖ξ-z.2‖ ≺[B] k) :
    Node k (z.1, ξ) :=
  ⟨q.x, by vgrow! [hz, q.ξ], q.pos⟩

lemma Sound.positive_J [Zoom] [Depth] [Early] [Slow] [Render.Gravity.API]
    {c : Mode} {d : Hy Profile}
    (h : Sound c d) (q : Node k z) (l : LiveRange c w) (hx : Ev (z.1 ∈ heart)) (g : Bulk w k)
    {v : Hy CV} (hv : Ev (‖v‖ = 1)) :
    Positive subp (part z.1 * (k * w.σ k ^ 2 * d.W z.1))
      (⟪v, (localSym c.L d w).J z v⟫ + k * w.σ k ^ 2 * d.W z.1 / c.q k ^ 9) :=
  (h.coreAt q l hx g).pos_J
    (fun _ e => h.coreAt (q.side e) l hx g)
    (.of_forall (part_cut.bounds _).1) hv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
