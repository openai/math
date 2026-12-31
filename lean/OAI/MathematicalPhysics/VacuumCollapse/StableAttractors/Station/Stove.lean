module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeMild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindRise

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Drum construction: sound and guards via a radial certificate [V] H1

Construction shared by the permanent stationary wedges
and the hierarchy of wedges in packet epochs. We use the aligned coordinates of a converging
family of stations, each equipped with a radial certificate. Our
radial defining function is (up to a small error) certificate
minus rim value 0.25 + d, in these coordinates.

A `Stove` sets up the converging family; a `Flame` specifies one
drum in it (all at the hyperreal level). Here:

* `Flame.sound`: soundness, plus the slack and cavity estimates
  describing how much of the full drum is left out of the wedge;
* `Flame.inside`: enclosure of the horizon;
* `Flame.guard`: outflow test with margin of order d.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section

open Cyl Source Wedge Gauge Set Filter Topology
variable {c : Config} {S : Station c} {T : ℋ (Station c)}

/-- A convergent family equipped with radial certificates. -/
structure Stove (T : ℋ (Station c)) (S : Station c) where
  mild : Mild T S
  uniform : Uniform T S
  f : ℋ (X 4 → ℝ)
  f₀ : X 4 → ℝ
  q : ℝ
  cert : Ev (Cert 1 .inner (T.G .inner) univ (T.H .inner) f q)
  cert₀ : Cert 1 .inner (S.G .inner) univ (S.H .inner) f₀ q
  cv (n : ℋ ℤ) {x : ℋ (X 4)} {y} : Ev (x ∈ tube 1) → Cv (x-X.cons (n*S.L) 0) y →
    CvJet 1 f x f₀ y

namespace Stove
open Extensions
open scoped Dominance Price

variable (A : Stove T S)

/-- Aligned certificate pullback. -/
@[expose] def base : ℋ (X 4 → ℝ) := fun x => A.f (T.orbit.phi x)
@[expose] def limit (x : X 4) := A.f₀ (S.orbit.phi x)

@[expose] def Blow (C : ℋ ℝ) := ∀ a : ℝ, Ev (a ≤ C)

/-- Width grows slowly relative to the angular patch.
The patch shrinks slowly relative to radial displacement d.
We express a jump via some gauge that can afford one scale but
not the next. Thus arbitrary power separation. -/
structure Scales (D : ℋ Drum) (d : ℋ ℝ) : Prop where
  upper : Blow D.upper
  lower : Ev (D.lower < -1)
  patch : Ev (0 < D.patch)
  gauge : ∃ G : Gauge, G.Dom (D.upper - D.lower) 1 ∧ ¬ G.Dom (1 : ℋ ℝ) D.patch
  level : Ev (0 < d)
  thin : ∃ G : Gauge, G.Dom (1 : ℋ ℝ) D.patch ∧ ¬ G.Dom (1 : ℋ ℝ) d
  tail : Ev (0 < D.tail)
  square : ordinary.Dom D.tail (d^2)

/-- Drum set up with radial function base − .25 − d up to errors of order d². -/
structure Flame (D : ℋ Drum) (d : ℋ ℝ) : Prop extends Scales D d where
  center : Ev (D.o = focus)
  rate : Ev (D.b = S.v)
  error {x : ℋ (X 4)} : Ev (x ∈ tube 1) →
    ordinary.Sym 1 (fun y => D.r y - (A.base y - 0.25 - d)) x 1 (d^2)

namespace Blow
variable {C : ℋ ℝ}

theorem big (h : Blow C) : ¬ordinary.Dom C 1 := by
  rintro ⟨r, b⟩
  obtain ⟨_, i, m⟩ := ((h (r+1)).and b).exists
  simp only [Real.norm_eq_abs, abs_one, mul_one] at m
  price only [i, m]

theorem pos (h : Blow C) : Ev (0 < C) := (h 1).mono fun i => one_pos.trans_le i

theorem inv (h : Blow C) : Cv C⁻¹ 0 := by
  apply cv_zero_iff.mpr
  dominance only [h.big]

end Blow

variable {D : ℋ Drum} {d : ℋ ℝ} {x : ℋ (X 4)}

namespace Scales

variable (h : Scales D d)
include h

theorem tiny : ¬ordinary.Dom (1 : ℋ ℝ) D.patch := by
  obtain ⟨_, _, b⟩ := h.gauge
  dominance only [b]

theorem dtiny : ¬ordinary.Dom (1 : ℋ ℝ) d := by
  obtain ⟨_, _, b⟩ := h.thin
  dominance only [b]

theorem small : Cv D.patch 0 := cv_zero_iff.mpr (by dominance only [h.tiny])
theorem dcv : Cv d 0 := cv_zero_iff.mpr (by dominance only [h.dtiny])

end Scales

/-! ## Certificate: positivity in the limit -/

include A in
theorem winds : S.Winds := A.mild.winds

theorem base_cv {n : ℋ ℤ} {y} (hx : Ev (x ∈ tube 1)) (cx : Cv (x-X.cons (n*S.L) 0) y) :
    CvJet 1 A.base x A.limit y := by
  have c := (A.mild.charts cx).1.lower (show 1 ≤ (5:ℕ∞) by decide)
  exact (A.cv n (by evt [hx, A.mild.ev] with hx t; exact t.phi_tube.mpr hx) c.val).comp_shift c

theorem inside_small (h : S.Winds) {y : X 4} (hg : gap (S.H .inner) y ≤ 0) :
    rad y < 0.26 :=
  (sub_nonpos.mp hg).trans_lt ((h.opt.horizon .inner).range y trivial).2

theorem limit_small {y : X 4} (hy : y ∈ tube 1) (hr : A.limit y ≤ 0.25) : rad y < 0.4 := by
  have ht := A.winds.phi_tube.mpr hy
  have i := inside_small A.winds (le_of_not_gt ((A.cert₀.gt trivial ht).not.mp (not_lt.mpr hr)))
  have b : y ∈ tube 0.33 :=
    (chart_mem_tube (A.winds.valid _) le_rfl).mp (i.le.trans (by norm_num))
  exact lt_of_le_of_lt b (by norm_num)

theorem limit_axis (t : ℝ) : A.limit (X.cons t focus) = 0.25 :=
  (A.cert₀.eq _ trivial (A.winds.phi_tube.mpr (Drum.rad_focus_lt_one t).le)).mpr
    (A.winds.axis_gap t)

private theorem strip (h : S.Winds) {x : X 4} (hx : ‖X.tail x-focus‖ ≤ 0.05)
    (hg : gap (S.H .inner) x = 0) : |(X.tail x-focus) 0| < 0.03 := by
  obtain ⟨p, q⟩ := (h.opt.horizon .inner).rad_mem trivial hg
  let y := X.tail x
  change |y 0 - 0.25| < _
  have l : 0.24 < len y := p
  have r : y 0 < 0.26 := lt_of_le_of_lt ((le_abs_self _).trans (abs_apply_le_len y 0)) q
  have e := pow_le_pow_left₀ (len_nonneg (y-focus)) (Drum.small_len (by decide) hx) 2
  rw [len_sub_sq, X.dot_tail] at e
  simp only [focus, X.tail_cons, X.cons_zero, dotProduct_zero, add_zero, X.len_sq_cons,
    len_zero] at e
  refine abs_lt.mpr ⟨?_, sub_lt_iff_lt_add.mpr (r.trans (by norm_num))⟩
  linarith only [e, pow_lt_pow_left₀ l (by norm_num) (by decide : (2 : ℕ) ≠ 0)]

/-- Alignment preserves verticality at this part of the horizon. -/
theorem up_phi {y : X 4} (hy : y ∈ tube 1) (hr : A.limit y = 0.25)
    (hn : ‖X.tail (S.orbit.phi y)-focus‖ ≤ 0.05) :
    (∃ a > (0:ℝ), fderiv ℝ S.orbit.phi y up4 = a • up4) ∧
      0 < fderiv ℝ A.limit y up4 := by
  have ht := A.winds.phi_tube.mpr hy
  have g := (A.cert₀.eq _ trivial ht).mp hr
  have m := strip A.winds hn g
  refine A.winds.vertical m ((A.cert₀.reg _ trivial ht).diff le_rfl) ?_
  have hor := (A.winds.opt.horizon .inner).of_le
    (show 1 ≤ _ by norm_cast; have := A.winds.many; omega)
  rw [A.cert₀.df hor g up4]
  exact mul_pos (A.cert₀.pos.trans_le (A.cert₀.slope _ trivial ht g.ge)) (A.winds.up_gap m).2

theorem up_limit (t : ℝ) : 0 < fderiv ℝ A.limit (X.cons t focus) up4 := by
  refine (A.up_phi (Drum.rad_focus_lt_one t).le (A.limit_axis t) ?_).2
  simp only [Aug.Play.phi, chart, X.tail_cons, X.cons_zero]
  exact (Pose.Valid.center_near (A.winds.valid t)).le.trans (by norm_num)

/-- Vertical horizon position at small angles. -/
private theorem crown (s : ℋ ℝ) {θ : ℋ (X 2)} (cθ : Cv θ 0) :
    ∃ u : ℋ ℝ, ordinary.Dom u (rho S.v θ) ∧ Cv u 0 ∧
      Ev (A.base (X.cons s (focus + X.cons u θ)) = 0.25) := by
  obtain ⟨ε, pe, C, pc, r, pr, g⟩ := A.winds.horizon_graph
  have b : Ev (‖θ‖ ≤ r) := cθ.norm.eventually (ge_mem_nhds (by simpa))
  obtain ⟨u, h⟩ := Ev.exists_iff.mp (((A.mild.ev.and (A.mild.close ε pe)).and b).mono
    fun h => g _ h.1.1 h.1.2 s θ h.2)
  have i := (cθ.post A.winds.rates.weights.rho_reg.continuous.continuousAt).const_mul C
  rw [rho_zero, mul_zero] at i
  have cu : Cv u 0 := squeeze_zero_norm' (h.mono fun p => p.2.1) i
  refine ⟨u, ⟨C, h.mono fun p =>
    p.2.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) pc.le)⟩, cu, ?_⟩
  have tube : Ev (X.cons s (focus + X.cons u θ) ∈ tube 1) :=
    (cv_focus (by simpa using (cu.xcons cθ).const_add focus)).mono fun h => h.le
  evt [h, tube, A.mild.ev, A.cert] with h t w cert
  exact (cert.eq _ trivial (w.phi_tube.mpr t)).mpr h.2.2

variable {A}

theorem deriv_error {f g : ℋ (X 4 → ℝ)} {s : ℋ ℝ}
    (e : ordinary.Sym 1 (fun y => f y - g y) x 1 s)
    (hg : Ev (CAt 1 g x)) :
    Ev (CAt 1 f x) ∧ ordinary.Dom (fderiv ℝ f x - fderiv ℝ g x) s := by
  have r : Ev (CAt 1 f x) := by
    evt [e.uc 1 le_rfl, hg] with i hg
    simpa only [sub_add_cancel] using! i.add hg
  refine ⟨r, (e.drift.d1_one le_rfl).congr ?_⟩
  evt [r, hg]
  exact fderiv_fun_sub (r.diff le_rfl) (hg.diff le_rfl)

namespace Flame

variable (h : A.Flame D d)
include h

theorem derr (hx : Ev (x ∈ tube 1)) :
    Ev (CAt 1 D.r x) ∧ ordinary.Dom (fderiv ℝ D.r x - fderiv ℝ A.base x) (d^2) := by
  obtain ⟨_, _, c⟩ := Wrap.block A.winds.opt.pos hx
  have r := (A.base_cv hx c).uc 1 le_rfl
  simpa only [fderiv_sub_const] using deriv_error (h.error hx)
    (r.mono fun i => (i.sub contDiffAt_const).sub contDiffAt_const)

theorem cv {n : ℋ ℤ} {y} (hx : Ev (x ∈ tube 1)) (cx : Cv (x-X.cons (n*S.L) 0) y) :
    Cv (D.r x) (A.limit y-0.25) ∧ Cv (fderiv ℝ D.r x) (fderiv ℝ A.limit y) := by
  have b := A.base_cv hx cx
  constructor
  · have m := ((b.val.sub_const 0.25).sub h.dcv)
    rw [sub_zero] at m
    refine m.congr_dist ?_
    simp only [dist_eq_norm_sub']
    apply cv_zero_iff.mpr
    dominance only [(h.error hx).val, h.dtiny]
  · refine (b.fderiv_cv le_rfl).congr_dist ?_
    simp only [dist_eq_norm_sub']
    apply cv_zero_iff.mpr
    dominance! only [(h.derr hx).2, h.dtiny]

omit h in
theorem rad_wrap {b : ℋ ℝ} {y} (cx : Cv (x-X.cons b 0) y) : Cv (rad x) (rad y) := by
  simpa [Function.comp_def, Cyl.rad] using (continuous_rad.tendsto y).comp cx

theorem bounded (hx : Ev (x ∈ D.full)) : Ev (x ∈ tube 0.4) := by
  have t := hx.mono fun p => p.1
  obtain ⟨n, y, c⟩ := Wrap.block A.winds.opt.pos t
  have m := rad_wrap c
  exact m.ev (ge_mem_nhds (A.limit_small (le_of_tendsto m t)
    (sub_nonpos.mp (le_of_tendsto (h.cv t c).1 (hx.mono fun p => p.2)))))

theorem axis (cx : Cv (D.rel x) 0) :
    Ev (x ∈ tube 1) ∧ ∃ (n : ℋ ℤ) (t : ℝ), Cv (x-X.cons (n*S.L) 0) (X.cons t focus) := by
  obtain ⟨n, t, c⟩ := exists_cv_mod (x 0) A.winds.opt.pos
  have i : Cv (X.tail x) focus := by
    have m := cx.add_const focus
    rw [zero_add] at m
    exact m.congr' (by evt [h.center] with e; simp [Drum.rel, e])
  have k : Cv (x-X.cons (n*S.L) 0) (X.cons t focus) := by simpa using c.cons_shift i
  exact ⟨(rad_wrap k).ev (ge_mem_nhds (Drum.rad_focus_lt_one t)), n, t, k⟩

theorem patch_cv (hx : Ev (‖D.rel x‖ ≤ D.patch)) : Cv (D.rel x) 0 :=
  cv_zero_iff.mpr (by dominance only [hx, h.tiny])

theorem vertical (hx : Ev (‖D.rel x‖ ≤ D.patch)) : Ev (0 < pd 1 D.r x) := by
  obtain ⟨ht, n, t, ct⟩ := h.axis (h.patch_cv hx)
  have v := ((h.cv ht ct).2.clm_apply (tendsto_const_nhds (x := up4))).eventually
    (lt_mem_nhds (A.up_limit t))
  rw [up4_eq] at v
  exact v

/-- Near the axis the base certificate factors as k(v−u), k order one and
u the vertical horizon position, of order ρ by the wind comparison. -/
theorem crack (cx : Cv (D.rel x) 0) :
    ∃ k u : ℋ ℝ, Ev (0 < k) ∧ ordinary.Dom k 1 ∧ ordinary.Dom (1:ℋ ℝ) k ∧
      ordinary.Dom u (D.ρ x) ∧ Ev (A.base x - 0.25 = k * (D.v x-u)) := by
  obtain ⟨n, t, ct⟩ := exists_cv_mod (x 0) A.winds.opt.pos
  have p := A.up_limit t
  have cv : Cv (D.v x) 0 := tendsto_pi_nhds.mp cx 0
  have cθ : Cv (D.θ x) 0 := by simpa using! cx.xtail
  obtain ⟨u, dom, cu, eq⟩ := A.crown (x 0) cθ
  -- MVT up the common vertical.
  let y : ℋ (ℝ → X 4) := fun v => X.cons (x 0) (focus + X.cons v (D.θ x))
  let k : ℋ (ℝ → ℝ) := fun v => fderiv ℝ A.base (y v) up4
  have jet (v : ℋ ℝ) (hv : Ev (v ∈ uIcc u (D.v x))) :
      CvJet 1 A.base (y v) A.limit (X.cons t focus) := by
    have l : Cv v 0 := cv_segment cu cv (by simpa only [segment_eq_uIcc] using hv)
    have c : Cv (y v-X.cons (n*S.L) 0) (X.cons t focus) :=
      ct.cons_shift (by simpa using (l.xcons cθ).const_add focus)
    exact A.base_cv ((rad_wrap c).ev (ge_mem_nhds (Drum.rad_focus_lt_one t))) c
  have test : Ev (∀ v ∈ uIcc u (D.v x), HasDerivAt (A.base ∘ y) (k v) v) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro v hv
    exact ((jet v hv).uc 1 le_rfl).mono fun c =>
      c.diff1.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const ..).xcons
        ((X.hasDerivAt_time ..).const_add focus))
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp (test.mono fun h => mvt_uIcc h)
  have ck : Cv (k v) (fderiv ℝ A.limit (X.cons t focus) up4) :=
    ((jet v (hv.mono fun p => p.1)).fderiv_cv le_rfl).clm_apply cv_const
  refine ⟨_, u, ck.ev (lt_mem_nhds p), ck.dom, ck.lower_dom p.ne',
    dom.congr_right (h.rate.mono fun e => by rw [Drum.ρ, e]), ?_⟩
  evt [hv, eq, h.center] with hv eq o
  have e : y (D.v x) = x := by
    simp only [y, Drum.v, Drum.θ, X.cons_tail, Drum.rel, o, add_sub_cancel]
  rw [← eq, ← hv.2, Function.comp_apply, e]
  rfl

/-! ## Patch estimates -/

theorem weights : Ev (Weights D.b) := h.rate.mono fun e => e.symm ▸ A.winds.rates.weights

theorem rho : Ev (0 ≤ D.ρ x) := h.weights.mono fun w => w.rho_nonneg _

theorem coord (hx : Ev (D.ρ x ≤ 1)) : Ev (‖D.θ x‖ ≤ D.ρ x ^ (0.9*c.α)) := by
  evt [h.weights, h.rate, hx] with w b hx
  have r := w.rho_nonneg (D.θ x)
  refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg r _)).mpr fun i =>
    (w.coord_le _ i).trans (Real.rpow_le_rpow_of_exponent_ge' r hx
      (by have := c.α_pos; positivity) ?_)
  rw [b]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) c.α_pos.le)
    (A.winds.rates.α_bounds i).1

theorem squeeze (hv : ordinary.Dom (D.v x) d) (hr : ordinary.Dom (D.ρ x) d) :
    ordinary.Dom (D.rel x) (d ^ (0.9*c.α)) ∧ Ev (‖D.rel x‖ < D.patch/4) := by
  have j := h.coord (x := x) (by dominance only [hr, h.dtiny])
  have p := c.α_pos
  have m : ordinary.Dom (D.rel x) (d ^ (0.9*c.α)) := by
    dominance only [h.dtiny, h.level, h.rho (x := x), hr, hv, p, A.winds.rates.α_small, j,
      show Ev (‖D.rel x‖ = max |D.v x| ‖D.θ x‖) from Ev.all (Drum.norm_rel ..)]
  refine ⟨m, ?_⟩
  obtain ⟨_, P, Δ⟩ := h.thin
  dominance only [h.level, h.patch, P, Δ, p, m]

variable {θ : ℋ (X 2)}

-- Quadratic (or better) smallness of ρ throughout the patch

theorem patch_rho (ht : Ev (‖θ‖ ≤ D.patch)) :
    ordinary.Dom (Wedge.rho D.b θ) (D.patch ^ 2) := by
  have t : ordinary.Dom (Wedge.rho S.v θ) (D.patch ^ 2) := by
    refine (A.winds.rates.weights.rho_dom_coord (Ev.all (sq_nonneg _))).mpr fun i => ?_
    obtain ⟨p, q⟩ := A.winds.rates.weights i
    dominance only [ht, p, q, h.patch, h.tiny,
      show Ev (‖θ i‖ ≤ ‖θ‖) from Ev.all (norm_le_pi_norm _ _)]
  exact t.congr (h.rate.mono fun e => by rw [e])

theorem base_bar (ht : Ev (‖θ‖ ≤ D.patch)) :
    Ev (Wedge.rho D.b θ ≤ 1) := by
  dominance only [h.patch_rho ht, h.tiny]

theorem squat (ht : Ev (‖θ‖ ≤ D.patch)) :
    Ev (-(D.patch/4) < D.lo θ ∧ D.hi θ < D.patch/4) := by
  have l : Ev ((D.upper-D.lower) * Wedge.rho D.b θ < D.patch/4) := by
    obtain ⟨_, u, p⟩ := h.gauge
    dominance only [h.patch, h.patch_rho ht, u, p]
  evt [h.base_bar ht, h.upper 1, h.lower, l, h.weights] with b u m l w
  refine ⟨(neg_lt_neg l).trans_le ?_, lt_of_le_of_lt ?_ l⟩
  · rw [← neg_mul]
    exact w.mul_le_barrier b (by price only [u])
  · exact w.barrier_le_mul _ (by price only [m])

omit h in
theorem theta (hx : Ev (‖D.rel x‖ ≤ D.patch)) : Ev (‖D.θ x‖ ≤ D.patch) := by
  simp only [Drum.norm_rel, max_le_iff] at hx
  exact hx.mono fun i => i.2

theorem high (hx : Ev (‖D.rel x‖ ≤ D.patch)) (b : ℝ) :
    Ev (b * D.ρ x ≤ D.hi (D.θ x)) := by
  evt [h.base_bar (theta hx), h.upper (b+1), h.weights] with m i w
  exact w.mul_le_barrier m (by price only [i])

/-! ## Slack, cavity, and soundness -/

theorem approx (hx : Ev (x ∈ tube 1)) :
    Ev (D.r x + d/2 ≤ A.base x-0.25 ∧ A.base x-0.25 ≤ D.r x+2*d) := by
  have e : Ev (|D.r x - (A.base x - 0.25 - d)| < d/2) := by
    dominance only [(h.error hx).val, h.level, h.dtiny]
  evt [e]
  price only [e]

theorem slack (hx : Ev (x ∈ D.full)) (hp : Ev (‖D.rel x‖ ≤ D.patch)) :
    ∃ C > (0:ℝ), Ev (D.v x ≤ C * (D.ρ x + d)) := by
  obtain ⟨k, u, p, _, l, r, i⟩ := h.crack (h.patch_cv hp)
  have n := h.rho (x := x)
  have m : ordinary.Dom (u + 2*d/k) (D.ρ x + d) := by dominance only [n, h.level, l, r]
  obtain ⟨C, c⟩ := m
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  evt [hx, n, p, c, h.level, i, h.approx (hx.mono fun a => a.1)] with hx n p c d0 i a
  simp only [Real.norm_eq_abs, abs_of_pos (add_pos_of_nonneg_of_pos n d0)] at c
  calc
    _ ≤ u + 2*d/k := sub_le_iff_le_add'.mp ((le_div_iff₀ p).mpr (by price only [i, hx.2, a.2]))
    _ ≤ _ := (le_abs_self _).trans (c.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))

/-- Full and on or above upper graph ⇒ vertical & ρ both of order d or smaller. -/
theorem cavity (hx : Ev (x ∈ D.full)) (hp : Ev (‖D.rel x‖ ≤ D.patch))
    (hv : Ev (D.hi (D.θ x) ≤ D.v x)) :
    ordinary.Dom (D.v x) d ∧ ordinary.Dom (D.ρ x) d := by
  obtain ⟨C, p, c⟩ := h.slack hx hp
  have m : Ev (|D.v x| ≤ 2*C*d ∧ D.ρ x ≤ d) := by
    evt [h.rho (x := x), c, h.high hp (2*C), hv] with n c i v
    price only [i, v, c, p, n]
  exact ⟨by dominance only [m.mono fun z => z.1],
    by dominance only [h.rho (x := x), m.mono fun z => z.2]⟩

theorem edge (hx : Ev (x ∈ D.full)) (hp : Ev (‖D.rel x‖ ∈ Icc (D.patch/2) D.patch)) :
    Ev (D.v x < D.hi (D.θ x)) := by
  by_contra r
  obtain ⟨v, w⟩ := h.cavity hx (hp.mono fun i => i.2) ((Ev.not_iff.mpr r).mono fun i => not_lt.mp i)
  obtain ⟨_, i, p, t⟩ := ((h.squeeze v w).2.and (hp.and h.patch)).exists
  price only [t, i, p.1]

theorem room (hx : Ev (x ∈ D.cove (20*D.tail))) :
    Ev (‖D.rel x‖ < D.patch/4 ∧ D.r x < 0) := by
  have r : ¬ordinary.Dom d (D.ρ x) := by
    dominance only [hx.mono fun i => i.1, h.rho (x := x), h.dtiny, h.level, h.square]
  have v : ¬ordinary.Dom d (D.v x) := by
    have m : ordinary.Dom d D.patch := by
      obtain ⟨_, p, e⟩ := h.thin
      dominance only [p, e]
    obtain ⟨_, w, p⟩ := h.gauge
    dominance only [hx.mono fun i => i.2, h.level, h.square, w, p, m]
  have p := (h.squeeze (x := x) (by dominance only [v]) (by dominance only [r])).2
  have c := h.patch_cv (x := x) (p.mono fun i => by price only [i, norm_nonneg (D.rel x)])
  obtain ⟨k, u, _, K, _, U, i⟩ := h.crack c
  have b : Ev (A.base x-0.25 < d/2) := by dominance only [i, r, v, K, U, h.level]
  evt [p, b, h.approx (h.axis c).1] with p b e
  exact ⟨p, by price only [b, e.1]⟩

theorem sound : Ev D.Sound := by
  have t : Ev (D.tail < 0.01) := by
    dominance only [h.square, h.dtiny, show (0:ℝ)<0.01 by norm_num]
  have b : Ev (D.full ⊆ tube 0.4) := Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.bounded
  have k : Ev (0 < D.b.κ) := h.rate.mono fun e => e.symm ▸ A.winds.rates.pos
  have u : Ev (1 < D.upper) := (h.upper 2).mono fun i => by price
  have make := Ev.all (fun [Cur] => @Drum.Sound.mk D)
  simp only [Ev.imp_iff] at make
  have reg : Ev (COn 1 D.r (tube 1)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun p => (h.derr p).1
  exact make h.center k h.weights u h.lower h.patch (h.small.ev (gt_mem_nhds (by norm_num)))
    h.tail t reg b (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.vertical)
    (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr (h.edge hx))
    (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.squat)
    (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.room)

/-! ## Enclosure -/

omit h in
theorem sign {y : ℋ (X 4)} (hy : Ev (gap (T.H .inner) y ≤ 0)) :
    Ev (T.orbit.psi y ∈ tube 1 ∧ A.base (T.orbit.psi y) ≤ 0.25) := by
  evt [hy, A.mild.ev, A.cert] with hy t f
  have e : T.orbit.phi (T.orbit.psi y) = y := t.charted.right y
  have ht : y ∈ tube 1 := (inside_small t hy).le.trans (by norm_num)
  rw [← t.phi_tube, e, base, e]
  exact ⟨ht, le_of_not_gt ((f.gt trivial ht).not.mpr (not_lt.mpr hy))⟩

theorem patch_sign (hp : Ev (‖D.rel x‖ < D.patch)) (hb : Ev (A.base x ≤ 0.25)) :
    Ev (D.v x ≤ D.hi (D.θ x) ∧ (x ∈ D.punct → D.v x < D.hi (D.θ x))) := by
  have s := hp.mono fun i => i.le
  obtain ⟨k, u, p, _, _, ⟨C, c⟩, i⟩ := h.crack (h.patch_cv s)
  evt [h.sound, h.high s (C+1), hb, i, p, c] with f g b i p c
  have r := f.ρ_nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg r] at c
  have v := calc
    D.v x ≤ u := le_of_mul_le_mul_left (by price only [i, b]) p
    _ ≤ _ := (le_abs_self _).trans c
  have le : D.v x ≤ D.hi (D.θ x) := by price only [v, g, r]
  refine ⟨le, fun n => le.lt_of_ne (fun e => ?_)⟩
  price only [v, g, e, f.ρ_hit n e]

theorem inside : Ev (∀ y, gap (T.H .inner) y ≤ 0 →
    T.orbit.psi y ∈ D.wedge ∧ (T.orbit.psi y ∈ D.punct → T.orbit.psi y ∈ interior D.wedge)) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro y hy
  let x : ℋ (X 4) := T.orbit.psi y
  have i := sign (A := A) hy
  have z : Ev (‖D.rel x‖ < D.patch → D.v x ≤ D.hi (D.θ x) ∧
      (x ∈ D.punct → D.v x < D.hi (D.θ x))) :=
    Ev.imp_iff.mpr fun u => h.patch_sign u (i.mono fun p => p.2)
  evt [h.sound, i, z, h.approx (i.mono fun p => p.1), h.level] with s i z a p
  have r : D.r (T.orbit.psi y) < 0 := by price only [p, a.1, i.2]
  exact ⟨⟨⟨i.1, r.le⟩, fun u => (z u).1⟩, fun n => s.mem_interior_wedge
    (s.mem_interior_full ⟨i.1, r.le⟩ r) (fun u => (z u).2 n)⟩

end Flame

/-! ## Outflow -/

theorem future_dom {m : ℋ (Mat 4)} {a : Mat 4} (hm : Cv m a) (ha : Temporal a)
    {v : ℋ (X 4)} (ht : Ev (v 0 = 1)) (hv : Ev (Future m dtCov v)) :
    ordinary.Dom v 1 := by
  obtain ⟨C, _, b⟩ := Oriented.norm_le ha
  refine ⟨C, ?_⟩
  evt [ht, hv, (hm.prodMk_nhds tendsto_const_nhds).eventually b] with ht hv i
  simpa [dtCov_dot, ht] using i _ hv

theorem base_speed {v : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) (hb : Ev (0 ≤ A.base x - 0.25))
    (ht : Ev (v 0 = 1)) (hv : Ev (Future (T.orbit.aligned x) dtCov v)) :
    Ev (A.q * (A.base x-0.25) ≤ fderiv ℝ A.base x v) := by
  evt [A.mild.ev, A.cert, hx, hb, ht, hv] with w f hx hb ht hv
  have t := w.phi_tube.mpr hx
  have ca : Ray.ChartAt 2 T.orbit.phi x := w.charted.chart _
  have dp := ca.reg.diff (by decide)
  change _ ≤ fderiv ℝ (A.f ∘ T.orbit.phi) x v
  rw [fderiv_comp x ((f.reg _ trivial t).diff le_rfl) dp, ContinuousLinearMap.comp_apply]
  rw [← jac_mv]
  have i : (jac T.orbit.phi x).mv v 0 = 1 := by
    change (jac T.orbit.phi x) 0 ⬝ᵥ v = 1
    rw [ca.jac_time, dtCov_dot, ht]
  have m : Future (T.G .inner (T.orbit.phi x)) dtCov ((jac T.orbit.phi x).mv v) :=
    ⟨by rw [← Mat.pull_bil]; exact hv.1, by rw [dtCov_dot, i]; exact zero_le_one⟩
  simpa [Side.sign, base] using f.speed _ trivial t ((f.ge trivial t).mp (sub_nonneg.mp hb)) _ i m

/-- Radial derivative lower bound through perturbation.
r is a positive target size, a the comparison size. -/
theorem erosion {r a : ℋ ℝ} {L M : ℋ (X 4 →L[ℝ] ℝ)}
    {q : ℝ} (pq : 0 < q) (pr : Ev (0 < r)) (b : Ev (r/2 ≤ a))
    (e : ¬ordinary.Dom r ‖L - M‖)
    {v : ℋ (X 4)} (vsmall : ordinary.Dom v 1)
    (speed : Ev (0 ≤ a) → Ev (q*a ≤ M v)) :
    Ev (q*r/4 ≤ L v) := by
  have h := speed ((pr.and b).mono fun z => (half_pos z.1).le.trans z.2)
  have d : Ev (-((L-M) v) ≤ q*r/4) := by
    dominance! only [e, pr, pq, (Dom.of_norm (x := L-M) Dom.refl).eval vsmall]
  evt [b, h, d]
  rw [sub_apply] at d
  price only [mul_le_mul_of_nonneg_left b pq.le, h, d]

namespace Flame
variable (h : A.Flame D d)
include h

theorem speed (hx : Ev (x ∈ tube 1)) (hr : Ev (D.r x = 0)) {v : ℋ (X 4)}
    (ht : Ev (v 0 = 1)) (hv : Ev (Future (T.orbit.aligned x) dtCov v)) :
    Ev (A.q*d/4 ≤ fderiv ℝ D.r x v) := by
  have b : Ev (d/2 ≤ A.base x - 0.25) := by
    evt [h.approx hx, hr] with i r
    simpa [r] using i.1
  obtain ⟨y, t, c⟩ := A.uniform.point hx
  have l := future_dom c.val (A.winds.aligned_temporal _ t).temporal ht hv
  refine erosion A.cert₀.pos h.level b ?_ l (fun i => base_speed hx i ht hv)
  dominance only [(h.derr hx).2, h.dtiny, h.level]

theorem supply (G : Gauge) :
    Drum.Supply G c D (T.orbit.aligned x) x := by
  intro s _
  refine Drum.tube_stock h.sound s ?_ ?_
  · evt [A.mild.same, A.mild.ev, h.rate] with i t b
    rw [b, ← i]
    exact t.skew_zero _
  · intro z hz
    have m : Ev (z ∈ tube 1) := hz.mono fun a => (show rad z ≤ 0.4 from a).trans (by norm_num)
    obtain ⟨_, _, j⟩ := A.uniform.point m
    have k : ↑(c.N+1) ≤ (8*c.N : ℕ∞) := by norm_cast; have := A.winds.rates.many; omega
    exact (j.lower k).sym.of_ordinary

theorem guard (hx : Ev (x ∈ tube 1)) :
    Ev (D.GuardsAt (A.q*d/4) (T.orbit.aligned x) x) := by
  have t : Ev (Temporal (T.orbit.aligned x)) := by
    evt [hx, A.mild.ev] with hx v; exact (v.aligned_temporal _ hx).temporal
  have make := Ev.all (fun [Cur] => @Drum.GuardsAt.mk D (A.q*d/4) (T.orbit.aligned x) x)
  simp only [Ev.imp_iff] at make
  refine make t (fun r => Ev.forall_iff.mpr fun _ =>
    Ev.imp_iff.mpr fun v => Ev.imp_iff.mpr (h.speed hx r v)) ?_
  unfold Drum.GraphGuard
  refine Ev.imp_iff.mpr fun p => ?_
  obtain ⟨G, w, a⟩ := h.gauge
  obtain ⟨y, b, c⟩ := A.uniform.point hx
  have m : Cv (temporalSize (T.orbit.aligned x)) (temporalSize (S.orbit.aligned y)) :=
    (A.winds.aligned_temporal _ b).temporal.temporalSize_cont.tendsto.comp c.val
  have g := Drum.graphGuard_local h.sound h.rate A.winds.rates w
    (by dominance only [a, p]) t m.dom (h.supply G)
  have pos : 0 < Drum.gapRate S.v := eventually_const.mp
    ((h.rate.and h.sound).mono fun ⟨e, s⟩ => e ▸ s.gapRate_pos)
  have i : Ev (A.q*d/4 ≤ Drum.gapRate S.v) := by dominance only [h.dtiny, pos]
  evt [h.sound, g, i, p] with s g i p
  exact g.weaken s i p

end Flame
end Stove

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
