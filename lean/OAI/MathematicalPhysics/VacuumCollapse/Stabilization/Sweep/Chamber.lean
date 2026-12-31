module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Routing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Wave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.FlatJet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Assembly of periodic chamber packets

Cut off and periodize raw WKB beams; show they yield the required
packets in the chamber. In particular:

* They are weakly tiny by `Pulsed.faint` (nonstationary phase).
* They realize the prescribed local expressions (`packet`).
* They solve the required approximate equations (`prepare`).

The periodic chamber waves need not be accurate solutions at the very
entrance; we cut them off smoothly there. Matching to a global wave
will take place in a collar a little later than this initial taper.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter
open SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Beam
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "P4" => V 4

section
/-!
## Cutoffs for the beams

We cut spatially using the imaginary phase, and temporally using gates
and the physical time. Both choices help achieve exact matching.
-/

open Real (smoothTransition exp)

def cap (u : ℝ) := smoothTransition (2 - u) * smoothTransition (2 + u)

theorem cap_one {u : ℝ} (h : |u| ≤ 1) : cap u = 1 := by
  rw [abs_le] at h
  rw [cap, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem cap_zero {u : ℝ} (h : 2 ≤ |u|) : cap u = 0 := by
  rcases le_abs.mp h with p | p
  · rw [cap, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [cap, Real.smoothTransition.zero_of_nonpos (show 2 + u ≤ 0 by linarith), mul_zero]

theorem cap_cd : ContDiff ℝ ∞ cap :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

def screen (r : ℝ) (z : ℂ) := cap (z.im / r ^ (0.8 : ℝ))

def taper (T q : ℝ) := cap (q / exp T)

def enter (l : Lane) (t : ℝ) :=
  smoothTransition ((t - l.gate₁) / (l.gate₂ - l.gate₁))

section
variable {r T q t : ℝ} {z : ℂ} {l : Lane}

theorem screen_on (hr : 0 < r) (h : |z.im| ≤ r ^ (0.8 : ℝ)) : screen r z = 1 := by
  apply cap_one
  rwa [abs_div, abs_of_pos (Real.rpow_pos_of_pos hr _), div_le_one (by positivity)]

theorem screen_off (hr : 0 < r) (h : 2 * r ^ (0.8 : ℝ) ≤ |z.im|) : screen r z = 0 := by
  apply cap_zero
  rwa [abs_div, abs_of_pos (Real.rpow_pos_of_pos hr _), le_div_iff₀ (by positivity)]

theorem taper_on (h : |q| ≤ exp T) : taper T q = 1 := by
  apply cap_one
  rwa [abs_div, Real.abs_exp, div_le_one (by positivity)]

theorem taper_off (h : 2 * exp T ≤ |q|) : taper T q = 0 := by
  apply cap_zero
  rwa [abs_div, Real.abs_exp, le_div_iff₀ (by positivity)]

theorem enter_on (hg : l.gate₁ < l.gate₂) (h : l.gate₂ ≤ t) : enter l t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hg)).mpr
    (sub_le_sub_right h _))

theorem enter_off (hg : l.gate₁ < l.gate₂) (h : t ≤ l.gate₁) : enter l t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (sub_pos.mpr hg).le)

end

section
variable {β : Budget}

private theorem step_jet {f : ℝ → ℝ} {a b c d : ℝ} (cd' : ContDiff ℝ ∞ f)
    (hc : ∀ t < a, f t = c) (hd : ∀ t, b < t → f t = d) (t : Hy ℝ) :
    AllJetAt β 1 f t := by
  by_cases ha : Ev (t < a)
  · exact (AllJetAt.const (c := c) (by ugrow [])).congr (ha.mono fun h =>
      (eventually_lt_nhds h).mono (fun s => hc s))
  by_cases hb : Ev (b < t)
  · exact (AllJetAt.const (c := d) (by ugrow [])).congr (hb.mono fun h =>
      (eventually_gt_nhds h).mono (fun s => hd s))
  exact .of_compact isCompact_Icc (fun _ _ => cd'.contDiffAt)
    (((ev_not.mpr ha).mono not_lt.mp).and ((ev_not.mpr hb).mono not_lt.mp))

theorem cap_jet (t : Hy ℝ) : AllJetAt β 1 cap t :=
  step_jet (a := -2) (b := 2) cap_cd
    (fun _ h => cap_zero (le_abs.mpr (.inr (by linarith))))
    (fun _ h => cap_zero (h.le.trans (le_abs_self _))) t

theorem ratio_jet {u : Hy (P4 → ℝ)} {x : Hy P4} {a : Hy ℝ}
    (h : AllJetAt β 1 u x) (ha : a⁻¹ ≲[β] 1) :
    AllJetAt β 1 (fun y => u y / a) x := by
  simpa only [div_eq_inv_mul, one_mul, smul_eq_mul] using h.const_smul ha

end

variable [Zoom] [Zoom.Early] {x : Hy P4} {φ : Hy (P4 → ℂ)} {u : Hy (P4 → ℝ)}

theorem screen_jet (h : AllJetAt subp 1 φ x) :
    AllJetAt poly 1 (fun y => screen r (φ y)) x :=
  (ratio_jet ((h.map Complex.imCLM).mono_budget subp_poly)
    (by ugrow [Fixed.polynomial, r_pos])).comp_left (cap_jet _)

theorem taper_exp_jet (h : AllJetAt subp 1 u x) :
    AllJetAt subp 1 (fun y => taper T (exp (u y))) x := by
  simp_rw [taper, ← Real.exp_sub]
  have g : AllJetAt subp 1 (fun y => u y - T) x := h.sub (.const (by ugrow [T_tick]))
  apply g.comp_left (g := fun v => cap (exp v))
  refine step_jet (a := 0) (b := 1) (c := 1) (d := 0) (cap_cd.comp (contDiff_id.exp)) ?_ ?_ _
  · exact fun t ht => cap_one (by simpa using Real.exp_le_one_iff.mpr ht.le)
  · exact fun t ht => cap_zero (by rw [Real.abs_exp, id_eq]; linarith [Real.add_one_le_exp t])

theorem enter_jet {l : Hy Lane} (hl : Timing l) (h : AllJetAt subp 1 u x) :
    AllJetAt subp 1 (fun y => enter l (u y)) x := by
  have ht := hl.time_bound (t := l.gate₁) (hl.times.mono fun ⟨a, b, c, d, e, f, g⟩ =>
    ⟨a, by order⟩)
  exact (ratio_jet (h.sub (.const (by ugrow [ht]))) (by ugrow [hl.gap])).comp_left
    (step_jet Real.smoothTransition.contDiff
      (fun _ h => Real.smoothTransition.zero_of_nonpos h.le)
      (fun _ h => Real.smoothTransition.one_of_one_le h.le) _)

theorem screen_germ (h : Ev (|(φ x).im| < r ^ (0.8 : ℝ)))
    (hc : Ev (ContinuousAt φ x)) :
    Ev (∀ᶠ y in 𝓝 x, screen r (φ y) = 1) := by
  filter_upwards [h, hc, r_pos] with i h hc hp
  exact ((Complex.continuous_im.continuousAt.comp hc).abs.eventually
    (gt_mem_nhds h)).mono fun _ h => screen_on hp h.le

theorem screen_dark (h : ¬ Ev (|(φ x).im| < r ^ (0.8 : ℝ))) :
    r ≺[subp] (φ x).im := by
  ugrow [(ev_not.mpr h).mono not_lt.mp, pitch]

omit [Zoom] [Zoom.Early] in
theorem over_closed {E : Type*} [NormedAddCommGroup E] {K U : Set P4} {f : P4 → E}
    (hc : IsClosed K) (hsub : K ⊆ U) (hn : ∀ x, f x ≠ 0 → x ∈ K) :
    Over U f := fun _ hx =>
  (hc.isOpen_compl.eventually_mem (mt (@hsub _) hx)).mono fun _ hy =>
    not_ne_iff.mp (mt (hn _) hy)

end

section
/-!
## Arranging the pulse

In the expanding chart, form the cut wave on a single lifted tube.
It has the right amplitude estimates for nonstationary phase,
sharp derivative bounds, and negligible tails. There's a dichotomy in
the portion past the second gate: where screen or end taper can be
active the beam is negligible, and otherwise it is literally the
uncut beam. The latter case includes the protocol ball.
-/

open Real (exp)

def window (T : ℝ) (l : Lane) (x : P4) :=
  enter l (x 0) * taper T (exp (x 0))

open Classical in
def load (r T : ℝ) (l : Lane) (φ : P4 → ℂ) (A : CField) : CField :=
  fun x => if x ∈ l.tube r then
    screen r (φ x) • window T l x • A x
  else 0

def pulse (r T : ℝ) (l : Lane) (φ : P4 → ℂ) (A : CField) : CField :=
  wave r φ (load r T l φ A)

variable [Zoom] [Zoom.Early]
variable {p : Hy ℕ} {g : Hy Fabric} {B : Hy BackgroundE} {avoid : Hy (Set P4)}
  {l : Hy Lane} {d : Hy BeamPath} {x y : Hy P4} {t : Hy ℝ}

theorem Track.boxed {P : Hy ℝ} (h : Track p g B avoid l d)
    (size : P ≐[mac] 1) : Boxed P (l.tube r) where
  size := by ugrow [size, mac_subp]
  box := ⟨0, fun _ hx => by
    simp only [sp_zero, Pi.zero_apply, sub_zero]
    exact ⟨(h.tube_hall hx).mono fun e => depth_norm e.le,
      h.base.time_bound (hx.mono And.left)⟩⟩

structure Traced (B : Hy BackgroundE) (P : Hy ℝ) (l : Hy Lane) (φ : Hy (P4 → ℂ))
    (A : Hy CField) : Prop where
  base : Base B l
  box : Boxed P (l.tube r)
  phase : Beam.Phase B l φ
  amplitude : Decays l A

variable {P : Hy ℝ} {φ : Hy (P4 → ℂ)} {A : Hy CField}

def ClearAt (φ : Hy (P4 → ℂ)) (x : Hy P4) : Prop :=
  Ev (|(φ x).im| < r ^ (0.8 : ℝ)) ∧ Ev (x 0 < T)

namespace Traced

variable (h : Traced B P l φ A)
include h

omit [Zoom.Early] in
theorem im_pos (hx : Ev (x ∈ l.tube r)) : Ev (0 ≤ (φ x).im) :=
  (h.phase.pos.and hx).mono fun e => e.1 _ e.2

omit [Zoom.Early] in
theorem cont (hx : Ev (x ∈ l.tube r)) : Ev (ContinuousAt φ x) :=
  (h.phase.slow hx 0).cd.mono ContDiffAt.continuousAt

theorem nonstat (hx : Ev (x ∈ l.tube r)) :
    1 ≲[subp] ‖fderiv ℝ φ x‖ := by
  refine (h.phase.space h.base hx).2.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
  intro
  exact (norm_sp_le _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_re_le_norm (pd i φ x)).trans (norm_pd_le ..))

theorem im_upper (hx : Ev (x ∈ l.tube r)) :
    (φ x).im ≲[subp] dist x (ctr l x) ^ 2 := by
  let f : Hy (P4 → ℝ) := fun y => (φ y).im
  simp only [dist_eq_norm]
  refine Budget.Bound.trans (.of_le (h.im_pos hx) ?_)
    (square_segment (x := ctr l x) (y := x) (f := f)
      fun z hz => ((h.phase.slow ?_).map Complex.imCLM) 2)
  · filter_upwards [hx, h.base.center, h.base.isOpen, h.phase.pos, h.phase.ray]
      with i hx hc op pos ray
    have e : f (ctr l x) = 0 := congrArg Complex.im (ray _ hx.1).1
    have m : IsLocalMin f (ctr l x) := by
      filter_upwards [op.mem_nhds (hc _ hx.1)] with y hy
      exact e.le.trans (pos _ hy)
    rw [m.fderiv_eq_zero, e, sub_zero, zero_apply, sub_zero]
    exact le_abs_self _
  · exact ((h.base.segment_mem.and hx).and hz).mono fun e => (e.1.1 x e.1.2 z e.2).1

theorem narrow (hx : Ev (x ∈ l.tube r)) (hv : Ev (screen r (φ x) ≠ 0)) :
    Ev (dist x (ctr l x) ≤ r ^ (0.38 : ℝ)) := by
  have g : Ev (|(φ x).im| < 2 * r ^ (0.8 : ℝ)) :=
    (hv.and r_pos).mono fun e => lt_of_not_ge fun ge => e.1 (screen_off e.2 ge)
  unfold ctr
  ugrow [g, h.phase.lower hx, pitch]

end Traced

omit [Zoom] [Zoom.Early] in
theorem taper_limit {T : ℝ} (ht : 1 < T) : 2 * exp T < exp (2 * T) := by
  rw [two_mul T, Real.exp_add]
  exact mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp T]) (Real.exp_pos _)

namespace Traced

variable (h : Traced B P l φ A)
include h

theorem over : Ev (Over (l.tube r) (load r T l φ A)) := by
  have narr : Ev (∀ x ∈ l.tube r, screen r (φ x) ≠ 0 →
      dist x (ctr l x) ≤ r ^ (0.38 : ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr (h.narrow hx)
  have w : Ev (r ^ (0.38 : ℝ) < r ^ (0.36 : ℝ)) := by ugrow [pitch]
  have t : Ev (1 < T) := by ugrow [T_tick]
  filter_upwards [narr, w, t, h.base.times, h.base.ray] with i narr w t times ray
  have incl : Icc l.gate₁ (2 * T) ⊆ l.interval :=
    Icc_subset_Ioo times.1 times.2.2.2.2.2.2
  apply over_closed (K := {x | x 0 ∈ Icc l.gate₁ (2 * T) ∧ dist x (ctr l x) ≤ r ^ (0.38 : ℝ)})
  · exact (isClosed_Icc.preimage (continuous_apply 0)).isClosed_le
      (fun x hx => ContinuousAt.continuousWithinAt (continuousAt_id.dist
        ((ray _ (incl hx)).pos.continuousAt.comp (f := fun y : P4 => y 0)
          (continuous_apply 0).continuousAt))) continuousOn_const
  · exact fun _ h => ⟨incl h.1, h.2.trans_lt w⟩
  · intro x hx
    rw [load] at hx
    split at hx
    case isFalse => exact (hx rfl).elim
    rename_i hm
    refine ⟨⟨?_, ?_⟩, narr x hm (fun e => hx (by rw [e, zero_smul]))⟩
    · by_contra! ht
      exact hx (by simp [window, enter_off times.2.1 ht.le])
    · by_contra! ht
      have ge : 2 * exp T ≤ |exp (x 0)| := by
        rw [Real.abs_exp]; exact ((taper_limit t).trans (Real.exp_lt_exp.mpr ht)).le
      exact hx (by simp [window, taper_off ge])

omit [Zoom.Early] in
theorem exposed (hx : Ev (x ∈ l.tube r)) :
    Ev (load r T l φ A =ᶠ[𝓝 x] fun y => screen r (φ y) • window T l y • A y) := by
  filter_upwards [hx, h.base.isOpen] with i hx op
  filter_upwards [op.mem_nhds hx] with y hy
  rw [load, ite_eq_left hy]

theorem windowed (hx : Ev (x ∈ l.tube r)) :
    AllJetAt subp (decay (x 0)) (fun y => window T l y • A y) x := by
  have t := (AllJetAt.id (h.base.tube_bound hx)).apply 0
  exact (((enter_jet h.base.toTiming t).mul (taper_exp_jet t)).smul
    (h.amplitude hx)).mono (by ugrow [])

theorem load_decay (hx : Ev (x ∈ l.tube r)) :
    AllJetAt poly (decay (x 0)) (load r T l φ A) x :=
  ((((screen_jet (h.phase.slow hx)).smul ((h.windowed hx).mono_budget subp_poly)).mono
    (by ugrow [])).congr (h.exposed hx))

theorem load_poly (hx : Ev (x ∈ l.tube r)) :
    AllJetAt poly 1 (load r T l φ A) x :=
  (h.load_decay hx).mono (by ugrow [h.base.decay_bound (hx.mono And.left), subp_poly])

theorem no_screen (hx : Ev (x ∈ l.tube r))
    (hi : Ev (|(φ x).im| < r ^ (0.8 : ℝ))) :
    Ev (load r T l φ A =ᶠ[𝓝 x] fun y => window T l y • A y) := by
  filter_upwards [h.exposed hx, screen_germ hi (h.cont hx)] with i e s
  filter_upwards [e, s] with y e s
  rw [e, s, one_smul]

theorem pulsed : Pulsed P (l.tube r) φ 1 (load r T l φ A) where
  box := h.box
  over := h.over
  slow hx := h.phase.slow hx
  nonstat := h.nonstat
  amp {x} hx := by
    by_cases hi : Ev (|(φ x).im| < r ^ (0.8 : ℝ))
    · exact amp_slow (h.im_pos hx)
        (((h.windowed hx).mono (h.base.decay_bound (hx.mono And.left))).congr
          (h.no_screen hx hi))
    · exact amp_fast (h.im_pos hx) (screen_dark hi) (h.load_poly hx)

theorem span : Ev (Over (l.tube r) (pulse r T l φ A)) := h.pulsed.span

theorem quiet (hx : Ev (x ∈ l.tube r)) (dark : ¬ ClearAt φ x) :
    NullJet (pulse r T l φ A) x := by
  by_cases ht : Ev (x 0 < T)
  · exact wave_tiny (h.phase.slow hx) (h.load_poly hx) (h.im_pos hx)
      (screen_dark (fun hi => dark ⟨hi, ht⟩))
  · refine .of_poly (wave_poly (h.phase.slow hx) (h.load_decay hx)) ?_
    have d : decay (x 0) ≺[poly] 1 :=
      Fixed.all_powers.mpr (decay_tail ((ev_not.mpr ht).mono not_lt.mp))
    ugrow [d, tone_small (h.im_pos hx), subp_poly]

theorem faint : Faint P (Ground.curry (wrap P (pulse r T l φ A))) :=
  h.pulsed.faint (.refl _)

theorem off_core (hx : Ev (x ∉ centerCore l r)) :
    NullJet (pulse r T l φ A) x := by
  by_cases hm : Ev (x ∈ l.tube r)
  · have d : Ev (r ^ (0.498 : ℝ) ≤ dist x (l.z (x 0))) :=
      (hm.and hx).mono fun e => le_of_not_gt fun lt => e.2 ⟨e.1, lt⟩
    exact wave_tiny (h.phase.slow hm) (h.load_poly hm) (h.im_pos hm)
      (by ugrow [pitch, h.phase.lower hm, d])
  · exact .of_zero ((h.span.and (ev_not.mpr hm)).mono fun e => e.1 _ e.2)

theorem exact_on (hx : Ev (x ∈ l.tube r)) (hg : Ev (l.gate₂ < x 0))
    (clear : ClearAt φ x) :
    Ev (pulse r T l φ A =ᶠ[𝓝 x] osc r φ A) := by
  filter_upwards [h.no_screen hx clear.1, hg, clear.2, h.base.order] with i e g t ord
  have near : ∀ᶠ y : P4 in 𝓝 x, y 0 ∈ Ioo l.gate₂ T :=
    (continuous_apply _).continuousAt (Ioo_mem_nhds g t)
  filter_upwards [e, near] with y e m
  rw [pulse, wave, e, window, enter_on ord.2.1 m.1.le, taper_on (by simpa using m.2.le)]
  simp only [one_mul, one_smul]
  rfl

theorem clear_near (hx : Ev (x ∈ l.tube r)) (ht : Ev (x 0 < T))
    (hd : Ev (dist x (ctr l x) < r ^ (0.44 : ℝ))) : ClearAt φ x :=
  ⟨by ugrow [pitch, h.im_upper hx, hd, dpos x (ctr l x)], ht⟩

end Traced

def twice {ι : Type} [Fintype ι] : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  (2 : ℝ) • Gaussian.realPart

def sound (r T : ℝ) (l : Lane) (φ : P4 → ℂ) (A : CField) : P4 → G :=
  fun x => twice (pulse r T l φ A x)

def play (r T P : ℝ) (l : Lane) (φ : P4 → ℂ) (A : CField) : Ground G :=
  Ground.curry (wrap P (sound r T l φ A))

namespace Traced

variable (h : Traced B P l φ A)
include h

theorem supported : Ev (Over (l.tube r) (sound r T l φ A)) :=
  h.span.mono fun e => e.push _ (fun _ => map_zero twice)

theorem sound_jet (x : Hy P4) (n : ℕ) :
    JetAt subp n (r⁻¹ ^ n) (sound r T l φ A) x :=
  ((h.pulsed.jet x n).map twice).mono (by ugrow [])

theorem cd (n : ℕ) : Ev (ContDiff ℝ n (sound r T l φ A)) :=
  (ev_forall.mpr fun x => (h.sound_jet x n).cd).mono contDiff_iff_contDiffAt.mpr

theorem weak : Faint P (play r T P l φ A) := by
  refine (h.faint.map twice).congr ?_
  exact (h.box.can.and h.span).mono fun e => congrArg Ground.curry (e.1.map e.2 twice).symm

theorem silent (hx : Ev (x ∈ l.tube r)) (dark : ¬ ClearAt φ x) :
    NullJet (sound r T l φ A) x :=
  (h.quiet hx dark).map twice

theorem loud (hx : Ev (x ∈ l.tube r)) (hg : Ev (l.gate₂ < x 0)) (clear : ClearAt φ x) :
    Ev (sound r T l φ A =ᶠ[𝓝 x] fun y => twice (osc r φ A y)) :=
  (h.exact_on hx hg clear).mono fun e => e.fun_comp twice

end Traced

theorem Track.early_same (h : Track p g B avoid l d) (P : Hy ℝ)
    {A' : Hy CField} (eq : Ev (∀ x ∈ l.tube r, x 0 < l.pass → A' x = A x)) :
    Ev (∀ t z, torRadF z < 0.130 → play r T P l φ A' t z = play r T P l φ A t z) := by
  have early : Ev (∀ x ∈ l.tube r, torRadF (sp x) < 0.130 → x 0 < l.pass) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr fun hr =>
      h.before hx ((hr.and (h.tor hx)).mono fun e => e.2.ge.trans_lt e.1)
  filter_upwards [early, eq] with i early eq t z hz
  rw [play, play, Ground.curry, Ground.curry, wrap, wrap]
  refine tsum_congr fun k => ?_
  unfold sound pulse wave load
  split
  · rename_i hx
    rw [eq _ hx (early _ hx (by rwa [tor_add, sp_tx]))]
  · rfl

variable {m : ℕ} {a : Hy (Plan m)} {i i' : Fin 4} {j j' : Fin m}

namespace Layout

variable (h : Layout a)
include h

theorem traced (hp : Beam.Phase a.B (a.lane i j) φ) (ha : Decays (a.lane i j) A) :
    Traced a.B a.P (a.lane i j) φ A :=
  ⟨(h.track i j).base, (h.track i j).boxed h.time, hp, ha⟩

theorem packet (v : Traced a.B a.P (a.lane i j) φ A) :
    Packet a.P (build a r) i j φ A (play r T a.P (a.lane i j) φ A) where
  faint := v.weak
  slope k _ := by
    simp only [play, Ground.uncurry_curry]
    exact v.box.jet v.supported le_rfl fun _ => v.sound_jet _ k
  hard := by
    filter_upwards [v.box.can, v.supported] with o can supp x hx
    rw [play, Ground.uncurry_curry]
    exact can.quiet supp (fun k hk => hx ⟨k, hk⟩)
  core hx := by
    simp only [play, Ground.uncurry_curry]
    intro n k
    refine v.box.jet v.supported le_rfl fun j => ((v.off_core ?_).map twice) n k
    exact hx.mono fun hx hk => hx ⟨j, hk⟩
  match_ball := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hy := (h.inside_cross.and hx).mono fun e => e.1 i j x e.2
    have g := v.loud hy.left hy.right.left
      (v.clear_near hy.left hy.right.right.left hy.right.right.right.right)
    filter_upwards [g, v.supported, h.alone i j, hx] with o g supp alone hx
    rw [play, Ground.uncurry_curry, wrap_single]
    · exact g.eq_of_nhds
    · exact fun _ hk => (supp _ (fun h => hk (alone x hx _ h))).eq_of_nhds

end Layout

end

section
/-!
## Transfer of residual estimates

The operators here are local and periodic; only their coefficients on
the tube need any bounds. A `Relay` relates a complex demodulated
residual to its real, periodic counterpart, enabling residual estimates
to go through the cutoffs and periodization.
-/

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P4 → E} {P : ℝ} {U : Set P4}

theorem jet_smul (a : ℝ) (f : P4 → E) (x : P4) :
    j2 (a • f) x = a • j2 f x :=
  Prod.ext (Prod.ext rfl (funext fun _ => pd_const_smul ..))
    (funext fun i => funext fun j => pds_const_smul (l := [i, j]) a)

theorem jet_zero (x : P4) : j2 (0 : P4 → E) x = 0 := by
  simpa using jet_smul 0 (0 : P4 → E) x

theorem germ_jet {x : P4} {g : P4 → E} (e : f =ᶠ[𝓝 x] g) :
    j2 f =ᶠ[𝓝 x] j2 g :=
  e.eventually_nhds.mono fun _ => j2_congr

theorem Over.jet (h : Over U f) : Over U (j2 f) :=
  fun x hx => (germ_jet (h x hx)).trans (.of_forall jet_zero)

open ContinuousLinearMap (fst snd) in
open ContinuousLinearMap renaming proj → π' in
theorem wrap_jet (h : CanWrap P U) (hf : Over U f) (cd : ContDiff ℝ 2 f) :
    wrap P (j2 f) = j2 (wrap P f) := by
  have d := cd.differentiable (by decide)
  funext x
  have piece (L : Jet2 E →L[ℝ] E)
      (g : P4 → E) (defn : (fun y => L (j2 f y)) = g) :
      L (wrap P (j2 f) x) = wrap P g x :=
    congrFun ((h.map hf.jet L).symm.trans (congrArg _ defn)) x
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · exact piece ((fst ..).comp (fst ..)) _ rfl
  · exact (piece ((π' i).comp ((snd ..).comp (fst ..))) _ rfl).trans
      (congrFun (h.pd hf d i) x)
  · refine (piece ((π' j).comp ((π' i).comp (snd ℝ (Jet1 E) (Hess E))))
      (pd i (pd j f)) rfl).trans ?_
    rw [h.pd (hf.pd j) ((cd.pd j (m := 1) (by decide)).differentiable (by decide)), h.pd hf d j]
    rfl

variable [Zoom] {x : Hy P4}

theorem null_jet {f : Hy (P4 → E)} (h : NullJet f x) : NullJet (j2 f) x :=
  (h.prodMk (.pi fun i => h.pd i)).prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)

end

variable {I : Type}

theorem undo (r : ℝ) (φ : P4 → ℂ) (f : CF I) : osc r φ (osc r (-φ) f) = f := by
  funext x
  rw [osc, osc, smul_smul, ← Complex.exp_add, Pi.neg_apply, mul_neg, neg_div,
    add_neg_cancel, Complex.exp_zero, one_smul]

theorem osc_sub (r : ℝ) (φ : P4 → ℂ) (f g : CF I) (x : P4) :
    osc r φ (f - g) x = osc r φ f x - osc r φ g x := smul_sub ..

theorem osc_smul (r : ℝ) (φ : P4 → ℂ) (c : ℝ) (f : CF I) :
    osc r φ (c • f) = c • osc r φ f := by
  funext x; rw [Pi.smul_apply, osc, osc, Pi.smul_apply, smul_comm]

variable [Fintype I]

theorem twice_pack (x y : I → ℝ) : twice (packC (x, y)) = (2 : ℝ) • x := by
  ext; simp [twice]

abbrev Coeff (I : Type) [Fintype I] := P4 → Jet2 G →L[ℝ] (I → ℝ)

def test (D : Coeff I) (f : P4 → G) : P4 → I → ℝ :=
  fun x => D x (j2 f x)

theorem twice_test (D : Coeff I) (f : CField) (x : P4) :
    twice (complexify (test D) f x) = test D (fun y => twice (f y)) x := by
  rw [complexify, twice_pack, test, test, ← map_smul, ← jet_smul]
  rfl

variable [Zoom]

structure StandardCoeff (P : Hy ℝ) (l : Hy Lane) (D : Hy (Coeff I)) : Prop where
  per : Ev (∀ k x, D (vec P k + x) = D x)
  slow : Beam.OnTube l 1 D

structure Relay (P : Hy ℝ) (l : Hy Lane) (φ : Hy (P4 → ℂ)) (f : Hy (CF I))
    (u : Hy (P4 → I → ℝ)) : Prop where
  box : Boxed P (l.tube r)
  witness : ∃ v : Hy (P4 → I → ℝ),
    Ev (Over (l.tube r) v) ∧ Ev (u = wrap P v) ∧
    (∀ ⦃x : Hy P4⦄, Ev (x ∈ l.tube r) → ¬ ClearAt φ x → NullJet v x) ∧
    ∀ ⦃x : Hy P4⦄, Ev (x ∈ l.tube r) → Ev (l.gate₂ < x 0) → ClearAt φ x →
      Ev (v =ᶠ[𝓝 x] fun y => twice (osc r φ f y))

variable {l : Hy Lane} {x : Hy P4} {B : Hy BackgroundE}
variable {P : Hy ℝ} {φ : Hy (P4 → ℂ)} {A : Hy CField}
variable {f g : Hy (CF I)} {u v : Hy (P4 → I → ℝ)}

namespace Relay

theorem sub (h : Relay P l φ f u) (k : Relay P l φ g v) :
    Relay P l φ (f - g) (u - v) := by
  obtain ⟨w, o, e, d, c⟩ := h.witness
  obtain ⟨w', o', e', d', c'⟩ := k.witness
  refine ⟨h.box, w - w', (o.and o').mono (fun h => h.1.sub h.2), ?_,
    fun _ hx hd => (d hx hd).sub (d' hx hd), ?_⟩
  · filter_upwards [h.box.can, o, o', e, e'] with i can o o' e e'
    rw [can.sub o o', e, e']
  · intro x hx hg hi
    filter_upwards [c hx hg hi, c' hx hg hi] with i m m'
    simp only [osc_sub, map_sub]
    exact m.sub m'

theorem smul {a : Hy ℝ} (h : Relay P l φ f u) (ha : a ≲[subp] 1) :
    Relay P l φ (a • f) (a • u) := by
  obtain ⟨w, o, e, d, c⟩ := h.witness
  refine ⟨h.box, a • w, o.mono (fun h => h.push _ (fun _ => smul_zero a)), ?_,
    fun _ hx hd n => ((d hx hd n).const_smul ha).mono (by ugrow []), ?_⟩
  · filter_upwards [h.box.can, o, e] with i can o e
    rw [can.smul o, e]
  · intro x hx hg hi
    filter_upwards [c hx hg hi] with i m
    simp only [osc_smul, Pi.smul_apply, map_smul]
    exact m.fun_comp (a • ·)

end Relay

variable [Zoom.Early]

theorem Traced.relay {D : Hy (Coeff I)} (h : Traced B P l φ A) (hd : StandardCoeff P l D) :
    Relay P l φ (osc r (-φ) (complexify (test D) (osc r φ A)))
      (test D (play r T P l φ A).uncurry) := by
  refine ⟨h.box, test D (sound r T l φ A),
    h.supported.mono (fun o => o.jet.push _ (fun _ => map_zero _)), ?_, ?_, ?_⟩
  · filter_upwards [h.box.can, h.supported, hd.per, h.cd 2] with i can s per cd
    rw [play, Ground.uncurry_curry]
    unfold test
    rw [can.push s.jet _ per, wrap_jet can s]
    simpa using cd
  · intro x hx dark
    exact (null_jet (h.silent hx dark)).clm_applyPoly ((hd.slow hx).mono_budget subp_poly)
  · intro x hx hg clear
    filter_upwards [h.loud hx hg clear] with i m
    filter_upwards [germ_jet m] with y e
    rw [undo, twice_test, test, test, e]

theorem remod (h : NullJet f x) (hp : AllJetAt subp 1 φ x)
    (hi : Ev (0 ≤ (φ x).im)) : NullJet (osc r φ f) x :=
  h.bilinearPoly (.flip (.lsmul ℝ ℂ))
    ((tone_poly hp).mono (by ugrow [tone_small hi, subp_poly]))

theorem Relay.tiny {p : Hy ℕ} {g : Hy Fabric} {avoid : Hy (Set P4)} {d : Hy BeamPath}
    (h : Relay P l φ f u) (ht : Track p g B avoid l d) (hp : Beam.Phase B l φ)
    (null : ∀ ⦃x : Hy P4⦄, Ev (x ∈ l.tube r ∧ l.gate₂ < x 0) → NullJet f x)
    (hx : Ev (0.1275 ≤ torRadF (sp x))) : NullJet u x := by
  obtain ⟨w, o, e, dark, clear⟩ := h.witness
  refine NullJet.congr ?_ (e.mono fun e => e.eventuallyEq)
  intro n k
  refine h.box.jet o le_rfl fun i => ?_
  let y : Hy P4 := vec P i + x
  by_cases hm : Ev (y ∈ l.tube r)
  · have hg := ht.tube_gate hm (hx.mono fun hx => by simpa [y, tor_add])
    by_cases hc : ClearAt φ y
    · have pos := (hp.pos.and hm).mono fun e => e.1 _ e.2
      exact (((remod (null (hm.and hg)) (hp.slow hm) pos).map twice).congr
        (clear hm hg hc)) n k
    · exact dark hm hc n k
  · exact JetAt.zero.congr ((o.and (ev_not.mpr hm)).mono fun e => e.1 _ e.2)

end

section
/-!
## Periodic waves for a family of backgrounds

Using a common phase, make incident packets on the periodic chamber for
the unperturbed background and also for backgrounds that have drifted by
order one wavelength. Also make the matched, forced adjoint packets.
-/

def lcCoeff (L : P4 → LC SymIx ℝ) : Coeff SymIx :=
  fun x => LC.residL _ _ (L x)

def constraintCoeff (B : BackgroundE) : Coeff Ix :=
  fun x => (fderiv ℝ Reduced.C (B.jet x)).comp ((0 : Jet2 G →L[ℝ] _).prod (.fst ..))

theorem lc_test (L : Op) (v : Ground G) :
    test (lcCoeff L.uncurry) v.uncurry = (LC.run L v).uncurry := by
  funext x
  rw [test, ← Ground.uncurry_j2]
  rfl

theorem lc_test_curry (L : P4 → LC SymIx ℝ) (v : Ground G) :
    test (lcCoeff L) v.uncurry = (LC.run (Ground.curry L) v).uncurry := by
  rw [← lc_test, Ground.uncurry_curry]

theorem constraint_test (B : BackgroundE) :
    test (constraintCoeff B) = Reduced.dConstraint B.p B.u 0 := rfl

theorem lc_complexify (L : P4 → LC SymIx ℝ) :
    complexify (test (lcCoeff L)) = runC L := rfl

variable [Zoom]
variable {P : Hy ℝ} {φ : Hy (P4 → ℂ)} {A : Hy CField}
variable {l : Hy Lane}

theorem repeatable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (Ground E)}
    (h : Mild P u) : Ev (∀ k x, u.uncurry (vec P k + x) = u.uncurry x) :=
  (h.time.and h.space).mono fun e => periodic_vec e.1 e.2

theorem standard_lc {L : Hy Op} (h : Mild P L) :
    StandardCoeff P l (lcCoeff L.uncurry) where
  per := (repeatable h).mono fun e k x => congrArg (LC.residL _ _) (e k x)
  slow _ _ := (h.jet _).map (LC.residL _ _)

variable {m : ℕ} {a : Hy (Plan m)} {i i' : Fin 4} {j j' : Fin m}

namespace Layout

variable (h : Layout a)
include h

theorem repeats :
    Ev (∀ k x, a.B.p (vec a.P k + x) = a.B.p x ∧
      j2 a.B.u (vec a.P k + x) = j2 a.B.u x) := by
  filter_upwards [repeatable h.params, repeatable h.body.j2] with i hp hu
  simp only [Ground.uncurry_j2, Ground.uncurry_curry] at hp hu
  exact fun k x => ⟨hp k x, hu k x⟩

variable [Zoom.Early]

theorem base_lc : StandardCoeff a.P (a.lane i j) (lcCoeff a.B.L) where
  per := h.repeats.mono fun e k x => by
    simp only [lcCoeff, BackgroundE.L, (e k x).1, (e k x).2]
  slow _ hx := ((h.track i j).base.L hx).map (LC.residL _ _)

theorem base_constraint : StandardCoeff a.P (a.lane i j) (constraintCoeff a.B) where
  per := by
    filter_upwards [h.repeats] with o e k x
    have h₁ : j1 a.B.u (vec a.P k + x) = j1 a.B.u x := congrArg Prod.fst (e k x).2
    simp only [constraintCoeff, BackgroundE.jet, (e k x).1, h₁]
  slow _ hx := by
    have c := (h.track i j).base.coeff (f := fderiv ℝ Reduced.C)
      (fun _ h => (Reduced.C_cd contDiffAt_id h).fderiv_right le_rfl) hx
    exact c.map ((ContinuousLinearMap.compL ℝ (Jet2 G) (Reduced.Param × Jet1 G) P4).flip
      ((0 : Jet2 G →L[ℝ] _).prod (.fst ..)))

end Layout

variable [Zoom.Early] {B : Hy BackgroundE}

theorem Traced.lc {L : Hy (P4 → LC SymIx ℝ)}
    (h : Traced B P l φ A) (std : StandardCoeff P l (lcCoeff L)) :
    Relay P l φ (conjugated r φ L A)
      (LC.run (Ground.curry L) (play r T P l φ A)).uncurry := by
  simp only [conjugated, ← lc_complexify, ← lc_test_curry]
  exact h.relay std

theorem Traced.running {L : Hy Op} (h : Traced B P l φ A) (hm : Mild P L) :
    Relay P l φ (conjugated r φ L.uncurry A)
      (LC.run L (play r T P l φ A)).uncurry := by
  simpa using h.lc (standard_lc hm)

theorem Traced.adjoint {L : Hy Op} (h : Traced B P l φ A) (hm : Mild P L) :
    Relay P l φ (r • conjugated r φ (transposed L.uncurry) A)
      (r • (LC.run (LC.formal L) (play r T P l φ A)).uncurry) := by
  apply Relay.smul _ (by ugrow [pitch])
  have e : ∀ [UIdx], transposed L.uncurry = (LC.formal L).uncurry := by
    intro
    exact congrArg (fun L => Ground.uncurry (LC.formal L)) (Ground.curry_uncurry _)
  simp only [e]
  exact h.running hm.formal

theorem Traced.emitter_relay {d : Hy Diff2} (h : Traced B P l φ A) (hm : Mild P d) :
    Relay P l φ (emitter r φ d A) (r ^ 2 • apply2 d (play r T P l φ A).uncurry) := by
  simp only [emitter, osc_smul]
  have std : StandardCoeff P l d.uncurry := ⟨repeatable hm, fun _ _ => hm.jet _⟩
  exact (h.relay std).smul (by ugrow [pitch])

namespace Layout

variable (h : Layout a)
include h
variable {L : Hy Op} {Δ : Hy (P4 → Mat 4 4)} {k : Hy (Ten ℂ)}

theorem fired (raw : Raw a.B (a.lane i j) k φ A) (dft : Drift a.B a.P L Δ)
    (sh : Shift a.B (a.lane i j) L.uncurry Δ)
    {u : Hy CField} (inc : Incident a.B (a.lane i j) k φ L.uncurry Δ u) :
    Fired a.B a.P (build a r) i j k φ L Δ u (play r T a.P (a.lane i j) φ u) := by
  have track := h.track i j
  have tr := h.traced raw.phase inc.amp
  refine ⟨sh, inc, h.packet tr, fun hx =>
    (tr.running dft.op).tiny track raw.phase (fun _ => inc.residual) hx, ?_⟩
  intro d hd src
  obtain ⟨v, bwd⟩ := raw.backward sh src
  have tr' := h.traced raw.phase bwd.amp
  exact ⟨v, _, bwd, h.packet tr', fun _ hx =>
    ((tr'.adjoint dft.op).sub (tr.emitter_relay hd)).tiny track raw.phase
      (fun _ hx => bwd.residual hx.left) hx⟩

theorem prepare (raw : Raw a.B (a.lane i j) k φ A) :
    Prepared a.B a.P (build a r) i j k φ (play r T a.P (a.lane i j) φ A) := by
  have track := h.track i j
  have tr := h.traced raw.phase raw.base.amp
  refine ⟨(h.packet tr).toQuiet, raw.phase, fun hx =>
    (tr.lc h.base_lc).tiny track raw.phase (fun _ => raw.base.residual) hx, ?_, ?_⟩
  · intro x hx
    simp only [← constraint_test]
    exact (tr.relay h.base_constraint).tiny track raw.phase (fun _ => raw.constraint) hx
  · intro L Δ dft
    have sh := track.shift dft
    obtain ⟨u, inc, eq⟩ := raw.shifted sh
    exact ⟨u, _, h.fired raw dft sh inc, track.early_same _ eq⟩

end Layout

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep
