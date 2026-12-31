module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMCorePlateau
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.CoreFlight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.RigMCoreLeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Basic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Launching and echoing packets

`Mission` specifies data for launching from an event with a given polarization
and local axial gauge. Gives a path satisfying the packet input conditions
and flow comparison on its interval. In particular see `focus` for constructing
it from TT polarization in an event frame for focusing.

The interval goes back through an archive of age `O(T)` (logarithmic scale),
where we have gentle growth. It reaches forward through the same archive
or to a macroscopic endpoint above the target cap.

Finally we give summation and periodization tools to assemble these
packets with echo symmetry.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Rig.Flight SmoothBranching.Rig.Flight

/-! ## Growth through the archive -/

section

variable [Zoom] [Depth]

/-- Through the depth of the archive, absolute radial sizes can vary by an
exponential in `T`. -/
abbrev attic := Budget.poly 0 (Real.exp T)

variable [Early] [Slow]

theorem floor_tail (m : ℝ) : Ev ((Real.exp T)⁻¹ < r ^ m) := by
  simpa only [← Real.exp_neg] using exp_tail (x := T) (by ugrow []) T_tick.1 m

omit [Early] [Slow] in
private theorem ep : Ev (0 < Real.exp T) := .of_forall (Real.exp_pos _)

theorem attic_hi : 1 ≺[subp] Real.exp T := by
  ugrow [ep, floor_tail 1, pitch]

theorem attic_huge : Huge 0 (Real.exp T) :=
  b_huge.mono (by tempoR [ep, floor_tail 1])

theorem subp_attic : subp ≤ attic :=
  subp_poly.trans ((b_huge.poly_le_iff_lt attic_huge).mpr attic_hi)

theorem attic_tick : Ev (0 < Real.exp T) ∧ 1 ≺[subp] Real.exp T ∧ Real.exp T ≐[attic] 1 :=
  ⟨attic_huge.pos, attic_hi, attic_huge.same_poly⟩

theorem attic_log {x : Hy ℝ} (hx : x ≐[attic] 1) : Real.log x ≲ T := by
  obtain ⟨a, sa, h⟩ := attic_huge.bound_poly_iff.mp hx.1
  obtain ⟨b, sb, g⟩ := (attic_huge.bound_poly_iff (x := x⁻¹) (y := 1)).mp (by ugrow [hx])
  have hn : Ev (x ≠ 0) := by ugrow [hx]
  have e : Ev (-(T * b) ≤ Real.log x ∧ Real.log x ≤ T * a) := by
    filter_upwards [h, g, hn] with i h g hn
    rw [abs_one, mul_one, ← Real.exp_mul, ← Real.log_le_iff_le_exp (abs_pos.mpr hn),
      Real.log_abs] at h
    rw [abs_one, mul_one, ← Real.exp_mul,
      ← Real.log_le_iff_le_exp (abs_pos.mpr (inv_ne_zero hn)), Real.log_abs,
      Real.log_inv, neg_le] at g
    exact ⟨g, h⟩
  have a' := sa.level_bound
  have b' := sb.level_bound
  rw [Budget.level_zero] at a' b'
  ugrow [a', b', e]

end

/-! ## Extending an axial gauge -/

theorem Grade.transition [Zoom] [Early] {δ : Hy ℝ} {x : Hy (V 4)}
    {f : Hy (V 4 → ℝ)} (hf : Grade δ 1 f x) :
    Grade δ 1 (fun y => Real.smoothTransition (f y)) x := by
  apply hf.post
  rcases ev_or.mp (show Ev (f x < 0 ∨ 0 ≤ f x) from .of_forall (lt_or_ge ..)) with h|h
  · refine AllJetAt.zero.congr ?_
    filter_upwards [h] with i h
    exact (gt_mem_nhds h).mono fun _ g => Real.smoothTransition.zero_of_nonpos g.le
  rcases ev_or.mp (show Ev (1 < f x ∨ f x ≤ 1) from .of_forall (lt_or_ge ..)) with k|k
  · refine (AllJetAt.const (c := 1) (by ugrow [])).congr ?_
    filter_upwards [k] with i k
    exact (lt_mem_nhds k).mono fun _ g => Real.smoothTransition.one_of_one_le g.le
  exact ((Kept.of_compact isCompact_Icc (h.and k)).jet fun _ _ =>
    Real.smoothTransition.contDiff.contDiffAt).mono_budget mac_subp

namespace Trim

/-- Extend a choice of gauge along a beam, keeping uniformly nondegenerate
pairing with its phase gradient. `z`: covector in radial units; `w`: original
axis; `t`: pairing at event. -/
def adjust (z w : V 4) (t : ℝ) : V 4 :=
  let c := Real.smoothTransition (4 * (t⁻¹ * (z ⬝ᵥ w)) - 1)
  c • w + (1 - c) • ((t * (z ⬝ᵥ z)⁻¹) • z)

variable {z w : V 4} {t : ℝ}

lemma agrees (h : 1 / 2 ≤ t⁻¹ * (z ⬝ᵥ w)) : adjust z w t = w := by
  have h' : 1 ≤ 4 * (t⁻¹ * (z ⬝ᵥ w)) - 1 := by linarith only [h]
  simp [adjust, Real.smoothTransition.one_of_one_le h']

lemma transverse (ht : t ≠ 0) (hz : z ⬝ᵥ z ≠ 0) :
    1 / 4 ≤ t⁻¹ * (z ⬝ᵥ adjust z w t) := by
  let c := Real.smoothTransition (4 * (t⁻¹ * (z ⬝ᵥ w)) - 1)
  simp only [adjust, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz,
    mul_one]
  rw [mul_add, mul_left_comm _ (Real.smoothTransition _),
    mul_left_comm _ (1 - _), inv_mul_cancel₀ ht, mul_one]
  by_cases h : 1 / 4 ≤ t⁻¹ * (z ⬝ᵥ w)
  · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ c from Real.smoothTransition.nonneg _),
      show c ≤ 1 from Real.smoothTransition.le_one _]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h])]
  norm_num

lemma grade [Zoom] [Early] {x : Hy (V 4)} {Z W : Hy VField} {t : Hy ℝ}
    (hZ : Grade 1 1 Z x) (hW : Grade 1 1 W x)
    (hz : ‖Z x‖ ≐[subp] 1) (ht : t ≐[subp] 1) :
    Grade 1 1 (fun y => adjust (Z y) (W y) t) x ∧
    Z x ⬝ᵥ adjust (Z x) (W x) t ≐[subp] 1 := by
  have e : Z x ⬝ᵥ Z x ≐[subp] 1 := by
    simp_rw [← rad_sq]
    ugrow [hz, Hop.radial (Z x)]
  have c : Grade 1 1 (fun y => 4 * (t⁻¹ * (Z y ⬝ᵥ W y)) - 1) x := by
    bjet [hZ, hW, ht]
  have g : Grade 1 1 (fun y => adjust (Z y) (W y) t) x := by
    have e' : Z (x + (1 * rad x) • 0) ⬝ᵥ Z (x + (1 * rad x) • 0) ≐[subp] 1 := by simpa
    dsimp only [adjust]
    bjet [hZ, hW, c.transition, e', ht]
  have tr : Ev (1 / 4 ≤ t⁻¹ * (Z x ⬝ᵥ adjust (Z x) (W x) t)) := by
    filter_upwards [show Ev (t ≠ 0 ∧ Z x ⬝ᵥ Z x ≠ 0) from by ugrow [ht, e]] with i h using
      transverse h.1 h.2
  have v : Grade 1 1 (fun y => Z y ⬝ᵥ adjust (Z y) (W y) t) x := by bjet [hZ, g]
  exact ⟨g, by ugrow [v.val, tr, ht]⟩

end Trim

/-! ## Local ray jets -/

lemma Background.air [TrailTheory] {g : Hy Fabric} (hg : Background g) :
    Air mac (met g) := by
  obtain ⟨k, sk, h⟩ := hg.compact
  refine Flight.air (C := mat '' k) (sk.map _) ?_ fun x hx => ?_
  · filter_upwards [h] with i h
    refine ⟨h.1.image mat.continuous, ?_, fun x hx => ⟨_, h.2.2 x hx, rfl⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    exact h.2.1 z hz
  · exact (hg.jet hx).map mat

lemma BeamPath.terminal (d : BeamPath) (q : ℝ) :
    d.covector q = d.freq • Flight.terminal (met d.g) d.x d.p q := rfl

section
variable [Zoom] [Early] [TrailTheory] {d : Hy BeamPath}

lemma local_jets {y : Hy (V 4)} (hg : Background d.g)
    (hr : Ev (Reach (met d.g) d.x d.p (y 0)))
    (hf : d.freq ≐[subp] 1)
    (hv : ‖d.covector (y 0)‖ * rad (d.center (y 0)) ≐[subp] 1)
    (hy : rad y ≐[subp] rad (d.center (y 0))) :
    Grade 1 (rad y) (fun z => d.center (z 0)) y ∧
    Grade 1 (rad y)⁻¹ (fun z => d.covector (z 0)) y := by
  have air := hg.air.mono mac_subp
  have w := air.wav_norm (hr.mono Reach.finish) (p := Flight.mom _ d.x d.p (y 0))
      (hr.mono fun e => e.reverse.nonzero)
  simp_rw [BeamPath.terminal, norm_smul] at hv
  have hy' : Scale 1 y := Scale.one
    ((show Ev (0 < rad y) by
      ugrow [hy, hv, show Ev (0 ≤ rad y) from .of_forall (rad_nonneg _)]).mono
        rad_pos_iff.mp)
  unfold terminal BeamPath.center at hv
  obtain ⟨j, _, k⟩ := air.qPlot hr (by unfold radius; ugrow [w, hv, hf])
    (Q := fun z => (y + (1 * rad y) • z) 0) (z := 0) (.of_forall (by simp))
    ((hy'.grade_id.apply 0).mono hy.1)
  refine ⟨j.mono hy.2, ?_⟩
  simp_rw [BeamPath.terminal]
  change rad y ≐[subp] radius (met d.g) d.x d.p (y 0) at hy
  bjet [k, hf, hy]

lemma OnTube.local_jets [Depth] [Slow] {y : Hy (V 4)} (s : OnTube d y) :
    Grade 1 (rad y) (fun z => d.center (z 0)) y ∧
    Grade 1 (rad y)⁻¹ (fun z => d.covector (z 0)) y :=
  Gaussian.local_jets s.data.bg
    ((s.data.through.and s.time).mono fun h => h.1 _ h.2)
    s.data.freq (s.data.speed s.time) (by ugrow [s.near_rad.2])

end

/-! ## The launch data -/

/-- Specify a desired beam path, except we only prescribe the gauge
`L` near the event, not on the whole ray. -/
def trimmed (d : BeamPath) : BeamPath :=
  let z := fun y => rad y • d.covector (y 0)
  {d with L := fun y => Trim.adjust (z y) (d.L y) (z d.x ⬝ᵥ d.L d.x)}

structure Target [Zoom] (α : Hy ℝ) (d : Hy BeamPath) : Prop where
  right : d.hi ≲[subp] 1
  target : Ev (d.x 0 ≤ d.hi ∧ α < lat (d.center d.hi))
  clears : 1 ≲[subp] lat (d.center d.hi) - α
  runup : 1 ≲[subp] lat (d.center d.hi) - lat d.x

structure Mission [Zoom] [Depth] (α B ν : Hy ℝ) (d : Hy BeamPath) : Prop where
  bg : Background d.g
  vac : Ev (Cap α (grav d.g))
  size : rad d.x ≐[subp] 1
  band : rad d.x * rad d.p ≐[subp] 1
  base : B ≲[subp] 1
  slow : ν ≲ rate S
  left : Ev (d.lo = -Real.exp T)
  endpoint : Ev (d.hi = Real.exp T) ∨ Target α d
  path : Ev (∀ q ≤ d.hi, Reach (met d.g) d.x d.p q ∧ Bounds B ν (met d.g) d.x d.p q)
  freq : d.freq ≐[subp] 1
  axis {y : Hy (V 4)} : Ev (y ∈ X) → Grade 1 1 d.L y
  pairing : d.covector (d.x 0) ⬝ᵥ d.L d.x ≐[subp] 1
  pol : Ev (cx (einSymbol (d.g d.x) (d.covector (d.x 0))) *ᵥ d.H = 0 ∧
      cx (axial (d.L d.x)) *ᵥ d.H = 0)
  pol_size : ‖d.H‖ ≲[subp] 1

section

private lemma radial (x : Hy (V 4)) : Ev (|x 0| ≤ rad x) :=
  .of_forall ((norm_le_pi_norm _ _).trans (norm_le_rad _))

private lemma phaseNorm_nonneg (x : V 4) (w : Phase) : 0 ≤ phaseNorm x w :=
  add_nonneg (div_nonneg (norm_nonneg _) (rad_nonneg _)) (mul_nonneg (norm_nonneg _) (rad_nonneg _))

variable [Zoom]

lemma lat_grade {x : Hy (V 4)} (hx : Ev (x ∈ X)) :
    Grade 1 1 lat x := by
  unfold lat
  simp_rw [div_eq_mul_inv]
  have u := Scale.one hx
  bjet [u.grade_id.apply 0, u.rad_inv]

lemma lat_near {x y : Hy (V 4)} (h : dist y x ≺[subp] rad x) :
    lat y - lat x ≺[subp] 1 := by
  have e := Grade.segment h.strict (fun z hz =>
    lat_grade (rad_cmp (x := x) (y := z) (by ugrow [h, seg_dist hz])).1)
  ugrow [e, h]

variable [Depth]

namespace Mission

variable {α B ν : Hy ℝ} {d : Hy BeamPath} {q : Hy ℝ}
  (m : Mission α B ν d)

include m

lemma reach (hq : Ev (q ≤ d.hi)) : Ev (Reach (met d.g) d.x d.p q) :=
  (m.path.and hq).mono fun h => (h.1 q h.2).1

lemma bounds (hq : Ev (q ≤ d.hi)) : Ev (Bounds B ν (met d.g) d.x d.p q) :=
  (m.path.and hq).mono fun h => (h.1 q h.2).2

lemma radius (hq : Ev (q ≤ d.hi)) : rad (d.center q) ≐[subp] 1+|q| := by
  unfold BeamPath.center
  ugrow [m.size, m.base, radial d.x, radial (pos (met d.g) d.x d.p q),
    (m.bounds hq).mono Bounds.lower, (m.bounds hq).mono Bounds.upper]

lemma hi_radius (ep : Target α d) : rad (d.center d.hi) ≐[subp] 1 := by
  ugrow [ep.right, m.radius (.of_forall le_rfl)]

variable [Early] [Slow]

lemma archive_hi : d.hi ≲[attic] 1 := by
  rcases m.endpoint with h|h
  · ugrow [h, attic_tick]
  · exact h.right.mono subp_attic

lemma hi_le : Ev (d.x 0 ≤ d.hi) := by
  rcases m.endpoint with h|h
  · ugrow [h, m.size, radial d.x, attic_tick]
  · exact h.target.left

lemma archive (hq : Ev (q ∈ d.interval)) : q ≲[attic] 1 := by
  ugrow [hq.mono (fun h => h.1), hq.mono (fun h => h.2), m.left, m.archive_hi, attic_tick]

lemma age_le (hq : q ≲[attic] 1) : age d.x q ≲ T :=
  attic_log (by ugrow [hq, m.size, radial d.x, subp_attic])

lemma fee (hq : q ≲[attic] 1) : cost B ν d.x q ≲[subp] 1 :=
  cost_bound m.base m.slow (m.age_le hq)

lemma fee_on (hq : Ev (q ∈ d.interval)) : cost B ν d.x q ≲[subp] 1 :=
  m.fee (m.archive hq)

omit m [Zoom] [Depth] [Early] [Slow] in
lemma upper (hq : Ev (q ∈ d.interval)) : Ev (q ≤ d.hi) :=
  hq.mono fun h => h.2.le

lemma flow (hq : Ev (q ∈ d.interval)) (w : Hy Phase) :
    phaseNorm (d.center q)
        (phaseD (ray (met d.g)) (d.x 0) (sp d.x, d.p) q w) ≲[subp] ‖w‖ := by
  refine Budget.Bound.trans (.of_le (.of_forall (phaseNorm_nonneg ..))
    ((m.bounds (upper hq)).mono fun h => h.flow w)) ?_
  unfold phaseNorm
  ugrow [m.fee_on hq, m.size, show Ev (0 ≤ ‖w.1‖ ∧ 0 ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ ‖w‖ ∧ ‖w.2‖ ≤ ‖w‖) from
    .of_forall ⟨norm_nonneg _, norm_nonneg _, norm_fst_le _, norm_snd_le _⟩]

variable [TrailTheory]

lemma arc (h : Ev (q ≤ d.hi)) (hq : q ≲[attic] 1) : Arc (met d.g) d.x d.p q := by
  refine (m.bg.air.mono mac_subp).arc (m.reach h) m.band ?_ m.base m.slow (m.age_le hq)
  filter_upwards [h, m.path, m.hi_le] with i h p t s hs
  exact (p s (hs.2.trans (max_le t h))).2

lemma arc_on (h : Ev (q ∈ d.interval)) : Arc (met d.g) d.x d.p q :=
  m.arc (upper h) (m.archive h)

lemma speed (h : Ev (q ∈ d.interval)) :
    ‖d.covector q‖ * rad (d.center q) ≐[subp] 1 := by
  have s := (m.arc_on h).terminal_size (m.bg.air.mono mac_subp)
  unfold Flight.radius at s
  unfold BeamPath.center
  simp_rw [BeamPath.terminal, norm_smul]
  ugrow [s, m.freq]

lemma approach (ep : Target α d) (h : q - d.hi ≺[subp] 1) :
    dist (d.center q) (d.center d.hi) ≺[subp] rad (d.center d.hi) := by
  have e := m.arc (.of_forall le_rfl) (by ugrow [ep.right, subp_attic])
  simp_rw [dist_eq_norm]
  refine (e.follow_near ?_ ?_ ?_).1
  · simp only [sub_self, norm_zero]
    ugrow [m.size]
  · simp only [sub_self, norm_zero]
    ugrow [m.size]
  · change _ ≺[subp] rad (d.center d.hi)
    ugrow [m.hi_radius ep, h]

omit m [Zoom] [Depth] [Early] [Slow] [TrailTheory] in
lemma sub_swap (x y : Hy ℝ) : Ev (-(x - y) = y - x) := .of_forall (neg_sub ..)

lemma endGap (ep : Target α d) : d.hi - d.x 0 ≐[subp] 1 := by
  by_cases h : d.x 0 - d.hi ≺[subp] 1
  · have k := lat_near (m.approach ep h)
    simp only [BeamPath.center, pos_start] at k
    change lat d.x - lat (d.center d.hi) ≺[subp] 1 at k
    ugrow [k, ep.runup, sub_swap (lat d.x) (lat (d.center d.hi))]
  ugrow [h, sub_swap (d.x 0) d.hi, m.size, ep.right, radial d.x]

lemma gap : 1 ≲[subp] d.hi - d.x 0 := by
  rcases m.endpoint with h|h
  · ugrow [h, m.size, radial d.x, attic_tick]
  · exact (m.endGap h).2

lemma event : Ev (d.x ∈ X ∧ d.x 0 ∈ d.interval) := by
  refine ((m.reach (.of_forall le_rfl)).mono Reach.start).and (ev_and.mpr ⟨?_, ?_⟩)
  · ugrow [m.left, m.size, radial d.x, attic_tick]
  · ugrow [m.gap, m.hi_le]

variable {y : Hy (V 4)}

omit [TrailTheory] m in
lemma close (h : Ev (y ∈ d.tube (width r))) :
    dist y (d.center (y 0)) ≺[subp] rad (d.center (y 0)) := by
  ugrow [width_pitch, h.mono (fun e => e.2),
    show Ev (0 ≤ dist y (d.center (y 0))) from .of_forall dist_nonneg]

lemma hi_clear (ep : Target α d) (h : Ev (y ∈ d.tube (width r))) (t : Ev (y ∈ region α)) :
    1 ≲[subp] y 0 - d.hi := by
  by_contra k
  have j := m.approach ep k
  have z : dist y (d.center d.hi) ≺[subp] rad (d.center d.hi) := by
    ugrow [j, close h, (rad_cmp j.strict).2,
      show Ev (0 ≤ dist y (d.center d.hi) ∧ dist y (d.center d.hi) ≤
          dist y (d.center (y 0)) + dist (d.center (y 0)) (d.center d.hi)) from
            .of_forall ⟨dist_nonneg, dist_triangle ..⟩]
  have e : Ev (0 < lat (d.center d.hi) - α ∧
    lat (d.center d.hi) - α < -(lat y - lat (d.center d.hi))) := by
    filter_upwards [t, ep.target] with i t e
    exact ⟨sub_pos.mpr e.2, by rw [neg_sub]; exact sub_lt_sub_left t.2 _⟩
  exact lat_near z (by ugrow [e, ep.clears])

lemma future (ep : Target α d) : ∃ ε : Hy ℝ, (ε ≐[subp] 1) ∧ Ev (0 < ε ∧
      ∀ y ∈ d.tube (width r), d.hi - ε < y 0 → y ∉ region α) := by
  obtain ⟨C, hc, hp, h⟩ := subp.uniform (fun y => y ∈ d.tube (width r) ∧ y ∈ region α)
    (fun _ => 1) (fun y => y 0 - d.hi) (fun y h => m.hi_clear ep h.left h.right)
  refine ⟨(1 + C)⁻¹, by ugrow [hp, subp.bound_one.mpr hc], ?_⟩
  filter_upwards [hp, h] with i hp h
  refine ⟨by positivity, fun y hy he hr => ?_⟩
  have k := h y ⟨hy, hr⟩
  rw [abs_one, abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1.2)] at k
  apply (sub_lt_comm.mp he).not_ge
  rw [← one_div]
  exact (div_le_iff₀' (by positivity)).mpr (k.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (sub_pos.mpr hy.1.2).le))

def zed (d : BeamPath) (y : V 4) : V 4 := rad y • d.covector (y 0)
def pair (d : BeamPath) (y : V 4) : ℝ := zed d y ⬝ᵥ d.L y

omit [TrailTheory] [Early] [Slow] in
lemma pair_size : pair d d.x ≐[subp] 1 := by
  simp_rw [pair, zed, smul_dotProduct, smul_eq_mul]
  ugrow [m.size, m.pairing]

private lemma reg (hy : Ev (y 0 ∈ d.interval))
    (he : rad y ≐[subp] rad (d.center (y 0))) :
    Grade 1 1 (pair d) y ∧ Grade 1 1 (trimmed d).L y ∧
    zed d y ⬝ᵥ (trimmed d).L y ≐[subp] 1 := by
  have hv := m.speed hy
  have p : Ev (0 < rad y) := by ugrow [hv, he, radial y]
  have u := Scale.one (p.mono rad_pos_iff.mp)
  have c := (local_jets m.bg (m.reach (upper hy)) m.freq hv he).2
  have z : Grade 1 1 (zed d) y := by
    unfold zed
    bjet [c, u.rad_grade]
  have v : ‖zed d y‖ ≐[subp] 1 := by
    simp_rw [zed, norm_smul]
    ugrow [he, hv]
  refine ⟨?_, Trim.grade z (m.axis u.mem) v m.pair_size⟩
  unfold pair
  bjet [z, m.axis u.mem]

lemma near_event (h : dist y d.x ≺[subp] 1) :
    Ev (y 0 ∈ d.interval) ∧ rad y ≐[subp] rad (d.center (y 0)) := by
  have e : y 0 - d.x 0 ≺[subp] 1 := by
    ugrow [h, show Ev (|y 0 - d.x 0| ≤ dist y d.x) from
        .of_forall (by intro; rw [dist_eq_norm]; exact norm_le_pi_norm (y - d.x) 0)]
  have k : Ev (y 0 ∈ d.interval) := ev_and.mpr
    ⟨by ugrow [e, m.left, m.size, radial d.x, attic_tick],
      by
        have : Ev (y 0 - d.x 0 < d.hi - d.x 0) := by ugrow [e, m.gap, m.hi_le]
        exact this.mono (sub_lt_sub_iff_right _).mp⟩
  refine ⟨k, ?_⟩
  ugrow [rad_close d.x y, m.size, h, m.radius (upper k), radial y]

/-- The gauge field of the final beam agrees with the prescribed gauge near the event. -/
lemma agrees (h : dist y d.x ≺[subp] 1) :
    Ev ((trimmed d).L y = d.L y) := by
  have e := Grade.segment (x := d.x) (y := y) (by ugrow [h, m.size]) (fun z hz => by
      have k := m.near_event (y := z) (by ugrow [seg_dist hz, h])
      exact (m.reg k.1 k.2).1)
  have ht : Ev (1 / 2 ≤ (pair d d.x)⁻¹ * pair d y) := by
    have j : Ev (|(pair d d.x)⁻¹ * (pair d y - pair d d.x)| < 1 / 2) := by
      ugrow [h, m.size, e, m.pair_size]
    filter_upwards [j, show Ev (pair d d.x ≠ 0) from by ugrow [m.pair_size]] with i j n
    rw [mul_sub, inv_mul_cancel₀ n, abs_lt] at j
    linarith only [j.1]
  exact ht.mono Trim.agrees

/-- Issue the packet, including the global axial gauge. -/
theorem packet : PacketInput α (trimmed d) where
  bg := m.bg
  event := m.event
  left := by
    change Real.log (1 + |d.lo|) ≲[subp] 1
    have e : 1+|d.lo| ≐[attic] 1 := by ugrow [m.left, attic_tick]
    ugrow [attic_log e, T_tick]
  right_log := by
    change Real.log (1 + |d.hi|) ≲[subp] 1
    have e : 1+|d.hi| ≐[attic] 1 := by ugrow [m.archive_hi]
    ugrow [attic_log e, T_tick]
  freq := m.freq
  through := m.path.mono fun h q hq => (h _ hq.2.le).1
  radius h := m.radius (upper h)
  size := m.size
  speed h := m.speed h
  flow h := m.flow h
  axis {y} h := by
    change Ev (y ∈ d.tube _) at h
    exact (m.reg (h.mono fun h => h.1) (by ugrow [(rad_cmp (close h).strict).2])).2.1
  trans {q} h := by
    have tr := (m.reg (y := d.center q) h (by simp; ugrow [])).2.2
    simp only [zed, BeamPath.zero, smul_dotProduct, smul_eq_mul] at tr
    simp_rw [mul_comm (_ ⬝ᵥ _) _]
    exact tr
  pol := by
    filter_upwards [m.pol, m.agrees (y := d.x) (by simp; ugrow [])] with i h e
    refine ⟨h.1, ?_⟩
    simpa only [show (trimmed d).x = d.x from rfl, e] using! h.2
  pol_size := m.pol_size
  vac := m.vac
  past n := by
    change (1+|d.lo|)⁻¹ ≲[subp] r ^ n
    have e := floor_tail n
    simp only [Real.rpow_natCast] at e
    ugrow [m.left, e, attic_tick]
  future := by
    rcases m.endpoint with h|h
    · left; intro n
      change (1+|d.hi|)⁻¹ ≲[subp] r ^ n
      have e := floor_tail n
      simp only [Real.rpow_natCast] at e
      ugrow [h, e, attic_tick]
    · exact Or.inr ⟨m.endGap h, m.future h⟩

end Mission
end

/-! ## Polarizations in a frame -/

namespace Polar

open SmoothBranching.Rig.Pulse (action TT tx_dot e₀)

variable {g h : Ten ℝ} {E : Mat 4 4} {w : V 3}

lemma det_frame (hf : pull (mat g) E = eta 4) : E.det ≠ 0 ∧ (mat g).det ≠ 0 := by
  have : E.det ^ 2 * (mat g).det ≠ 0 := by
    rw [← det_pull, hf, det_eta]
    simp
  simpa using this

def covector (E : Mat 4 4) (w : V 3) : V 4 := (E⁻¹)ᵀ *ᵥ tx 1 (-w)

lemma pair (u : V 4) :
    covector E w ⬝ᵥ u = tx 1 (-w) ⬝ᵥ (E⁻¹ *ᵥ u) := by
  rw [covector, mulVec_transpose, dotProduct_mulVec]

lemma time (hf : E.det ≠ 0) :
    covector E w ⬝ᵥ (E *ᵥ e₀) = 1 := by
  rw [pair, mulVec_mulVec, mat_inv_mul hf, one_mulVec, Pulse.e₀, tx_dot]
  simp

lemma change_frame (hf : pull (mat g) E = eta 4) :
    E⁻¹ * (mat g)⁻¹ * (E⁻¹)ᵀ = eta 4 := by
  rw [← inv_pull, hf, inv_eta]

lemma raised (hf : pull (mat g) E = eta 4) :
    E⁻¹ *ᵥ (mat g)⁻¹ *ᵥ covector E w = -tx 1 w := by
  rw [mulVec_mulVec, covector, mulVec_mulVec, change_frame hf, ← tx_neg]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [eta, mulVec_diagonal]

lemma nullity (hf : pull (mat g) E = eta 4) (hw : rad w = 1) :
    covector E w ⬝ᵥ (mat g)⁻¹ *ᵥ covector E w = 0 := by
  rw [pair, raised hf, ← tx_neg, tx_dot, neg_dotProduct, dotProduct_neg, ← rad_sq, hw]
  ring

lemma frame_trace (hf : pull (mat g) E = eta 4) (h : Ten ℝ) :
    tr g (action E⁻¹ *ᵥ h) = (mat h * eta 4).trace := by
  rw [tr, Pulse.dualTen_dot_trace, Pulse.mat_action, pull, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, change_frame hf, trace_mul_comm]

lemma frame_symbol (hf : pull (mat g) E = eta 4) (hw : rad w = 1)
    (tr : (mat h * eta 4).trace = 0) (k : mat h *ᵥ tx 1 w = 0) (a : ℝ) :
    einSymbol g (a • covector E w) *ᵥ (action E⁻¹ *ᵥ h) = 0 := by
  rw [einSymbol, sub_mulVec, smul_mulVec, quadChar, mulVec_smul, smul_dotProduct, dotProduct_smul,
    nullity hf hw, ← mulVec_mulVec, lorenz_formula (det_frame hf).2, frame_trace hf, tr,
    Pulse.mat_action, mulVec_smul, mulVec_smul, pull_mulVec, raised hf, mulVec_neg, k]
  simp

lemma frame_axial (hf : E.det ≠ 0) {u : V 4} (hu : mat h *ᵥ u = 0) :
    axial (E *ᵥ u) *ᵥ (action E⁻¹ *ᵥ h) = 0 := by
  rw [axial_mulVec, Pulse.mat_action, pull_mulVec, mulVec_mulVec u, mat_inv_mul hf,
    one_mulVec, hu, mulVec_zero]

lemma tt_symbol (hf : pull (mat g) E = eta 4) (hw : rad w = 1)
    (tt : TT w h) (a : ℝ) :
    einSymbol g (a • covector E w) *ᵥ (action E⁻¹ *ᵥ h) = 0 := by
  refine frame_symbol hf hw ?_ ?_ a
  · have e : mat h * eta 4 = mat h := by
      ext i j
      simp only [eta, mul_diagonal, Fin.val_eq_zero_iff]
      split
      · subst j
        rw [tt.col0, zero_mul]
      · rw [mul_one]
    rw [e, tt.trace]
  · have : tx 1 w = e₀ + tx 0 w := by rw [Pulse.e₀, ← tx_add, add_zero, zero_add]
    rw [this, mulVec_add, tt.time, tt.normal, add_zero]

lemma cx_pack_zero {m n : Type} [Fintype n] {A : Matrix m n ℝ}
    {x y : n → ℝ} (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0) :
    cx A *ᵥ packC (x, y) = 0 := by
  ext i
  apply Complex.ext
  · simpa [cx, mulVec, dotProduct, Complex.re_sum] using congrFun hx i
  · simpa [cx, mulVec, dotProduct, Complex.im_sum] using congrFun hy i

/-- Complex physical polarization given real and imaginary parts in a frame. -/
def encode (E : Mat 4 4) (h k : Ten ℝ) : Ten ℂ :=
  packC (action E⁻¹ *ᵥ h, action E⁻¹ *ᵥ k)

lemma tt_encode {k : Ten ℝ} (hf : pull (mat g) E = eta 4) (hw : rad w = 1)
    (hh : TT w h) (hk : TT w k) (a : ℝ) :
    cx (einSymbol g (a • covector E w)) *ᵥ encode E h k = 0 ∧
    cx (axial (E *ᵥ e₀)) *ᵥ encode E h k = 0 :=
  ⟨cx_pack_zero (tt_symbol hf hw hh a) (tt_symbol hf hw hk a),
    cx_pack_zero (frame_axial (det_frame hf).1 hh.time) (frame_axial (det_frame hf).1 hk.time)⟩

lemma frame_inverse (hf : pull (mat g) E = eta 4) :
    E⁻¹ = eta 4 * (Eᵀ * mat g) := by
  apply inv_eq_left_inv
  rw [Matrix.mul_assoc, ← pull, hf, eta_mul_eta]
end Polar

open SmoothBranching.Rig.Pulse (action TT e₀)
namespace Polar

lemma frame_inv_bound {β : Budget} {g : Hy (Ten ℝ)} {E : Hy (Mat 4 4)}
    (hf : Ev (pull (mat g) E = eta 4))
    (hg : ‖g‖ ≲[β] 1) (hE : ‖E‖ ≲[β] 1) :
    ‖E⁻¹‖ ≲[β] 1 := by
  have j : AllJetAt β 1 (fun s : ℝ => eta 4 * ((s • E)ᵀ * mat (s • g))) 1 := by bjet [hg, hE]
  exact Budget.Bound.trans (.of_ev_eq (hf.mono fun h => congrArg _ (frame_inverse h)))
    (by simpa using j.val)

lemma encode_bound {β : Budget} {E : Hy (Mat 4 4)} {h k : Hy (Ten ℝ)}
    (he : ‖E⁻¹‖ ≲[β] 1) (hh : ‖h‖ ≲[β] 1) (hk : ‖k‖ ≲[β] 1) :
    ‖encode E h k‖ ≲[β] 1 := by
  have j : AllJetAt β 1 (fun s : ℝ => packC
        (ten (pull (mat (s • h)) (s • E⁻¹)), ten (pull (mat (s • k)) (s • E⁻¹)))) 1 := by
    unfold pull
    bjet [he, hh, hk]
  simpa only [encode, Pulse.action_mulVec, one_smul] using j.val

end Polar

lemma BeamPath.covector_event (d : BeamPath) :
    d.covector (d.x 0) = d.freq • wav (met d.g d.x) d.p := by
  rw [BeamPath.terminal, Flight.terminal, pos_start, mom_start]

/-! ## Launching focus packets -/

def endpoint (c B : ℝ) (g : Met) (x : V 4) (p : V 3) : ℝ :=
  Classical.epsilon fun q =>
    Segment c g .future x p q ∧ q - x 0 ≤ B * rad x ∧ lat (pos g x p q) = c

section
variable {c B ν : ℝ} {g : Met} {x : V 4} {p : V 3}

lemma endpoint_spec (hc : c < 1) (h : Flight.Good c B ν g .future x p) :
    let q := endpoint c B g x p
  Segment c g .future x p q ∧ q - x 0 ≤ B * rad x ∧ lat (pos g x p q) = c ∧ x 0 ≤ q := by
  obtain ⟨s, b, l⟩ := Classical.epsilon_spec (h.future hc rfl)
  exact ⟨s, b, l, by simpa only [Half.sign_future, one_mul, sub_nonneg] using! s.1⟩

lemma endpoint_segment (hc : c < 1) (h : ∀ side, Flight.Good c B ν g side x p)
    {q : ℝ} (hq : q ≤ endpoint c B g x p) :
    ∃ side, Segment c g side x p q := by
  rcases le_total q (x 0) with k|k
  · exact ⟨_, (h .past).past rfl q k⟩
  exact ⟨.future, by simpa, (endpoint_spec hc (h .future)).1.2.sub (Set.mem_uIcc_of_le k hq)⟩

end

/-- Beam path (before gauge trimming) for a focus packet.
`arch` should be `Zoom.T`. Its interval ends at `endpoint`;
`endpoint_segment` gives the segment property. -/
def focusPath (arch c B : ℝ) (g : Fabric) (v : Vertex)
    (p : V 3) (f : ℝ) (h k : Ten ℝ) : BeamPath where
  g := g
  x := v.x
  p := p
  freq := f
  lo := -Real.exp arch
  hi := endpoint c B (met g) v.x p
  L := fun _ => v.E *ᵥ e₀
  H := Polar.encode v.E h k

section
variable [Zoom] [Depth] [Early]
  {α c B : Hy ℝ} {g : Hy Fabric} {v : Hy Vertex} {w p : Hy (V 3)} {a f : Hy ℝ}
  {h k : Hy (Ten ℝ)}

theorem focus (bg : Background g) (vac : Ev (Cap α (grav g)))
    (size : rad v.x ≐[subp] 1)
    (frame : Ev (pull (met g v.x) v.E = eta 4)) (he : ‖v.E‖ ≲[subp] 1)
    (hc : Ev (c < 1)) (rise : 1 ≲[subp] c - lat v.x)
    (base : B ≲[subp] 1)
    (hp : rad v.x * rad p ≐[subp] 1)
    (good : Ev (∀ side, Flight.Good c B (rate S) (met g) side v.x p))
    (lt : Ev (α < c)) (margin : 1 ≲[subp] c - α)
    (hw : Ev (rad w = 1 ∧ f • wav (met g v.x) p = a • v.k w))
    (hf : f ≐[subp] 1) (ha : a ≐[subp] 1)
    (pol : Ev (TT w h ∧ TT w k)) (hh : ‖h‖ ≲[subp] 1) (hk : ‖k‖ ≲[subp] 1) :
    Mission α B (rate S) (focusPath T c B g v p f h k) := by
  let d : Hy BeamPath := focusPath T c B g v p f h k
  have ep : Ev (d.hi - v.x 0 ≤ B * rad v.x ∧ lat (d.center d.hi) = c ∧ v.x 0 ≤ d.hi) :=
      (good.and hc).mono fun ⟨g, hc⟩ => (endpoint_spec hc (g .future)).2
  have eq : Ev (d.covector (d.x 0) = a • Polar.covector v.E w) :=
      hw.mono fun e => d.covector_event.trans e.2
  change Mission _ _ _ d
  refine ⟨bg, vac, size, hp, base, by ugrow [], .of_forall rfl, .inr ⟨?_, ?_, ?_, ?_⟩, ?_,
    hf, ?_, ?_, ?_, ?_⟩
  · ugrow [ep, base, size, radial v.x]
  · filter_upwards [ep, lt] with i e l using ⟨e.2.2, by rwa [e.2.1]⟩
  · exact margin.trans (.of_ev_eq (ep.mono fun e => by rw [e.2.1]))
  · exact rise.trans (.of_ev_eq (ep.mono fun e => by rw [e.2.1]; rfl))
  · filter_upwards [good, hc] with i g hc q hq
    obtain ⟨side, s⟩ := endpoint_segment hc g hq
    exact ⟨s.2.mono (fun _ k => k.1), (g side).bounds q s⟩
  · intro y _
    have j : AllJetAt subp 1 (fun s : ℝ => (s • v.E) *ᵥ e₀) 1 := by bjet [he]
    exact Grade.const (by simpa using! j.val)
  · have e : Ev (d.covector (d.x 0) ⬝ᵥ d.L d.x = a) := by
      filter_upwards [eq, frame] with i e fr
      change _ ⬝ᵥ (v.E *ᵥ e₀) = _
      rw [e, smul_dotProduct, Polar.time (Polar.det_frame fr).1, smul_eq_mul, mul_one]
    ugrow [e, ha]
  · filter_upwards [eq, frame, hw, pol] with i e fr w tt
    rw [e]
    exact Polar.tt_encode fr w.1 tt.1 tt.2 _
  · have mem : Ev (v.x ∈ X) :=
      (show Ev (0 < rad v.x) by ugrow [size, radial v.x]).mono rad_pos_iff.mp
    exact Polar.encode_bound (Polar.frame_inv_bound frame (bg.grade (.one mem)).val he) hh hk

end

/-! ## Saturation rules -/

section
open scoped SmoothBranching.Ultra.Plateau.Tac

variable [Zoom] [Early] {ι : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma plat_grade (δ A : Hy (ι → ℝ)) (f : Hy (ι → V 4 → E)) (x : Hy (ι → V 4)) :
    Plateau (fun i : Hy ι => Grade (δ i) (A i) (f i) (x i)) := by plateau [plat_allJet]

variable [Depth] (d : Hy (ι → BeamPath)) (φ : Hy (ι → V 4 → ℂ)) (A : Hy (ι → CField))

lemma plat_tiny (f : Hy (ι → V 4 → E)) (x : Hy (ι → V 4)) :
    Plateau (fun i : Hy ι => TinyJet (f i) (x i)) := by plateau [plat_grade]

lemma plat_phase : Plateau (fun i : Hy ι => PhaseSpec (d i) (φ i)) := by
  plateau [plat_grade, plat_subp]

lemma plat_amp : Plateau (fun i : Hy ι => AmplitudeSpec (d i) (A i)) := by
  plateau [plat_grade, plat_subp]

lemma plat_beam : Plateau (fun i : Hy ι => BeamSpec (d i) (φ i) (A i)) := by
  plateau [plat_phase, plat_amp, plat_tiny]

lemma plat_packet (α : Hy (ι → ℝ)) (h : Hy (ι → CField)) :
    Plateau (fun i : Hy ι => PacketSpec (α i) (d i) (φ i) (A i) (h i)) := by
  plateau [plat_phase, plat_amp, plat_grade, plat_tiny]

end

/-! ## Hyperfinite sums -/

section

variable {ι E F : Type} [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Hy (Finset ι)}

theorem jet_fsum {β : Budget} {k : Hy ℕ} {A : Hy (ι → ℝ)}
    {f : Hy (ι → E → F)} {x : Hy E}
    (h : ∀ i : Hy ι, Ev (i ∈ s) → JetAt β k (A i) (f i) x) :
    JetAt β k (∑ i ∈ s, |A i|) (∑ i ∈ s, f i) x := by
  obtain ⟨C, hc, _, bound⟩ := β.uniform (· ∈ s) (fun i => jnorm k (f i) x) A
        (fun i hi => (h i hi).bound)
  have cd : Ev (∀ i ∈ s, ContDiffAt ℝ k (f i) x) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).cd
  refine JetAt.of_bound (B:= C * ∑ i ∈ s, |A i|) (by ugrow [β.bound_one.mpr hc]) ?_
  filter_upwards [cd, bound] with j h u
  rw [Finset.mul_sum]
  exact ⟨by simpa only [← Finset.sum_apply] using ContDiffAt.sum h, (jnorm_sum h).trans
      (Finset.sum_le_sum fun i hi => (le_abs_self _).trans (u i hi))⟩

variable [Zoom] {f : Hy (ι → V 4 → F)} {x : Hy (V 4)}

theorem Grade.fsum_weights {δ : Hy ℝ} {A : Hy (ι → ℝ)}
    (h : ∀ i : Hy ι, Ev (i ∈ s) → Grade δ (A i) (f i) x) :
    Grade δ (∑ i ∈ s, |A i|) (∑ i ∈ s, f i) x := by
  intro k
  refine (jet_fsum (f := fun i y => f i (x + (δ * rad x) • y)) (fun i hi => h i hi k)).congr ?_
  exact .of_forall
    (by intro; simp only [Finset.sum_apply]; filter_upwards with y; rw [Finset.sum_apply])

theorem Grade.fsum {δ A : Hy ℝ} (card : ↑(s.card) ≲[subp] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → Grade δ A (f i) x) :
    Grade δ A (∑ i ∈ s, f i) x :=
  (Grade.fsum_weights (A := fun _ => A) h).mono (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ugrow [card])

theorem TinyJet.fsum [Depth] (card : ↑(s.card) ≲[subp] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → TinyJet (f i) x) :
    TinyJet (∑ i ∈ s, f i) x :=
  fun n => Grade.fsum card fun i hi => h i hi n

end

theorem small_index_set {β : Budget} {P : Hy (ℤ → Prop)} {center : Hy ℝ}
    (h : ∀ i : Hy ℤ, Ev (P i) → ↑i - center ≲[β] 1) :
    ∃ s : Hy (Finset ℤ), ↑(s.card) ≲[β] 1 ∧ Ev (∀ i, P i → i ∈ s) := by
  obtain ⟨C, hc, hp, h⟩ := β.uniform P (fun i => i - center) (fun _ => 1) h
  simp only [abs_one, mul_one] at h
  let lo : Hy ℤ := ⌊center - C⌋
  let hi : Hy ℤ := ⌈center + C⌉
  let s : Hy (Finset ℤ) := Finset.Icc lo hi
  have size : Ev (0 ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ 2 * C + 3) := by
    filter_upwards [hp] with i p
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have le : lo ≤ hi := Int.cast_le (R := ℝ) |>.mp ((Int.floor_le _).trans
      ((show center - C ≤ center + C by linarith only [p]).trans (Int.le_ceil _)))
    have e : (s.card : ℝ) = (hi : ℝ) + 1 - lo := by
      exact_mod_cast Int.card_Icc_of_le lo hi (by omega)
    rw [e]
    linarith only [Int.lt_floor_add_one (center - C), Int.ceil_lt_add_one (center + C)]
  refine ⟨s, by ugrow [size, β.bound_one.mpr hc], ?_⟩
  filter_upwards [h] with j h i p
  obtain ⟨a, b⟩ := abs_le.mp (h i p)
  refine Finset.mem_Icc.mpr ⟨(Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans ?_),
      (Int.cast_le (R := ℝ)).mp (le_trans ?_ (Int.le_ceil _))⟩ <;> linarith only [a, b]

/-! ## Echo sums -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sum over echoes; used for inputs on a finite log-band.
Zero value at puncture follows when input has that convention. -/
def replay (p : ℕ) (f : V 4 → E) (x : V 4) : E :=
  ∑' i : ℤ, f (dy (i * p) x)

omit [NormedSpace ℝ E] in
theorem echo_replay (p : ℕ) (f : V 4 → E) : Echo p (replay p f) := by
  intro x
  simpa only [replay, ← dy_add, Equiv.coe_addRight, add_mul, one_mul]
      using (Equiv.addRight (1 : ℤ)).tsum_eq (fun i => f (dy (i * p) x))

variable {p : ℕ} {f : V 4 → E} {x : V 4} {s t : Finset ℤ}

omit [NormedSpace ℝ E] in
theorem replay_zero (h : f 0 = 0) : replay p f 0 = 0 := by
  simp [replay, h]

def CoverAt (p : ℕ) (f : V 4 → E) (x : V 4) (s : Finset ℤ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ i, dy (i * p) y ∈ tsupport f → i ∈ s

namespace CoverAt

theorem germ (h : CoverAt p f x s) :
    replay p f =ᶠ[𝓝 x] ∑ i ∈ s, scroll (i * p) f := by
  filter_upwards [h] with y hy
  rw [replay, tsum_eq_sum (s := s), Finset.sum_apply]
  rfl
  exact fun i hi => image_eq_zero_of_notMem_tsupport (mt (hy i) hi)

omit [NormedSpace ℝ E] in
theorem shrink (h : CoverAt p f x s)
    (ht : ∀ i, dy (i * p) x ∈ tsupport f → i ∈ t) :
    CoverAt p f x t := by
  have e : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, dy (i * p) y ∈ tsupport f → i ∈ t := by
    rw [eventually_all_finset]
    intro i _
    by_cases hi : i ∈ t
    · exact .of_forall fun _ _ => hi
    have k := (contDiff_dy (m := 0) (i * p)).continuous.continuousAt.eventually
        ((isClosed_tsupport f).isOpen_compl.mem_nhds (mt (ht i) hi))
    exact k.mono fun _ hy m => (hy m).elim
  filter_upwards [h, e] with y h e i hi using e i (h i hi) hi

theorem clean (h : CoverAt p f x s)
    (hc : ∀ i : ℤ, i ≠ 0 → dy (i * p) x ∉ tsupport f) :
    replay p f =ᶠ[𝓝 x] f := by
  have k := (h.shrink (t := {0}) (fun i hi => Finset.mem_singleton.mpr
        (by_contra fun e => hc i e hi))).germ
  filter_upwards [k] with y hy
  simpa [scroll_apply] using hy

theorem quiet (h : CoverAt p f x s)
    (hc : ∀ i : ℤ, dy (i * p) x ∉ tsupport f) :
    replay p f =ᶠ[𝓝 x] 0 := by
  simpa using (h.shrink (t := ∅) (fun i hi => (hc i hi).elim)).germ

end CoverAt

theorem linear_sum {ι F : Type} [AddCommGroup F] [Module ℝ F] {k : ℕ∞ω}
    {D : (V 4 → E) → F} (h : Gravity.Linear k D)
    {s : Finset ι} {u : ι → V 4 → E} (hu : ∀ i ∈ s, IsCd k (u i)) :
    D (∑ i ∈ s, u i) = ∑ i ∈ s, D (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    have hus := fun j (hj : j ∈ s) => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add (hu i (by simp)) (.sum hus), ih hus]

theorem cd_scroll {k : ℕ∞ω} (h : IsCd k f) (j : ℤ) : IsCd k (scroll j f) :=
  ⟨by rw [scroll_apply, dy_of_zero, h.at_zero],
      fun hx => (h.contDiffAt ((dy_eq_zero j).not.mpr hx)).comp _ (contDiff_dy j).contDiffAt⟩

theorem rj2_scroll (f : V 4 → E) (j : ℤ) :
    rj2 (scroll j f) = scroll j (rj2 f) :=
  rj2_dilate (by positivity) _

theorem CoverAt.jet (h : CoverAt p f x s) (hf : IsCd 2 f) :
    rj2 (replay p f) =ᶠ[𝓝 x] ∑ i ∈ s, scroll (i * p) (rj2 f) := by
  simp_rw [← rj2_scroll, ← linear_sum rj2_linear (fun i _ => cd_scroll hf (i * p))]
  exact h.germ.eventually_nhds.mono fun _ e => rj2_congr e

theorem echo_scroll (h : Echo p f) (i : ℤ) : scroll (i * p) f = f :=
  funext (h.int_mul i)

theorem gravLin_sheet {g : Fabric} (hg : Echo p g) (f : Fabric) (i : ℤ) :
    gravLin g (scroll (i * p) f) = scroll (i * p) (gravLin g f) := by
  conv => lhs; rw [← echo_scroll hg i]
  exact gravLin_dilate (by positivity) _ _

theorem CoverAt.grav {g f : Fabric} (h : CoverAt p f x s) (hf : IsCd 2 f) (hg : Echo p g) :
    gravLin g (replay p f) =ᶠ[𝓝 x] ∑ i ∈ s, scroll (i * p) (gravLin g f) := by
  simp_rw [← gravLin_sheet hg, ← linear_sum (gravLin_linear g) (fun i _ => cd_scroll hf (i * p))]
  exact h.germ.eventually_nhds.mono fun _ e => gravLin_congr .rfl e

theorem region_dy {α : ℝ} (h : x ∈ region α) (j : ℤ) : dy j x ∈ region α := by
  refine ⟨(dy_eq_zero _).not.mpr h.1, ?_⟩
  rw [lat, rad_dy, dy, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (by positivity)]
  exact h.2

end

/-! ## Estimates across echoes -/

section

variable {E : Type} [NormedAddCommGroup E] [Zoom]

/-- Support in a log-band of subpower size (only tests on X). -/
def Shelf (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ X) → Ev (x ∈ tsupport f) → ell x ≲[subp] 1

namespace Shelf

variable {p : Hy ℕ} {f : Hy (V 4 → E)}

theorem cover (hf : Shelf f) (hp : Ev (0 < p)) (a b : Hy ℝ) (hb : b ≲[subp] 1) :
    ∃ s : Hy (Finset ℤ), ↑(s.card) ≲[subp] 1 ∧
        Ev (∀ x ∈ X, |ell x - a| ≤ b → CoverAt p f x s) := by
  let P : Hy (ℤ→Prop) := fun i => ∃ x ∈ X, |ell x - a| < b + 1 ∧ dy (i * p) x ∈ tsupport f
  have bd (i : Hy ℤ) (h : Ev (P i)) : ↑i - (-a / Cyl.shift p) ≲[subp] 1 := by
    obtain ⟨x, h⟩ := ev_exists.mp h
    have k := hf _ (h.left.mono ((dy_eq_zero _).not.mpr ·)) h.right.right
    have e : Ev (Real.log 2 ≤ Cyl.shift p ∧
      ↑i - (-a / Cyl.shift p) = (ell (dy (i * p) x) - (ell x - a)) / Cyl.shift p) := by
      filter_upwards [hp, h.left] with j hp hx
      have pos := Real.log_pos (show (1 : ℝ)<2 by norm_num)
      have le : Real.log 2 ≤ Cyl.shift p :=
        le_mul_of_one_le_left pos.le (by exact_mod_cast (show 1 ≤ p from hp))
      refine ⟨le, ?_⟩
      rw [ell_dy hx, shift_mul, (eq_div_iff (pos.trans_le le).ne'), sub_mul,
        div_mul_cancel₀ _ (pos.trans_le le).ne']
      ring
    ugrow [e, k, h.right.left, hb, show Ev (0 < Real.log 2) from
      .of_forall (Real.log_pos (by norm_num))]
  obtain ⟨s, c, h⟩ := small_index_set bd
  refine ⟨s, c, ?_⟩
  filter_upwards [h] with j h x hx ex
  have k := ((contDiffAt_ell (m := 0) hx).continuousAt.sub (continuousAt_const (y := a))).abs
  filter_upwards [isOpen_X.mem_nhds hx, k.eventually
    (gt_mem_nhds (ex.trans_lt (lt_add_one _)))] with y hy ey i hi
  exact h i ⟨y, hy, ey, hi⟩

variable [NormedSpace ℝ E]

/-- On any one dyadic annulus, replay is just the sum over a subpower
set of echo indices. -/
theorem annulus (hf : Shelf f) (hp : Ev (0 < p)) (j : Hy ℤ) :
    ∃ s : Hy (Finset ℤ), ↑(s.card) ≲[subp] 1 ∧
        Ev (∀ x : V 4, rad x ∈ Set.Icc (1 / 256) 1 →
            replay p f =ᶠ[𝓝 (dy j x)] ∑ i ∈ s, scroll (i * p) f) := by
  obtain ⟨s, c, h⟩ := hf.cover hp (Cyl.shift j) (-Real.log (1 / 256)) (by ugrow [])
  refine ⟨s, c, ?_⟩
  filter_upwards [h] with k h x hx
  have pos : 0 < rad x := lt_of_lt_of_le (by norm_num) hx.1
  have m := rad_pos_iff.mp pos
  refine (h _ ((dy_eq_zero _).not.mpr m) ?_).germ
  rw [ell_dy m, add_sub_cancel_right, ell, abs_of_nonpos]
  · exact neg_le_neg (Real.log_le_log (by norm_num) hx.1)
  exact Real.log_nonpos pos.le hx.2

variable {x : Hy (V 4)}

omit [NormedSpace ℝ E] in
theorem atPoint (hf : Shelf f) (hp : Ev (0 < p)) (hx : Ev (x ∈ X)) :
    ∃ s : Hy (Finset ℤ), ↑(s.card) ≲[subp] 1 ∧ Ev (CoverAt p f x s) := by
  obtain ⟨s, c, h⟩ := hf.cover hp (ell x) 0 (by ugrow [])
  exact ⟨s, c, (h.and hx).mono fun t => t.1 _ t.2 (by simp)⟩

theorem clean (hf : Shelf f) (hp : Ev (0 < p)) (hx : Ev (x ∈ X))
    (hc : Ev (∀ i : ℤ, i ≠ 0 → dy (i * p) x ∉ tsupport f)) :
    Ev (replay p f =ᶠ[𝓝 x] f) := by
  obtain ⟨_, _, h⟩ := hf.atPoint hp hx
  exact (h.and hc).mono fun z => z.1.clean z.2

theorem quiet (hf : Shelf f) (hp : Ev (0 < p)) (hx : Ev (x ∈ X))
    (hc : Ev (∀ i : ℤ, dy (i * p) x ∉ tsupport f)) :
    Ev (replay p f =ᶠ[𝓝 x] 0) := by
  obtain ⟨_, _, h⟩ := hf.atPoint hp hx
  exact (h.and hc).mono fun z => z.1.quiet z.2

theorem cd (hf : Shelf f) (hp : Ev (0 < p)) {k : Hy ℕ∞ω} (hcd : Ev (IsCd k f)) :
    Ev (IsCd k (replay p f)) := by
  have h : Ev (∀ x ∈ X, ContDiffAt ℝ k (replay p f) x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨s, _, h⟩ := hf.atPoint hp hx
    filter_upwards [hx, h, hcd] with i hx h c
    exact ((IsCd.sum (fun _ _ => cd_scroll c _)).contDiffAt hx).congr_of_eventuallyEq h.germ
  exact (h.and hcd).mono fun z => ⟨replay_zero z.2.at_zero, fun hx => z.1 _ hx⟩

end Shelf

variable [NormedSpace ℝ E] {x : Hy (V 4)} {f : Hy (V 4 → E)}

protected theorem Grade.scroll {j : Hy ℤ} {δ A : Hy ℝ}
  (h : Grade δ A f (dy j x)) : Grade δ A (scroll j f) x := by
  unfold Grade at *
  simp_rw [scroll_apply]
  have e : ∀ [UIdx], ∀ y : V 4,
        dy j (x + (δ * rad x) • y) = dy j x + (δ * rad (dy j x)) • y := by
            intros; rw [rad_dy, dy, smul_add, smul_smul, mul_left_comm]; rfl
  simp_rw [e]
  exact h

protected theorem TinyJet.scroll [Depth] {j : Hy ℤ}
  (h : TinyJet f (dy j x)) : TinyJet (scroll j f) x :=
  fun n => (h n).scroll

theorem Shelf.grade {p : Hy ℕ} (hf : Shelf f) (hp : Ev (0 < p)) (hx : Ev (x ∈ X))
    {δ A : Hy ℝ} (h : ∀ i : Hy ℤ, Grade δ A f (dy (i * p) x)) :
    Grade δ A (replay p f) x := by
  obtain ⟨s, c, k⟩ := hf.atPoint hp hx
  exact (Grade.fsum c (fun i _ => (h i).scroll)).congr (k.mono CoverAt.germ)

theorem Shelf.residual [Depth] {p : Hy ℕ} {g f : Hy Fabric} {α : Hy ℝ}
    (hf : Shelf f) (hp : Ev (0 < p)) (hc : Ev (IsCd 2 f)) (he : Ev (Echo p g))
    (h : ∀ y : Hy (V 4), Ev (y ∈ region α) → TinyJet (gravLin g f) y)
    (hx : Ev (x ∈ region α)) :
    TinyJet (gravLin g (replay p f)) x := by
  obtain ⟨s, c, k⟩ := hf.atPoint hp (hx.mono fun z => z.1)
  refine (TinyJet.fsum (f := fun i => scroll (i * p) (gravLin g f)) c ?_).congr ?_
  · exact fun i _ => (h _ (hx.mono fun z => region_dy z _)).scroll
  · filter_upwards [k, hc, he] with i k c e using k.grav c e
end

section

variable [Zoom] [Depth] [Early] [Slow]
  {d : Hy BeamPath} {α : Hy ℝ} {φ : Hy (V 4 → ℂ)} {A h : Hy CField}

theorem OnTube.log_bound {y : Hy (V 4)} (s : OnTube d y) : ell y ≲[subp] 1 := by
  unfold ell
  have e : Ev (-(rad y)⁻¹ ≤ Real.log (rad y) ∧ Real.log (rad y) ≤
        rad y / ((1+|d.lo|) * (1+|d.hi|)) + (Real.log (1+|d.lo|) + Real.log (1+|d.hi|))) := by
    filter_upwards [s.pos] with i p
    constructor
    · rw [neg_le, ← Real.log_inv]
      exact Real.log_le_self (by positivity)
    · rw [← sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity),
        ← Real.log_div p.ne' (by positivity)]
      exact Real.log_le_self (by positivity)
  ugrow [s.data.left, s.data.right_log, s.radius, s.pos, s.time.mono (fun k => k.1),
    s.time.mono (fun k => k.2), e]

namespace PacketSpec

variable (pk : PacketSpec α d φ A h) (dta : Input d)
include pk dta

theorem tube {y : Hy (V 4)} (hy : Ev (y ∈ tsupport h)) :
    OnTube d y := by
  refine ⟨dta, ?_⟩
  filter_upwards [pk.support, hy, pitch_mono (show (0.33 : ℝ) ≤ 0.49995 by norm_num)] with i k m e
  exact tube_mono _ e (k m)

theorem shelf : Shelf h :=
  fun _ _ hy => (pk.tube dta hy).log_bound

theorem cd (n : ℕ) : Ev (IsCd n h) := by
  have z : Ev ((0 : V 4) ∉ tsupport h) := ev_not.mpr fun t => by
      obtain ⟨_, k⟩ := (pk.tube dta t).mem.exists_point
      exact k rfl
  have c : Ev (∀ x ∈ X, ContDiffAt ℝ n h x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (pk.jet hx).cd (.r_small hx) n
  exact (z.and c).mono fun k => ⟨image_eq_zero_of_notMem_tsupport k.1, k.2 _⟩

end PacketSpec
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
