module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Lyric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.ClearanceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Relay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Stability

/-!
# Beacon signals at strict ends and along tracking

## Signals across strict-sheet comparisons

Xc5: persistence of anchor clearance. Implementation of
`Geometry.ClearanceAPI`. We are given the strict edge comparison and
projective C¹ comparison in corrected coordinates. No regularity
of the correction is required uniformly in horizontal derivatives.

A small variant for the clearance of very close post-points: from an
infinitesimal **positive** gap follow a projecting ray *backward* until a
larger gap is obtained. This uses the same contact estimate as in graph
transform. If there were an unserved point, we could take such a point of
close to largest gap among all unserved points; this gap must be
infinitesimal (by clearance of window models). The earlier point the ray
finds must then be served, a contradiction.

For timelike stability on the chamber and path chaining we can reuse the
same tools as in tracking through the splice (`Attach.Beacon.Radio`).

## Signal tests in the rolled expansion

We then show how tracking the pilot yields the tests of `Shines`. These are
used later for validating the crease after the caps have been attached.

* Through the long plateau and corridor: the pilot is followed by
  `Tracking.fills` (in `Attach.Beacon.Relay`; tangent kick,
  trapping and slow march with relay allowed; Id3).
* `Tracking.lights`: on entering the end modeled on the anchor,
  use its clearance for the markers near the seam and for early
  exclusion. A global Flash handles the rest of the corridor (without
  markings). For arrivals from the low band too late to use Flash,
  use that they can still connect to pre markers on the seam.
* For Room/no-trap applications strengthen both tests: include Room
  itself through the playback chamber, and for points late in that
  chamber verify `Beam.late`. For the latter, consider a limiting
  point in the strict model: if post, use clearance; otherwise it has
  a causal arrival on or below the edge (`slide`), and we can follow
  to a nearby marker. See `Tracking.later`.
* Finally `Wiring`: assembling this tracking from the Lyric and
  the splice. Implements `Attach.Beacon.TrackAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped RealArith

section
namespace Geometry

open Set Filter World Bichar Attach.Beacon.Radio Ultra
open scoped Topology FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

namespace ClearanceProof

/-! ## Boxing up the pre/post estimates -/

section

variable {g : Met} {h : Sheet} {P ε D t : ℝ} {x y : V 3}

abbrev level (h : Sheet) (t : ℝ) (y : V 3) := h.gap (tx t y)

/-- Negative and positive band tests. -/
def Tests (g : Met) (h : Sheet) (x : V 3) (ε D t : ℝ) (y : V 3) : Prop :=
  (level h t y ≤ -ε → ¬ History g (t-D) t y) ∧
  (ε ≤ level h t y → I g (t-D) x t y)

lemma clearance_iff :
    Clearance g h.gap x ↔
      Vertical g x ∧ ∀ ε : ℝ, 0 < ε → ∃ D > 0, ∀ t, ∀ y ∈ annulus, Tests g h x ε D t y := by
  constructor
  · intro hc
    refine ⟨hc.vertical, fun ε he => ?_⟩
    obtain ⟨D, hD, H⟩ := hc.bands ε he
    refine ⟨D, hD, fun t y hy => ?_⟩
    have L := H (tx t y) (at_tx.mpr hy)
    refine ⟨?_, L.2⟩
    rintro hn ⟨_, hj⟩
    have hh := L.1 hn _ hj
    rw [tx_zero, tx_zero] at hh
    rarith [hh]
  · rintro ⟨v, T⟩
    refine ⟨v, fun ε he => ?_⟩
    obtain ⟨D, hD, H⟩ := T ε he
    refine ⟨D, hD, fun q hq => ?_⟩
    rw [← tx_sp q]
    specialize H (q 0) (sp q) hq
    refine ⟨?_, H.2⟩
    intro hn p hj
    rw [tx_zero]
    by_contra! hb
    refine H.1 hn (History.shorten (s := p 0) ⟨sp p, ?_⟩ (by rarith [hb]) (by rarith [hD]))
    rw [J, tx_sp]
    exact hj

lemma level_eq (h : Sheet) (t : ℝ) (y : V 3) :
    level h t y = rad y - h.r t (angle y) :=
  h.radGraph.gap_tx ..

lemma level_shift (h : Sheet) (a t : ℝ) (y : V 3) :
    level (h.shift a) t y = level h (t+a) y := by
  rw [level_eq, level_eq]; rfl

lemma test_shift [Lor.PathTheory] (a : ℝ) :
    Tests (shift a g) (h.shift a) x ε D t y ↔ Tests g h x ε D (t+a) y := by
  rw [Tests, Tests, level_shift, History.shifted_iff, I.shifted_iff,
    show t-D+a = t+a-D by rarith]

lemma time_shift (a : ℝ) :
    (Lor.ofSlice (shift a g)).time (tx t x) (tx 1 0) ↔
      (Lor.ofSlice g).time (tx (t+a) x) (tx 1 0) := by
  rw [← Sheet.tx_translate]
  rfl

lemma move [Lor.PathTheory] (hc : Clearance g h.gap x) (a : ℝ) :
    Clearance (shift a g) (h.shift a).gap x := by
  rw [clearance_iff] at *
  refine ⟨⟨hc.1.mem, fun t => (time_shift _).mpr (hc.1.time _)⟩, fun ε he => ?_⟩
  obtain ⟨D, hD, H⟩ := hc.2 _ he
  exact ⟨D, hD, fun _ _ hy => (test_shift _).mpr (H _ _ hy)⟩

lemma ann_ne_zero (hy : y ∈ annulus) : y ≠ 0 :=
  rad_pos_iff.mp (rim_pos.trans_le hy.1)

def AllServed (g : Met) (h : Sheet) (x : V 3) :=
  ∀ t, ∀ y ∈ annulus, 0 < level h t y → Served g x (tx t y)

/-- Making the delay uniform on bands, by compactness and periodicity.
Use finite past on the negative band and pointwise accessibility on the
positive band; histories have closed limits, and Chron persists. -/
lemma clear [Lor.PathTheory] [TubeAPI]
    (setup : Venue g) (edge : h.Edge g rim stop) (per : h.Periodic g P)
    (vertical : Vertical g x) (serve : AllServed g h x) :
    Clearance g h.gap x := by
  rw [clearance_iff]
  refine ⟨vertical, fun ε he => ?_⟩
  suffices ∃ D > 0, ∀ t ∈ Icc 0 P, ∀ y ∈ annulus, Tests g h x ε D t y by
    obtain ⟨D, hD, H⟩ := this
    refine ⟨D, hD, fun t y hy => ?_⟩
    obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico per.pos t 0).exists
    rw [zero_add] at hn
    rw [← sub_add_cancel t (n • P), ← test_shift, Sheet.shift_zsmul per.sheet,
      Sheet.regionShift_zsmul per.metric]
    exact H _ ⟨hn.1, hn.2.le⟩ y hy
  -- An unlimited delay will surely work.
  let d : Hy ℝ := ↑UIdx.index
  have hD : Near atTop d :=
    (near_atTop.mpr ev_index).map tendsto_natCast_atTop_atTop
  suffices H : Ev (∀ t ∈ Icc 0 P, ∀ y ∈ annulus, Tests g h x ε d t y) by
    exact (ev_exists.mpr ⟨d, (hD.ev (eventually_gt_atTop 0)).and H⟩) |> ev_const.mp
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨t₀, -, T⟩ := near_of_isCompact isCompact_Icc ht
  obtain ⟨y₀, hy₀, Y⟩ := near_of_isCompact isCompact_annulus hy
  have hg : ContinuousAt h.gap (tx t₀ y₀) :=
    (edge.radGraph_reg.cd_gap trivial (by rw [sp_tx]; exact ann_ne_zero hy₀)).continuousAt
  have hl : Near (𝓝 (level h t₀ y₀)) (level h t y) :=
    hg.tendsto.comp (Attach.Beacon.Relay.tendsto_tx T.tendsto Y.tendsto)
  have early (s : ℝ) : Ev (t-d < s) :=
    (T.ev (gt_mem_nhds (show t₀ < t₀ + 1 by rarith)) |>.and
      (hD.ev (eventually_gt_atTop (t₀ + 1 - s)))).mono fun ⟨ht,hd⟩ => by rarith [ht,hd]
  have echo := setup.echo uf
  unfold Tests
  refine ev_and.mpr ⟨ev_imp.mpr fun hn => ev_not.mpr fun hJ => ?_,
    ev_imp.mpr fun hp => ?_⟩
  · have neg := (le_of_tendsto hl.tendsto hn).trans_lt (neg_lt_zero.mpr he)
    obtain ⟨tmin, hmin⟩ := edge.finite _ neg
    obtain ⟨s, hs⟩ := exists_lt (min tmin t₀)
    have s₁ := hs.trans_le (min_le_left ..)
    have s₂ := hs.trans_le (min_le_right ..)
    have H : History g s t₀ y₀ := by
      refine echo.history tendsto_const_nhds T.tendsto Y.tendsto ?_
      filter_upwards [early s, T.ev (lt_mem_nhds s₂), hJ] with i hle hlt hist
        using hist.shorten hle.le hlt.le
    obtain ⟨_, j⟩ := H
    exact s₁.not_ge (hmin _ j)
  · have pos := he.trans_le (ge_of_tendsto hl.tendsto hp)
    obtain ⟨s, j⟩ := serve _ _ hy₀ pos
    have hj : Ev (I g s x t y) :=
      I.persist j echo tendsto_const_nhds tendsto_const_nhds T.tendsto Y.tendsto
        (ev_const.mpr vertical.mem) hy
    filter_upwards [early s, hj] with i hle hi
    exact (vertical.chron hle).trans hi

end

/-! ## Pull back a ray: the gap amplification estimate -/

section

variable {g : Met} {h : Sheet}

/-- Gap at time t along the ray launched at zero. Its transverse derivative
at the sheet is governed by the contact multiplier. -/
def score (g : Met) (h : Sheet) (t : ℝ) (z : Phase) : ℝ :=
  level h t (pRay g 0 z t).1

lemma score_response (hv : h.Valid g) (t : ℝ) (x : V 3) (v : Phase) :
    h.facing t (h.step g 0 x t) * fderiv ℝ (score g h t) (h.phase 0 x) v =
      h.m g 0 x t * taut (h.phase 0 x) v := by
  let y := h.step g 0 x t
  let e := h.phase 0 x
  let r := phaseD (pRay g) 0 e t
  let out := fun z => tx t (pRay g 0 z t).1
  have inv : pRay g 0 e t = h.phase t y := hv.invariant ..
  have he : out e = h.pt t y := by dsimp only [out]; rw [inv]; rfl
  have hl := hv.lives 0 x t
  have hc := (txCLE 3).hasFDerivAt.comp e
    ((hasFDerivAt_const t e).prodMk (phaseD_deriv hl.p_cd1).fst)
  have hd : HasFDerivAt h.gap (fderiv ℝ h.gap (h.pt t y)) (out e) := by
    rw [he]
    exact ((hv.radGraph_reg.cd_gap_zero trivial (hv.gap_pt ..)).differentiableAt
      (by decide)).hasFDerivAt
  have evol : fderiv ℝ (score g h t) e v =
      fderiv ℝ h.gap (h.pt t y) (tx 0 (r v).1) :=
    DFunLike.congr_fun (hd.comp e hc).fderiv v
  rw [evol, ← hv.conormal t y, Sheet.cov, Bichar.cov, dot_tx_zero, sp_wav, ← inv]
  exact hl.taut_pRay_unit (hv.unit ..) v

/-- At some earlier time the gap response to an outward displacement is
large, by decay of the forward multiplier. -/
lemma score_high [Sheet.RayAPI] (hv : h.Valid g) (hin : h.InShell rim stop)
    (strict : h.Strict g 1 0) {x : V 3} (hx : rad x = 1) :
    ∃ t < 0, 2 < fderiv ℝ (score g h t) (h.phase 0 x) (x, 0) := by
  have hp := hin.face 0 x
  obtain ⟨T, bd⟩ := strict.decay_m (h.facing 0 x / 3) (by rarith [hp])
  let t := min (-1) (-T)
  refine ⟨t, (min_le_left _ _).trans_lt (by rarith), ?_⟩
  have hi : (h.m g 0 x t)⁻¹ ≤ h.facing 0 x / 3 :=
    (hv.raw.m_inv ..).trans_le
      (bd _ _ _ (h.rad_step ..) (by have : t ≤ -T := min_le_right ..; rarith [this]))
  have hm : 3 ≤ h.m g 0 x t * h.facing 0 x := by
    rw [inv_eq_one_div, div_le_div_iff₀ (hv.raw.m_pos ..) (by rarith)] at hi
    rarith [hi]
  let y := h.step g 0 x t
  have hf : h.facing t y ≤ 1 := (dotProduct_le ..).trans_eq (by rw [rad_angle, hv.unit, mul_one])
  apply (mul_lt_mul_iff_right₀ (hin.face t y)).mp
  rw [score_response hv, show taut (h.phase 0 x) (x, 0) = h.facing 0 x by
    rw [Sheet.facing, angle_eq hx]; rfl]
  rarith [hm, hf]

end

/-- Score in corrected shooting data. -/
def correctedScore (g : Met) (c : Corr) (h : Sheet) (t : ℝ) (z : Phase) : ℝ :=
  level h t (pcRay g c 0 z t).1

/-- Repackage assumptions on one window, centered at zero. -/
structure Scene (g : Hy Met) (c : Hy Corr) (h : Hy Sheet)
    (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) (x : V 3) : Prop where
  valid : Ev (h.Valid g)
  valid₀ : h₀.Valid g₀
  inside : h₀.InShell rim stop
  strict : h₀.Strict g₀ 1 0
  clearance : Clearance g₀ h₀.gap x
  echo : Echo uf (fun _ => g) g₀
  through (a : V 3) (t : ℝ) : Through g₀ U 0 (h₀.phase 0 a) t
  weak : Weak uf (fun _ => g) (fun _ => c) g₀ U
  track (t : ℝ) {a : V 3} (ha : rad a = 1) :
    TendsCAt 1 uf (fun _ => (h.corrected c).state) h₀.state (t, a)

variable {g : Hy Met} {c : Hy Corr} {h : Hy Sheet}
  {g₀ : Met} {h₀ : Sheet} {U : Set (V 4)} {x : V 3}

lemma scene [Sheet.RayAPI] [TubeAPI] (setup : Ev (Venue g))
    (edge : Ev (h.Edge g rim stop)) {τ : Hy ℝ}
    (w : ClearanceWindow g c h τ g₀ h₀ U x) :
    Scene (shift τ g) (c.shift τ) (h.shift τ) g₀ h₀ U x where
  valid := edge.mono fun hv => hv.toValid.shift _
  valid₀ := w.valid
  inside := w.inShell
  strict := w.strict
  clearance := w.clearance
  echo := ⟨w.setup, setup.mono fun hg => hg.shifted _, w.metric⟩
  through := w.through 0
  weak := w.weak
  track t _ ha := by
    simp only [← Sheet.corrected_shift]
    exact w.tracks.at_sphere t ha

namespace Scene
open SmoothBranching.Extensions

variable (s : Scene g c h g₀ h₀ U x) {a y₀ : V 3}
include s

lemma track_level (t : ℝ) (hy : y₀ ≠ 0) :
    TendsCAt 1 uf (fun _ => level h t) (level h₀ t) y₀ := by
  simp only [show ∀ h, level h t = fun y => rad y - h.r t (angle y)
    from fun h => funext (level_eq h t)]
  exact (contDiffAt_rad hy).tendsCAt.sub
    ((((tendsCAt_const tendsto_const_nhds).prodMk (contDiffAt_angle hy).tendsCAt).andThen
      (s.track t (rad_angle y₀))).fst)

lemma track_score (t : ℝ) (a : V 3) :
    TendsCAt 1 uf (fun _ => correctedScore g c h t) (score g₀ h₀ t) (h₀.phase 0 a) := by
  have pr : TendsCAt 1 uf (fun _ z => pcRay g c 0 z t)
      (fun z => pRay g₀ 0 z t) (h₀.phase 0 a) :=
    ((tendsCAt_const tendsto_const_nhds).prodMk
      (tendsCAt_id.prodMk (tendsCAt_const tendsto_const_nhds))).andThen
        (s.weak.proj _ (s.through a t))
  have hn : (pRay g₀ 0 (h₀.phase 0 a) t).1 ≠ 0 := by
    rw [s.valid₀.invariant]
    exact s.valid₀.phase_ne _ _
  exact pr.fst.andThen (s.track_level t hn)

/-- Perturbed rays with corrected launch near that of the generator.
They exist and stay over the annulus. -/
lemma ray_over {z : Hy Phase} (hz : Near (𝓝 (h₀.phase 0 a)) z) (t : ℝ) :
    Ev (Through g hall 0 (c.undress 0 z) t) := by
  have hu : Near (𝓝 (h₀.phase 0 a)) (c.undress 0 z) :=
    s.weak.corr.tendsto_undress (s.through a t).start (s.valid₀.p_ne _ _)
      tendsto_const_nhds hz.tendsto
  refine ev_prod_iff.mp (s.weak.eventually_through_sets
    (s.through a t) (W := fun _ => hall) ?_) (0, c.undress 0 z, t)
      (tendsto_const_nhds.prodMk_nhds (hu.tendsto.prodMk_nhds tendsto_const_nhds))
  intro u _
  apply tendsto_snd.eventually
  have hr : Continuous (fun q : V 4 => rad (sp q)) :=
    continuous_rad.comp (spCLM 3).continuous
  have hi : rad (sp (event g₀ 0 (h₀.phase 0 a) u)) ∈ Ioo rim stop := by
    rw [event, sp_tx]
    change rad (pRay g₀ 0 (h₀.phase 0 a) u).1 ∈ _
    rw [s.valid₀.invariant, s.valid₀.rad_phase]
    exact s.inside.bounds ..
  exact hr.continuousAt (Icc_mem_nhds hi.1 hi.2)

variable {A : Hy (V 3)}

lemma lift (ha : rad a = 1) (hA : Near (𝓝 a) A) :
    Near (𝓝 (h₀.phase 0 a)) ((h.corrected c).phase 0 A) := by
  have state := (s.track 0 ha).tendsto_apply (tendsto_const_nhds.prodMk_nhds hA.tendsto)
  have H := (Sheet.cd_toPhase (k := 0) ha _).continuousAt.tendsto.comp
    (hA.tendsto.prodMk_nhds state)
  exact H

/-- Shooting from the (perturbed) corrected sheet gives zero score *exactly*. -/
lemma score_zero [Sheet.RayAPI] (ha : rad a = 1) (hA : Near (𝓝 a) A) (t : ℝ) :
    Ev (correctedScore g c h t ((h.corrected c).phase 0 A) = 0) := by
  have hp : Near (𝓝 (h₀.pt 0 a)) (h.pt 0 A) :=
    Attach.Beacon.Relay.tendsto_tx tendsto_const_nhds (s.lift ha hA).tendsto.fst_nhds
  have hr : Ev (c.Regular 1 (h.pt 0 A)) := ev_prod_iff.mp
    (s.weak.corr.eventually_regular _ (s.through a t).start) _ hp
  filter_upwards [s.valid, hr] with i hv hc
  rw [correctedScore, Sheet.corrected_phase,
    Sheet.RayAPI.base_pc (hv.lives ..) hc.self_of_nhds.1, hv.invariant]
  exact hv.gap_pt ..

variable {y : Hy (V 3)}

/-- A point with infinitesimal positive gap can be reached from a point
of more than twice the gap. Take a corrected initial phase on the sheet,
then displace it out to the point holding corrected momentum fixed;
the resulting ray, traced for a standard negative time, gives the
earlier point. Use score comparison to first order. -/
lemma amplify [Sheet.RayAPI] [Lor.PathTheory]
    (hp : Ev (0 < level h 0 y)) (hz : Near (𝓝 (0 : ℝ)) (level h 0 y)) :
    Ev (∃ t u, J g t u 0 y ∧ 2 * level h 0 y < level h t u) := by
  let d : Hy ℝ := level h 0 y
  let A : Hy (V 3) := angle y
  let e : Hy Phase := (h.corrected c).phase 0 A
  let v : Hy Phase := (A, 0)
  let z : Hy Phase := e + d • v
  have pos [UIdx] : z.1 = y := by
    change ((h.corrected c).phase 0 (angle y)).1 + level h 0 y • angle y = y
    rw [Sheet.phase_fst, angle_angle, ← add_smul, level_eq]
    change (h.r 0 (angle y) + _) • _ = _
    rw [add_sub_cancel, rad_smul_angle]
  -- Limits of these shooting parameters.
  obtain ⟨a, ha, hA⟩ := Sheet.near_angle (show Ev (rad A = 1) from
    .of_forall fun {_} => rad_angle _)
  have he : Near (𝓝 (h₀.phase 0 a)) e := s.lift ha hA
  have hv : Near (𝓝 ((a, 0) : Phase)) v := hA.tendsto.prodMk_nhds tendsto_const_nhds
  have hshoot : Near (𝓝 (h₀.phase 0 a)) z := by
    have tend := he.tendsto.add (hz.tendsto.smul hv.tendsto)
    rwa [zero_smul, add_zero] at tend
  have hne : Near (𝓝[≠] (0 : ℝ)) d :=
    tendsto_nhdsWithin_iff.mpr ⟨hz.tendsto, hp.mono fun p => p.ne'⟩
  -- Choose the time and use its strict margin for the slope.
  obtain ⟨t, ht, hhigh⟩ := score_high s.valid₀ s.inside s.strict ha
  have hevent : Ev (2 < d⁻¹ • (correctedScore g c h t z - correctedScore g c h t e)) :=
    ((s.track_score t a).tendsto_slope he.tendsto hv.tendsto hne.tendsto).eventually
      (lt_mem_nhds hhigh)
  filter_upwards [s.ray_over hshoot t, s.score_zero ha hA t, hevent, hp] with i path zero sl p
  have j := upstream ht.le path
  rw [show (c.undress 0 z).1 = y from pos] at j
  refine ⟨_, _, j, ?_⟩
  rw [show correctedScore g c h t e = 0 from zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
    at sl
  exact (lt_div_iff₀ p).mp sl

lemma vertical :
    Ev ((Lor.ofSlice g).time (tx 0 x) (tx 1 0)) := by
  have mem : tx 0 x ∈ hall := at_tx.mpr s.clearance.vertical.mem
  obtain ⟨_, hu, _, hw, h⟩ := window_time (regular_cont s.echo.venue.regular) s.echo.lim
    mem (s.clearance.vertical.time 0)
  exact h.mono fun _ hi => hi _ ⟨mem_of_mem_nhds hu, mem⟩ _ (mem_of_mem_nhds hw)

/-- If the standard point is in the open post-region we can already
reach the perturbed point (from the beacon). -/
lemma send [TubeAPI] (hy₀ : y₀ ∈ annulus) (hy : Near (𝓝 y₀) y)
    (m : Ev (y ∈ annulus)) (hp : 0 < level h₀ 0 y₀) :
    Ev (Served g x (tx 0 y)) := by
  obtain ⟨t, j⟩ := s.clearance.served (at_tx.mpr hy₀) hp
  have hi : Ev (I g t x 0 y) :=
    I.persist j s.echo tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hy.tendsto
      (ev_const.mpr s.clearance.vertical.mem) m
  exact hi.mono fun h => ⟨_, h⟩

end Scene

/-- Inductive step for serving a post point. -/
def Step (g : Met) (h : Sheet) (x : V 3) (τ : ℝ) (y : V 3) : Prop :=
  Served g x (tx τ y) ∨ ∃ t u, J g t u τ y ∧ 2 * level h τ y < level h t u

variable [TubeAPI] [Lor.PathTheory]

lemma Scene.step [Sheet.RayAPI] (s : Scene g c h g₀ h₀ U x)
    {y : Hy (V 3)} (m : Ev (y ∈ annulus)) (hp : Ev (0 < level h 0 y)) :
    Ev (Step g h x 0 y) := by
  obtain ⟨y₀, hy₀, hy⟩ := near_of_isCompact isCompact_annulus m
  have near := (s.track_level 0 (ann_ne_zero hy₀)).uf_near hy
  rcases (ge_of_tendsto near.tendsto (hp.mono fun p => p.le)).eq_or_lt with he | hp₀
  · rw [← he] at near
    exact (s.amplify hp near).mono Or.inr
  · exact (s.send hy₀ hy m hp₀).mono Or.inl

/-! ## Concluding clearance -/

section
variable {g : Met} {h : Sheet} {τ : ℝ} {y : V 3}

omit [TubeAPI] in
lemma Step.unshift (hs : Step (shift τ g) (h.shift τ) x 0 y) :
    Step g h x τ y := by
  rcases hs with ⟨s, i⟩ | ⟨t, u, j, l⟩
  · left
    refine ⟨s+τ, ?_⟩
    simpa only [zero_add] using I.shifted_iff.mp i
  · right
    rw [J.shifted_iff, zero_add] at j
    rw [level_shift, level_shift, zero_add] at l
    exact ⟨_, _, j, l⟩

omit [Lor.PathTheory] in
lemma serve (setup : Venue g) (edge : h.Edge g rim stop)
    (step : ∀ t, ∀ y ∈ annulus, 0 < level h t y → Step g h x t y) :
    AllServed g h x := by
  intro t y m hp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (stop / level h t y) one_lt_two
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing t y with
  | zero =>
    rw [pow_zero, one_mul, level_eq] at hn
    exact False.elim (hn.not_ge ((sub_le_self _ (edge.pos ..).le).trans m.2))
  | succ n ih =>
    rcases step t y m hp with ok | ⟨s, u, j, hl⟩
    · exact ok
    have pos : 0 < level h s u := (mul_pos two_pos hp).trans hl
    rw [pow_succ, mul_assoc] at hn
    have h' := hn.trans (mul_lt_mul_of_pos_left hl (pow_pos two_pos n))
    obtain ⟨_, i⟩ := ih s u j.left pos h'
    exact ⟨_, setup.push.left i j⟩

end

lemma tracks [Sheet.RayAPI] {P : Hy ℝ}
    (setup : Ev (Venue g))
    (edge : Ev (h.Edge g rim stop)) (per : Ev (h.Periodic g P))
    (compare : ∀ τ : Hy ℝ, ∃ g₀ h₀ U, ClearanceWindow g c h τ g₀ h₀ U x) :
    Ev (Clearance g h.gap x) := by
  have mem : x ∈ annulus := by
    obtain ⟨_, _, _, w⟩ := compare 0
    exact w.clearance.vertical.mem
  have vertical : Ev (Vertical g x) := by
    suffices ht : Ev (∀ τ, (Lor.ofSlice g).time (tx τ x) (tx 1 0)) from
      ht.mono fun h => ⟨mem, h⟩
    refine ev_forall.mpr fun τ => ?_
    obtain ⟨_, _, _, w⟩ := compare τ
    simpa only [time_shift, zero_add] using (scene setup edge w).vertical
  have step : Ev (∀ τ, ∀ y ∈ annulus, 0 < level h τ y → Step g h x τ y) := by
    refine ev_forall.mpr fun τ => ev_forall.mpr fun y => ev_imp.mpr fun m => ev_imp.mpr fun p => ?_
    obtain ⟨_, _, _, w⟩ := compare τ
    have hp : Ev (0 < level (h.shift τ) 0 y) := by
      simpa only [level_shift, zero_add] using p
    exact ((scene setup edge w).step m hp).mono fun s => s.unshift
  filter_upwards [setup, edge, per, vertical, step] with _ b e p v s
    using clear b e p v (serve b e s)

end ClearanceProof

open ClearanceProof

public theorem makeClearanceAPI [TubeAPI] [Lor.PathTheory] [Sheet.RayAPI] :
    ClearanceAPI where
  of_edge setup edge per vertical prod :=
    clear setup edge per vertical fun _ _ m p => prod _ (at_tx.mpr m) p
  move := move
  tracks _ := tracks

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.makeClearanceAPI

end Geometry
end

/-! ## Sliding forward to the late seam -/

section
namespace Attach.Beacon.Radio

open Bichar Geometry Set Filter World
open scoped Topology FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

variable {g : Met} {p : V 4} {t : ℝ} [TubeAPI] [Lor.PathTheory]

lemma Venue.ahead (v : Venue g) (mp : p ∈ hall) (low : rad (sp p) < stop) :
    ∃ᶠ q in 𝓝 p, (Lor.ofSlice g).Chron hall p q := by
  obtain ⟨U, o, sub, reg, cv⟩ := v.nhds ordConnected_univ
  rw [tube_univ] at sub cv
  have b := regular_good reg
  have c := crossing rim_pos reg fun p _ => v.inner rim_pos.ne' p
  have r : Continuous (fun q : V 4 => rad (sp q)) := continuous_rad.comp continuous_sp
  have f := (Lor.PathTheory.frequent_chron b (o.mem_nhds (sub mp))).1
  refine (f.and_eventually ((r.tendsto p).eventually (gt_mem_nhds low))).mono ?_
  rintro q ⟨i, rq⟩
  exact cv.chron b i mp
    ⟨sub_nonneg.mp (c.future_nonneg (i.causal b) (sub_nonneg.mpr mp.1)), rq.le⟩

/-- Non-post points at the strict anchor can stay non-post, in the
sense of reaching a later one. (The perturbations need only
*approximate* this, a single one-sided statement at a time.) -/
lemma slide {h : Sheet} (ed : h.Edge g rim stop) (v : Venue g)
    (mp : p ∈ hall) (hn : h.gap p ≤ 0) (ht : p 0 ≤ t) :
    ∃ q, q 0 = t ∧ h.gap q ≤ 0 ∧ (Lor.ofSlice g).Causal hall p q := by
  -- Maximize time among accessible non-post points up to time t.
  have neg : IsClosed {q | h.gap q ≤ 0} := by
    rw [← isOpen_compl_iff, compl_ofPred]
    simp only [not_le]
    exact isOpen_iff_mem_nhds.mpr fun _ hz => ed.radGraph_reg.eventually_pos trivial hz
  have cl := v.closed_causal isClosed_univ
  rw [tube_univ] at cl
  have K : IsCompact
      ((tube rim stop (Icc (p 0) t) ∩ {q | h.gap q ≤ 0}) ∩ {(q : V 4) |
        (Lor.ofSlice g).Causal hall p q}) :=
    ((isCompact_tube isCompact_Icc).inter_right neg).inter_right
      (cl.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨q, ⟨⟨mq, nq⟩, j⟩, mx⟩ := K.exists_isMaxOn ⟨p, ⟨⟨⟨le_rfl, ht⟩, mp⟩, hn⟩, .refl mp⟩
    (continuous_apply 0).continuousOn
  change h.gap q ≤ 0 at nq
  change (Lor.ofSlice g).Causal hall p q at j
  rcases nq.lt_or_eq with n | n
  · -- If still strictly pre, use maximality to conclude.
    refine ⟨q, ?_, nq, j⟩
    by_contra ne
    have low := (sub_nonpos.mp nq).trans_lt (ed.bounds ..).2
    have ev : ∀ᶠ w in 𝓝 q, w 0 ≤ t :=
      ((continuous_apply _).tendsto q) (ge_mem_nhds (mq.1.2.lt_of_ne ne))
    obtain ⟨w, i, nw, mw⟩ := ((v.ahead mq.2 low).and_eventually
      ((ed.radGraph_reg.eventually_neg trivial n).and ev)).exists
    have b := regular_good v.regular
    have lt := i.temporal_lt b (regular_temporal v.regular)
    exact lt.not_ge (mx ⟨⟨⟨⟨mq.1.1.trans lt.le, mw⟩, i.right_mem⟩, nw.le⟩,
      j.trans (i.causal b)⟩)
  · -- Otherwise follow the sheet.
    let a := angle (sp q)
    let e := h.phase (q 0) a
    let y := h.step g (q 0) a t
    refine ⟨h.pt t y, tx_zero .., (ed.gap_pt ..).le, j.trans ?_⟩
    have eq : e.1 = sp q := by
      have r : rad (sp q) = h.r (q 0) a := sub_eq_zero.mp n
      rw [Sheet.phase_fst, angle_angle, ← r, rad_smul_angle]
    have path (u : ℝ) : Through g hall (q 0) e u :=
      ⟨ed.lives .., fun t _ => by
        apply at_tx.mpr
        change rad (pRay g (q 0) e t).1 ∈ Icc rim stop
        rw [ed.invariant, ed.rad_phase]
        exact Ioo_subset_Icc_self (ed.bounds ..)⟩
    have k := propagate mq.1.2 (fun u _ => path u) (fun _ _ _ _ => rfl)
    rw [J, ray_self, eq, tx_sp] at k
    rw [Sheet.pt, ← ed.invariant]
    exact k

/-- If there's a causal arrival at a favorable marker on the seam
(at radius below stop), nearby strictly earlier departures can
chronologically reach *some* favorable marker there, even when the
departures limit directly onto that marker. -/
lemma Echo.follow {ι : Type} {l : Filter ι} {G : ι → Met} (e : Echo l G g)
    {s : ℝ} {x y : V 3} (j : J g s x t y) (low : rad y < stop)
    {P : V 3 → Prop} (goal : ∀ᶠ z in 𝓝[annulus] y, P z)
    {S : ι → ℝ} {X : ι → V 3} (ts : Tendsto S l (𝓝 s)) (hx : Tendsto X l (𝓝 x))
    (lt : ∀ᶠ i in l, S i < t) (m : ∀ᶠ i in l, X i ∈ annulus) :
    ∀ᶠ i in l, ∃ z, P z ∧ I (G i) (S i) (X i) t z := by
  -- On a trip onward to any nearby point, the seam point automatically
  -- lies in our target. Use causal limits.
  have g₀ := regular_good e.venue.regular
  have clock := regular_temporal e.venue.regular
  have ev : ∀ᶠ b in 𝓝 (tx t y) ×ˢ l, ∀ z, J (G b.2) t z (b.1 0) (sp b.1) → P z := by
    refine ev_all_ultra fun u hu Z => Ultrafilter.eventually_imp.mpr fun h => ?_
    have mz := h.mono fun _ jb => jb.left
    obtain ⟨z, _, hz⟩ := compact_lim isCompact_annulus mz
    have tn := ((continuous_apply 0).tendsto _).comp (tendsto_fst.mono_left hu)
    have yn := (continuous_sp.tendsto _).comp (tendsto_fst.mono_left hu)
    rw [tx_zero] at tn
    rw [sp_tx] at yn
    have path := (e.reindex (tendsto_snd.mono_left hu)).close tendsto_const_nhds hz tn yn h
    have same : tx t z = tx t y := by
      by_contra ne
      have bad := path.temporal_lt g₀ clock ne
      rw [tx_zero, tx_zero] at bad
      exact lt_irrefl _ bad
    have eq := congrArg sp same
    rw [sp_tx, sp_tx] at eq
    subst z
    exact (tendsto_nhdsWithin_iff.mpr ⟨hz, mz⟩).eventually goal
  -- So aim for a fixed nearby point to the chronological future.
  rw [← sp_tx t y] at low
  obtain ⟨q, i, test⟩ := ((e.venue.ahead j.right_mem low).and_eventually ev.curry).exists
  have pos := i.temporal_lt g₀ clock
  rw [tx_zero] at pos
  have path : I g s x (q 0) (sp q) := by
    rw [I, tx_sp]
    exact e.venue.push.right j i
  filter_upwards [test, lt, path.persist e ts hx tendsto_const_nhds tendsto_const_nhds m
    (.of_forall fun _ => i.right_mem), e.eventually_venue] with i test h path v
  obtain ⟨z, l, r⟩ := path.cut h pos
  exact ⟨z, test _ (r.cause v), l⟩

end Attach.Beacon.Radio
end

/-! ## Tracking to the strict end -/

section
namespace Attach.Beacon.Tracking

open Concert Geometry Bichar World World.Signal Radio Set Filter
open scoped Topology FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

variable [Concert]

lemma pos : 0 < P := circuit.pos

class House where
  pulse (t) : HasFlash (song t) 0.137 0.183
  index : ℕ → ℤ
  high : Tendsto index atTop atTop
  late (k) : ∀ᶠ j in atTop, s j (k + index j) = 1

  r : ℝ → V 3 → ℝ
  anchor : Station (song 1) r (y 1)
  horizon : ∃ H : Sheet, H.Edge (song 1) rim stop ∧ moving r = H.gap
  τ : ℝ
  seam : ContinuousOn (mark r τ) annulus

  venue (j) : Venue (deck j)
  tail (j) (k : ℕ) : J (deck j) (-k*P) e.1 0 e.1
  radial (j) : Radial (deck j) 0.137
  roomy (t) : HasRoom (song t)
  narrow_setup (j) : Geometry.Setup (deck j) 0.135 0.184

variable [House]
open House

lemma echo [TubeAPI] {ι : Type} {l : Filter ι} {j : ι → ℕ} {n : ι → ℤ} {t : ℝ}
    (hj : Tendsto j l atTop) (hs : Tendsto (fun i => s (j i) (n i)) l (𝓝 t)) :
    Echo l (fun i => epoch (j i) (n i)) (song t) :=
  ⟨setup t, .of_forall fun i => (venue (j i)).shifted _,
    (epoch_lim hj hs).tendstoLocallyUniformlyOn⟩

/-! ## Global Flash and Room -/

def Local (d : ℝ) (g : Met) :=
  Flash g (Icc (-d) (d + P)) d 0.137 0.183

lemma uniform_epoch [TubeAPI] [FlashAPI] :
    ∃ D > 0, ∀ᶠ j in atTop, ∀ n, ∃ d ∈ Ioc 0 D, Local d (epoch j n) := by
  refine bd_ultra fun u highD hj => ev_all fun n => ?_
  have m : ∀ᶠ i in u, s i.2 (n i) ∈ Icc 0 1 :=
    .of_forall fun _ => ⟨(s_pos _ _).le, (Concert.range _ _).2⟩
  obtain ⟨t, _, ht⟩ := compact_lim isCompact_Icc m
  obtain ⟨d, hd, f⟩ := pulse t
  have e := echo hj ht
  have sub : Icc (-d) (d + P) ⊆ univ := subset_univ _
  have loc : Local d (song t) := by
    unfold Local
    rw [← Bichar.shift_zero (song t)]
    exact f.shift (setup t) ordConnected_Icc (fun _ _ => trivial)
  have ev := Flash.persists loc (e.venue.mono sub) hd isCompact_Icc ordConnected_Icc
    (e.eventually_venue.mono fun _ h => h.mono sub) (e.lim.mono (fun _ h => h.2))
  filter_upwards [ev, highD.eventually (eventually_ge_atTop d)]
    with i l h using ⟨d, ⟨hd, h⟩, l⟩

lemma flash [TubeAPI] [FlashAPI] :
    ∃ D > 0, ∀ᶠ j in atTop, Pulse (deck j) D := by
  obtain ⟨D, hD, h⟩ := uniform_epoch
  refine ⟨D, hD, h.mono fun j h =>
    Flash.localize (venue j) ordConnected_univ hD fun t _ _ => ?_⟩
  obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico pos t 0).exists
  rw [zsmul_eq_mul, zero_add] at hn
  obtain ⟨d, hd, f⟩ := h n
  refine ⟨d, hd, ?_⟩
  have e : shift (t - n*P) (epoch j n) = shift t (deck j) := by
    rw [epoch, Bichar.shift_shift, sub_add_cancel]
  rw [← e]
  exact Flash.shift f (((venue j).shifted _).mono (subset_univ _))
    ordConnected_Icc (fun _ hu => ⟨le_add_of_le_of_nonneg hu.1 hn.1, add_le_add hu.2 hn.2.le⟩)

/-! ## Room through the expanding chamber

Like the Flash argument, but uses ray comparison from C² convergence. -/

lemma space [TubeAPI] :
    ∃ D > 0, ∀ᶠ j in atTop, Room (deck j) D := by
  refine bd_ultra fun u highD hj => ev_all fun T => ?_
  choose n hn using fun i => (existsUnique_sub_zsmul_mem_Ico pos (T i) 0).exists
  obtain ⟨t, _, ht⟩ := compact_lim (u := u) isCompact_Icc (x := fun i => s i.2 (n i))
    (.of_forall fun _ => ⟨(s_pos _ _).le, (Concert.range _ _).2⟩)
  simp only [zero_add, zsmul_eq_mul] at hn
  obtain ⟨σ, _, hσ⟩ := compact_lim (u := u) isCompact_Icc (.of_forall fun i =>
    Ico_subset_Icc_self (hn i))
  obtain ⟨d, _, r⟩ := roomy t
  obtain ⟨b, _, r⟩ := r σ
  have e := echo hj ht
  have c := (epoch_lim hj ht).mono interior_subset
  have base := baseLimit_of_sliced isOpen_interior c
    (fun p hp => (e.venue.regular _ (interior_subset hp)).sliced)
    (fun p hp => by
      filter_upwards [tendsto_fst.eventually e.eventually_venue,
        tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hp)]
        with i v m using (v.regular _ m).sliced)
  have space := r.persists (plus_of_tends base c).toWeak
    (fun p hp => mem_interior_iff_mem_nhds.mpr (by
      have cr : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp
      exact (cr.tendsto p) (Icc_mem_nhds
        (lt_of_lt_of_le (by norm_num [rim]) hp.2.1)
        (hp.2.2.trans_lt (by norm_num [stop]))))) hσ
  filter_upwards [space, highD.eventually (eventually_ge_atTop b)] with i h high
  rw [epoch, shift_roomAt_iff, sub_add_cancel] at h
  exact ⟨_, high, h⟩

lemma corridor [TubeAPI] [FlashAPI] :
    ∃ D > 0, ∀ᶠ j in atTop, Pulse (deck j) D ∧ Room (deck j) D := by
  obtain ⟨d, hd, f⟩ := flash
  obtain ⟨d', _, r⟩ := space
  refine ⟨max d d', hd.trans_le (le_max_left ..), ?_⟩
  filter_upwards [f, r] with _ f r using ⟨f.of_le (le_max_left ..), r.of_le (le_max_right ..)⟩

/-! ## Centering on the top epoch -/

def topTime (j : ℕ) := (index j : ℝ) * P
def peak (j : ℕ) := shift (topTime j) (deck j)
def seamTime (j : ℕ) := τ + topTime j

lemma climbs : Tendsto seamTime atTop atTop :=
  tendsto_atTop_add_const_left _ _
    ((tendsto_intCast_atTop_atTop.comp high).atTop_mul_const pos)

lemma listen [TubeAPI] : Echo atTop peak (song 1) :=
  echo tendsto_id (tendsto_const_nhds.congr' ((late 0).mono fun _ h => by
    rw [zero_add] at h
    exact h.symm))

def release (k : ℕ) : ℝ := -k * P

omit [House] in
lemma fades : Tendsto release atTop atBot := by
  have h := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pos)
  exact h.congr fun _ => (neg_mul _ _).symm

/-- Exclusion of pre markers. -/
lemma exclusion [TubeAPI] [Lor.PathTheory] {m} (hp : 0 < m) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      ∀ x, History (deck j) (release k) (seamTime j) x → -m < mark r τ x := by
  obtain ⟨a, ha, h⟩ := anchor.block seam listen hp
  filter_upwards [h] with j h
  filter_upwards [fades.eventually (eventually_le_atBot (a + topTime j))] with k hk x past
  exact h x (History.shifted_iff.mpr (past.shorten hk (add_le_add_left ha.le _)))

section

variable [BeaconAPI] [Lor.PathTheory] [TubeAPI]

lemma land (n : ℤ) :
    ∀ᶠ j in atTop, ∀ k, I (deck j) (release k) e.1 (n*P + topTime j) (y 1) := by
  obtain ⟨N, h⟩ := fills
  have tend := tendsto_atTop_add_const_left _ n high
  filter_upwards [h, late n, tend.eventually (eventually_ge_atTop N)] with j h h1 hn k
  have l := h _ hn
  rw [h1, Lit, Int.cast_add, add_mul] at l
  exact (venue j).push.right (tail j k) l

/-- Reach post markers for all sufficiently large j. -/
lemma post {ε} (hp : 0 < ε) :
    ∃ h > 0, ∀ᶠ j in atTop, ∀ k t x, t ∈ Icc (seamTime j - h) (seamTime j) →
      x ∈ annulus → ε ≤ mark r τ x →
      I (deck j) (release k) e.1 t x := by
  obtain ⟨a, p⟩ := anchor.pour seam listen hp
  obtain ⟨n, hn⟩ := exists_int_lt (a / P)
  obtain ⟨h, hh, ev⟩ := p _ ((lt_div_iff₀ pos).mp hn)
  refine ⟨h, hh, ?_⟩
  filter_upwards [ev, land n] with j i l k t x ht m high
  have hr : t - topTime j ∈ Icc (τ-h) τ := by
    unfold seamTime at ht
    exact ⟨by rarith [ht.1], by rarith [ht.2]⟩
  have r := I.shifted_iff.mp (i _ hr x m high)
  rw [sub_add_cancel] at r
  exact (l k).trans r

lemma through (D : ℝ) :
    ∀ᶠ j in atTop, Pulse (deck j) D → ∀ᶠ k in atTop,
      ∀ t x, t ∈ Icc (min 0 (release k + D)) (seamTime j) →
        x ∈ annulus → 0.183 ≤ rad x →
        I (deck j) (release k) e.1 t x := by
  obtain ⟨n, hn⟩ := exists_int_gt ((τ + D) / P)
  have far := (div_lt_iff₀ pos).mp hn
  filter_upwards [land n] with j l f
  filter_upwards [fades.eventually (eventually_le_atBot (-D))] with k hk t x ht m hi
  rw [min_eq_right (by rarith [hk])] at ht
  unfold seamTime at ht
  exact f.deliver m hi ((l k).cause (venue j)) ht.1 (by rarith [ht.2, far])

lemma later (D : ℝ) {ε} (hp : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k t x, t ∈ Ico (seamTime j - 4*D) (seamTime j) → x ∈ annulus →
      I (deck j) (release k) e.1 t x ∨
      ∃ z, mark r τ z ≤ ε ∧ I (deck j) t x (seamTime j) z := by
  refine ev_all_ultra fun u hu k => ev_all fun t => ev_all fun X =>
    Ultrafilter.eventually_imp.mpr fun ht => Ultrafilter.eventually_imp.mpr fun m => ?_
  let S j := t j - topTime j
  have hS : ∀ᶠ j in u, S j ∈ Ico (τ - 4*D) τ := by
    filter_upwards [ht] with j h
    unfold seamTime at h
    unfold S
    exact ⟨by rarith [h.1], by rarith [h.2]⟩
  obtain ⟨σ, hσ, ts⟩ := compact_lim isCompact_Icc
    (hS.mono fun _ h => Ico_subset_Icc_self h)
  obtain ⟨x, mx, hx⟩ := compact_lim isCompact_annulus m
  have w : Echo u peak (song 1) := listen.reindex (tendsto_id'.mpr hu)
  have eq (j) : S j + topTime j = t j := sub_add_cancel ..

  -- If we're converging to a post point, use the pilot to light it up.
  rcases lt_or_ge 0 (mark r σ x) with posx | low
  · obtain ⟨a, pilot⟩ := anchor.late σ posx
    obtain ⟨n, hn⟩ := exists_int_lt (a / P)
    have i := pilot _ ((lt_div_iff₀ pos).mp hn) x mx le_rfl
    have h := i.persist w tendsto_const_nhds tendsto_const_nhds ts hx
      (.of_forall fun _ => anchor.clear.vertical.mem) m
    filter_upwards [h, (land n).filter_mono hu] with j h l
    have h := I.shifted_iff.mp h
    rw [eq] at h
    exact .inl ((l _).trans h)
  -- Otherwise use a non-post arrival in the strict model,
  -- then follow it approximately.
  obtain ⟨H, ed, gap⟩ := horizon
  have level : H.gap (tx σ x) ≤ 0 := by
    rw [← gap, moving, tx_zero, sp_tx]; exact low
  obtain ⟨q, hq, nq, jq⟩ := slide ed anchor.venue (at_tx.mpr mx) level hσ.2
  have qmark : mark r τ (sp q) ≤ 0 := by
    rw [← gap, moving, hq] at nq; exact nq
  have path : J (song 1) σ x τ (sp q) := by
    rw [J, ← hq, tx_sp]; exact jq
  have goal : ∀ᶠ z in 𝓝[annulus] (sp q), mark r τ z ≤ ε :=
    (seam _ path.right).tendsto.eventually (ge_mem_nhds (qmark.trans_lt hp))
  filter_upwards [w.follow path ((sub_nonpos.mp nq).trans_lt (ed.bounds ..).2) goal ts hx
    (hS.mono fun _ h => h.2) m] with j h
  obtain ⟨z, hz, i⟩ := h
  have i := I.shifted_iff.mp i
  rw [eq] at i
  exact .inr ⟨_, hz, i⟩

end

/-- Late access from low points. -/
lemma side [Lor.PathTheory] [TubeAPI] (D : ℝ) {ε} (hp : 0 < ε) :
    ∃ m ∈ Ioo 0 ε, ∀ᶠ j in atTop,
      ∀ t ∈ Ico (seamTime j - D) (seamTime j), ∀ x ∈ annulus, rad x ≤ 0.135 →
        ∃ z, mark r τ z ≤ -(2*m) ∧ I (deck j) t x (seamTime j) z := by
  obtain ⟨d, hd, f⟩ := pulse 1
  obtain ⟨m, hm, h⟩ := anchor.skirt seam f hd listen (τ-D) hp
  refine ⟨m, hm, h.mono fun j h t ht x mx low => ?_⟩
  have hr : t - topTime j ∈ Ico (τ-D) τ := by
    unfold seamTime at ht
    exact ⟨by rarith [ht.1], by rarith [ht.2]⟩
  obtain ⟨z, hz, i⟩ := h _ hr x mx (low.trans (by norm_num))
  have l := I.shifted_iff.mp i
  rw [sub_add_cancel] at l
  exact ⟨_, hz, l⟩

omit [House] in
lemma history {p q : V 4} {j} (h : (Lor.ofSlice (deck j)).Causal room p q) :
    History (deck j) (p 0) (q 0) (sp q) := by
  refine ⟨sp p, ?_⟩
  rw [J, tx_sp, tx_sp]
  exact h

lemma early [Lor.PathTheory] (j) {D} (f : Pulse (deck j) D) (hd : 0 < D) :
    ∀ᶠ k in atTop, ∀ x, History (deck j) (release k) 0 x → 0.135 < rad x := by
  -- A history at zero must be outside the low band: we could always
  -- connect to it *from* the top radius of the Flash low band, and
  -- that face is itself outward crossing.
  let y : V 3 := (0.137 : ℝ) • angle 0
  have ry : rad y = 0.137 := by rw [rad_smul, rad_angle, mul_one]; norm_num
  have my : rad y ∈ Icc rim stop := by rw [ry]; constructor <;> norm_num [rim, stop]
  have cross := crossing (show (0 : ℝ) < 0.137 by norm_num) (venue j).regular
    (fun p _ => radial j p)
  filter_upwards [fades.eventually (eventually_le_atBot (-D-D))] with k hk x hist
  have h := f.send my ry.le (neg_add_cancel D).le (hist.shorten hk (by rarith [hd]))
  have r := cross.future_nonneg (h.cause (venue j)) (by rw [sp_tx, ry, sub_self])
  rw [sp_tx, sub_nonneg] at r
  exact lt_of_lt_of_le (by norm_num) r

lemma lights [BeaconAPI] [TubeAPI] [FlashAPI] [Lor.PathTheory] {a} (hp : 0 < a) :
    ∀ᶠ j in atTop, Shines (deck j) (seamTime j) (r τ) a P e.1 := by
  have eps : 0 < a / 8 := div_pos hp (by norm_num)
  obtain ⟨D, hD, ev⟩ := corridor
  obtain ⟨m, hm, low⟩ := side D eps
  obtain ⟨h, hh, p⟩ := post eps
  filter_upwards [ev, low, p, through D, exclusion hm.1, later D eps,
    climbs.eventually (eventually_gt_atTop (4*D))] with j ⟨f, r⟩ low post th ex l far
  refine ⟨D, m, h, venue j, pos, ⟨hD, far⟩, hm, hh, f, r, narrow_setup j, ?_, ?_⟩
  · filter_upwards [early j f hD, ex, th f] with k e x t
    constructor
    · intro p q h hp hq
      exact e _ (by have l := history h; rw [hp, hq] at l; exact l)
    · intro p q h hp hq
      have l := history h
      rw [hp, hq] at l
      exact x _ l
    · intro q m r h
      have l := t _ _ h m r
      rw [I, tx_sp] at l
      exact l
    · intro q mq h g
      have l := post k _ (sp q) h mq g
      rw [I, tx_sp] at l
      exact l
    · intro p mp ht
      rcases l k _ _ ht mp with h | ⟨z, hz, i⟩
      · left
        rw [I, tx_sp] at h
        exact h
      · right
        rw [I, tx_sp] at i
        exact ⟨_, tx_zero _ _, by rw [gap, sp_tx]; exact hz, i⟩
  · intro p mp l h
    obtain ⟨z, hz, i⟩ := low (p 0) h (sp p) mp l
    rw [I, tx_sp] at i
    exact ⟨_, tx_zero _ _, by rw [gap, sp_tx]; exact hz, i⟩

end Attach.Beacon.Tracking
end

namespace Attach.Beacon
namespace Wiring
open scoped Ultra.UPar

open Setup Cyl Bichar World World.Signal Radio Filter Set Geometry Relay
open scoped Topology FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

section Core

variable [Target] [Setup] [SetupOK] {e : Phase}

lemma circuit (h : Cal.Tangency z p g e) : Circuit P (ge g) e := by
  refine ⟨SetupOK.P_pos, (h.enclosed.stays P).mono ?_, h.fixed⟩
  apply interior_maximal
  · exact fun _ hx => SetupOK.proper.subset (interior_subset hx)
  · exact isOpen_interior.preimage continuous_sp

lemma center (h : Cal.Tangency z p g e) :
    ∃ v : Phase, 0 < e.2 ⬝ᵥ v.1 ∧ response P (ge g) e v = v.1 := by
  obtain ⟨v, c⟩ := h.center
  refine ⟨-v, ?_, ?_⟩
  · rw [Prod.fst_neg, dotProduct_neg]
    change 0 < -taut e v
    rw [c.pair]
    norm_num
  · rw [(circuit h).project, map_neg, c.fixed]

omit [Target] [SetupOK] in
lemma src [BaseStation] [ECore] [Placement] (h : Cal.Tangency z p g e) :
    ECore.src 0 = e.1 := by
  rw [Placement.src h, pRay_self]
  rfl

end Core

variable [Target] [Setup] [SetupOK] [Lyric] [LyricOK]

lemma song_venue (u) : Venue (ge (Lyric.g u)) :=
  (LyricOK.floor u).setup SetupOK.proper

lemma song_smooth (u) :
    TendsCOn 2 (𝓝 u) (fun t => ge (Lyric.g t)) (ge (Lyric.g u)) cage := by
  have h : 2 ≤ θ.M := by upar at SetupOK.valid.tower
  exact (tendsCOn_back (by decide) ((LyricOK.cont u).of_le (by exact_mod_cast h)) .e).mono
    (subset_univ _)

section Anchor

variable [Front] [FrontOK]

def ruler (t : ℝ) :=
  if t = Front.P.T then Front.r else (edge (ge anchor.g) rim stop).r t

omit [Target] [SetupOK] [Lyric] [LyricOK] in
lemma reads (t) (x) (hx : rad x = 1) :
    ruler t x = (edge (ge anchor.g) rim stop).r t x := by
  rcases eq_or_ne t Front.P.T with rfl | h
  · rw [ruler, ite_eq_left rfl, FrontOK.valid.section_eq x hx]
  · rw [ruler, ite_eq_right h]

omit [Target] [SetupOK] [Lyric] [LyricOK] in
lemma ruler_eq : moving ruler = (edge (ge anchor.g) rim stop).gap := by
  funext q
  rw [moving, mark, reads _ _ (rad_angle _)]
  rfl

lemma station [CreaseCase] :
    Station (ge (Lyric.g 1)) ruler (Lyric.y 1) := by
  refine ⟨song_venue 1, ?_, ?_⟩
  · intro t x hx
    rw [reads t x hx]
    exact FrontOK.valid.strict.bounds _ _
  · rw [ruler_eq, Lyric.g, Lyric.y, LyricOK.right le_rfl]
    exact FrontOK.valid.clearance CreaseCase.branch

omit [Target] [SetupOK] [Lyric] [LyricOK] in
lemma seam : ContinuousOn (mark ruler Front.P.T) annulus := by
  have eq : mark ruler Front.P.T = fun x => rad x - Front.r (angle x) := by
    funext x
    rw [mark, ruler, ite_eq_left rfl]
  rw [eq]
  exact continuous_rad.continuousOn.sub fun x hx =>
    (FrontOK.valid.door.cd _ (ClearanceProof.ann_ne_zero hx)).continuousAt.continuousWithinAt

end Anchor

variable [ECore] {R : Reel} (h : R.Unspools (fun δ => δ ^ 2))

include h in
omit [SetupOK] [LyricOK] in
lemma venue (j) {a b} (ha : a ∈ Icc 0.112 0.14) (hb : b ∈ Icc 0.182 0.203) :
    Geometry.Setup (ge (R.g j)) a b := by
  have back : R.g j = EAlg.ten ∘ met (R.g j) := funext fun _ => (EAlg.ten_mat _).symm
  have two : 2 ≤ reelOrder := by unfold reelOrder; omega
  apply (h.base j).setup_e ?_ ha hb
  rw [back]
  exact fun x hx => (EAlg.ten.contDiff.contDiffAt.comp x (h.cd j hx)).contDiffWithinAt.of_le
    (by exact_mod_cast two)

include h in
omit [LyricOK] in
lemma tail [Lor.PathTheory] {e} (tan : Cal.Tangency z p g e) (j) (k : ℕ) :
    J (ge (R.g j)) (-k*P) e.1 0 e.1 :=
  approach (circuit tan) SetupOK.stage.floor.period (fun t ht x hx => h.coreE j (tx t x)
    (by rw [sp_tx]; exact hx.2.trans (by norm_num [stop]))
    (by rw [tx_zero]; exact ht.trans zero_le_one)) k

variable [CreaseCase] [BaseStation] [Placement] [Front] [FrontOK]
variable [Lor.PathTheory] [BeaconAPI] [TubeAPI] [FlashAPI]

include h in
lemma lights {a} (ha : 0 < a) :
    ∀ᶠ j in atTop, Shines (ge (R.g j)) (Front.P.scale (R.c j)).T Front.r a P (ECore.src 0) := by
  obtain ⟨e, d, o⟩ := LyricOK.onset
  let : Tracking.Concert := {
    P := P
    song := fun t => ge (Lyric.g t)
    y := Lyric.y
    setup := song_venue
    smooth := song_smooth
    voice := LyricOK.voice CreaseCase.branch _
    e := e
    circuit := by rw [LyricOK.zero]; exact circuit o.tangent
    center := by rw [LyricOK.zero]; exact center o.tangent
    onset := o.voice CreaseCase.branch
    deck := fun j => ge (R.g j)
    δ := R.δ
    s := R.s
    δpos := fun j => (h.delta j).1
    small := h.δ_lim
    hold := fun n => (h.off_lim.eventually (eventually_ge_atTop n)).mono fun j => h.early j n
    range := h.range
    slow := fun j n => ⟨sub_nonneg.mpr (h.mono j (by omega)), h.slow j n⟩
    error := fun j n r hj hor hf => by
      have two : 2 ≤ reelOrder := by unfold reelOrder; omega
      exact ((h.err_ge _ j n r hj hor (fun _ => hf)).of_le (by exact_mod_cast two)).mono (subset_univ _)
  }
  let : Tracking.House := {
    pulse := fun u => (LyricOK.floor u).flash
    index := R.top
    high := h.top_lim
    late := fun k => (eventually_ge_atTop (-k).toNat).mono fun j hj => h.late j _ (by omega)
    r := ruler
    anchor := station
    horizon := ⟨_, by
      change Sheet.Edge _ (ge (Lyric.g 1)) rim stop
      rw [Lyric.g, LyricOK.right le_rfl]; exact FrontOK.valid.strict.toEdge, ruler_eq⟩
    τ := Front.P.T
    seam := seam
    roomy := fun u => (LyricOK.floor u).room
    narrow_setup := fun j => venue h j ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    venue := fun j => venue h j ⟨by norm_num [rim], by norm_num [rim]⟩
      ⟨by norm_num [stop], by norm_num [stop]⟩
    tail := tail h o.tangent
    radial := fun j => (h.base j).radial_e ⟨by norm_num, by norm_num⟩
  }
  filter_upwards [Tracking.lights ha] with j hj
  have w : ruler Front.P.T = Front.r := ite_eq_left rfl
  rw [← w, Reel.c, FrontOK.valid.door.anchor.good.scale_T (Real.exp_pos _),
    Real.log_exp, add_comm, src o.tangent]
  exact hj

public theorem trackAPI : TrackAPI :=
  ⟨fun roll => lights roll⟩

end Wiring

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Attach.Beacon.Wiring.trackAPI

end Attach.Beacon

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
