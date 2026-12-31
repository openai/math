module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Freeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieGlazierDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.DiagDiagonalLeg

/-!
# Comparing ties, displaying tokens, and comparing entire forms

Comparison to the torus model for a tile contribution to the quadratic
correction. Two ordinary-slot comparisons (`Candle`) in; a comparison
for a tie, before its final cutoff, out. This version keeps localization
to a small patch. We can proceed either to a display of the correction
itself or to filtering through the Hessian.

We use the comparison algebra of `Stereo`, `Link`, `Splice`. As with
single-frequency freezing, it is important that the kernels have rapid
decay on a scale shorter than even the small localization scale (tube
pitch times cell radius). To compare the beam profile with the frozen
model, no motion of the displacements is necessary: we're working in
the very same chart. We vary only the frame parameters and can use beam
deformation estimates to make this error small. Density factors cancel
with the four curtain factors (compare single-frequency freezing,
which had two half-density factors).

* `Mic` (a `Candle` with dyadic frequency) and `Playback` (the
  pre-cutoff tie model).
* `Hearing` (comparison for forms).
* `Showpiece` (comparison at display level).
* `cube_compare` for three displays. Both trim options have the
  same effect here. The model uses the leg test on two states
  and the connection block (unscaled).
* `Mic.single`, `Mic.pair` (display models for token fields).
* `compareA`, `compareB`, `compareC` (comparison for interaction
  blocks built from ordinary slots). As throughout, can also be
  used for a localization test on the model side, e.g. with one
  packet in each slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Solder -/

section
variable [Request] [Design] [Scene] [LocalGeoAPI]
variable {C : Hy Cell} {r : WithTop ℝ} {x : Hy ESU}

theorem Here.vertex (hx : Here .cyl C r x) (hc : Studio C) :
    cdist x C.vertex ≲ C.R :=
  hx.dist (hc.peg .cyl)

theorem Here.north (hx : Here .cyl C r x) (hc : Studio C) : Ev (0.9 ≤ ESU.z x) := by
  have h : Ev (cdist x C.vertex ≤ 0.1) := by
    ugrow [hx.vertex hc, hc.scale.radius_small]
  filter_upwards [h] with _ h
  have a : |ESU.z x - 1| ≤ Dist.dist x.2 C.vertex.2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    simpa only [Real.norm_eq_abs] using! norm_le_pi_norm (x.2.1 - C.vertex.2.1) 3
  linarith [(abs_le.mp (a.trans ((le_max_right ..).trans h))).1]

theorem Here.solder [Stage] [StageOK] [StageDuo] (hx : Here .cyl C r x) (hc : Studio C) :
    ‖bothSolder pump x - bothSolder pump C.vertex‖ ≲ C.R := by
  let y : Hy ESU := (C.unwind x.1, x.2)
  have h : Ev (‖bothSolder pump x - bothSolder pump C.vertex‖ ≤
      kitSize * Dist.dist y C.vertex) := by
    filter_upwards [StageOK.background, hx.north hc, StageDuo.lip] with _ hb hn h
    have e : bothSolder pump x = bothSolder pump y := by
      have hz : 0 ≤ ESU.z x := le_trans (by norm_num) hn
      rw [bothSolder, ite_eq_left hz, bothSolder, ite_eq_left (show 0 ≤ ESU.z y from hz)]
      rw [show pump y = pump x from C.per_unwind hb.per ..]
    rw [e, ← dist_eq_norm]; exact h [] (by decide) _ _
  have hd : Ev (0 ≤ Dist.dist y C.vertex ∧ Dist.dist y C.vertex ≤
      cdist x C.c + Dist.dist C.c C.vertex) := by
    apply Ev.of_forall
    intro _
    have e : Dist.dist y C.c = cdist x C.c := by
      rw [Prod.dist_eq, Real.dist_eq]
      change max |C.unwind x.1 - C.c.1| _ = _
      rw [C.unwind_abs]
      rfl
    exact ⟨dist_nonneg, e ▸ dist_triangle y C.c C.vertex⟩
  ugrow [h, hd, kitSize_small, show cdist x C.c ≲ C.R from hx.cost, hc.near]

theorem Here.sign (hx : Here .cyl C r x) (hc : Studio C) : Ev (sideSign x = 1) := by
  filter_upwards [hx.north hc] with _ h
  exact ite_eq_left (le_trans (by norm_num) h)

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
theorem Here.untrim (hx : Here .cyl C r x) (hc : Studio C) {k : Hy ℝ} (hk : Ev (1 ≤ k)) :
    Ev (smoothSign k x = 1 ∧ ∀ b, trimming b k x = 1) := by
  have h : Ev (0 < hWall k ∧ hWall k ≤ 0.5) := by unfold hWall; price [hk, Dwall_pos, thicken_pos]
  filter_upwards [hx.north hc, hx.sign hc, h] with _ hn hs hw
  have e := Real.smoothTransition.one_of_one_le
    (show 1 ≤ 2 * |ESU.z x| / hWall k - 1 from le_sub_iff_add_le.mpr
      ((le_div_iff₀ hw.1).mpr (by linarith [le_abs_self (ESU.z x)])))
  simp only [smoothSign, trimming, hs, e, mul_one, ite_self, implies_true, and_self]

end

/-! ## The beam: varying the frame only -/

/-- Location and solder. Varying the solder independently lets us
use smooth deformation estimates even with just a Lipschitz estimate
for the physical solder. -/
abbrev Pluck := V 4 × Mat 4 4

def Cell.pluck [Period] [StagePt] (C : Cell) (x : ESU) : Pluck :=
  (C.chart.focus x, bothSolder pump x)

structure Quiet (z : Hy Pluck) : Prop where
  amp : ‖z.1‖ ≲ 1
  detune : ‖z.2 - 1‖ ≺ 1

theorem Quiet.norm {z : Hy Pluck} (h : Quiet z) : ‖z‖ ≲ 1 := by
  rw [show (‖z‖ ≲ 1) = (max ‖z.1‖ ‖z.2‖ ≲ 1) from rfl]
  vgrow! [h.amp, h.detune]

theorem Quiet.segment {u v : Hy Pluck} (hu : Quiet u) (hv : Quiet v)
    {z : Hy Pluck} (hz : Ev (z ∈ segment ℝ u v)) :
    Quiet z := by
  refine ⟨?_, ?_⟩
  · have := Deck.segment_bound hu.norm hv.norm hz
    have le : Ev (‖z.1‖ ≤ ‖z‖) := .of_forall (le_max_left ..)
    ugrow [this, le]
  · have h : Ev (z.2 ∈ _root_.segment ℝ u.2 v.2) := by
      filter_upwards [hz] with _ hz
      obtain ⟨a, b, ha, hb, hab, e⟩ := hz
      exact ⟨a, b, ha, hb, hab, congrArg Prod.snd e⟩
    ugrow [Deck.on_segment h 1, hu.detune, hv.detune]

theorem Quiet.frame [LocalGeoAPI] (b : Budget) (c : Hy Patch)
    {z : Hy Pluck} (hz : Quiet z) :
    BeamFrame b (fun v : Pluck => (c.pt (z+v).1).2) (fun v => (z+v).2)
      (fun v => c.freq (z+v).1) := by
  have hz0 : Quiet (z+0) := by simpa only [add_zero]
  have j : CapJet b 1 (fun v : Pluck => z + v) :=
    JAt.comp_add_left z (JAt.id (by ugrow [hz0.norm]))
  exact
    { near_id := hz0.detune
      frame := Deck.freq c hz0.amp
      det := Deck.det_freq c hz0.amp
      q_jet := j.fst.comp_left (Deck.pt_jet b c hz0.amp)
      e_jet := j.snd
      D_jet := j.fst.comp_left (Deck.freq_jet b c hz0.amp) }

private theorem tight (b : Budget) (p : Hy ℝ) {d : Hy (V 4)} (hd : Ev (‖d‖ ≤ 0.9)) :
    Tight b p (fun _ : Pluck => 1) (fun _ => d) where
  small := hd
  starts := .of_forall rfl
  linear := .const (by ugrow [])
  residual := by
    simp only [Matrix.transpose_one, Matrix.one_mulVec, sub_self]
    exact .zero

abbrev Key := Ix.State → Matrix Ix.State Ix.State ℂ

section
variable [TieSym]

def vibration (c : Patch) (a k p : ℝ) (d d' : V 4) (z : Pluck) : Key :=
  tieBeam (c.pt z.1).2 z.2 a (c.freq z.1) k p d d'

variable [BeamAPI] [LocalGeoAPI] (c : Hy Patch) {a k p : Hy ℝ}
  {d d' : Hy (V 4)} {z : Hy Pluck}

theorem vibration_jet (b : Budget) (hk : CapScales k a) (hp : CapScales p a)
    (hd : Ev (‖d‖ ≤ 0.9)) (hd' : Ev (‖d'‖ ≤ 0.9)) (hz : Quiet z) (n : ℕ) :
    SmoothJetAt b (k ^ 3 * p ^ 4 / (1 + k * a * ‖d‖ + p * a * ‖d'‖) ^ n)
      (vibration c a k p d d') z := by
  have h : SmoothJetAt b (k ^ 3 * p ^ 4 / (1 + k * a * ‖d‖ + p * a * ‖d'‖) ^ n)
      (fun v => vibration c a k p d d' (z + v)) (-z + z) := by
    simp only [neg_add_cancel]
    exact BeamAPI.beam_jet hk hp (tight b k hd) (tight b p hd') (hz.frame b c) n
  simpa only [add_neg_cancel_left] using JAt.comp_add_left (-z) h

end

variable [Request] [Design] [Scene] [LocalGeoAPI]
variable {C : Hy Cell}

/-! ## Beam on chart -/

section
variable [Stage] [StageDuo] {r : WithTop ℝ} {x : Hy ESU}

omit [Stage] [StageDuo] in
theorem Here.deck (hx : Here .cyl C r x) (hc : Arena C) : Ev (OnDeck C.chart x) :=
  (hx.chart hc).mono fun h => ⟨h.1, h.2.trans (by norm_num)⟩

theorem Here.quiet (hx : Here .cyl C r x) (hc : Arena C) : Quiet (C.pluck x) :=
  ⟨deck_bound (hx.deck hc), solder_small x⟩

theorem Studio.vertex (hc : Studio C) : Quiet (C.pluck C.vertex) :=
  (hc.peg .cyl).quiet hc.toArena

theorem Here.pluck [StageOK] (hx : Here .cyl C r x) (hc : Studio C) :
    ‖C.pluck x - C.pluck C.vertex‖ ≲ C.R := by
  have hv : Here .cyl C ⊤ C.vertex := hc.peg .cyl
  change max ‖C.chart.focus x - C.chart.focus C.vertex‖
    ‖bothSolder pump x - bothSolder pump C.vertex‖ ≲ C.R
  have a := (deck_dist (hx.deck hc.toArena) (hv.deck hc.toArena)).2.trans (hx.vertex hc)
  apply (Bound.of_le (.of_forall (le_max_of_le_left (norm_nonneg _)))
    (.of_forall (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)))).trans
  ugrow [a, hx.solder hc]

variable [TieSym]

omit [StageDuo] in
theorem Here.vibration (hx : Here .cyl C r x) (hc : Studio C)
    (a k p : Hy ℝ) (d d' : Hy (V 4)) :
    Ev (vibration C.chart a k p d d' (C.pluck x) =
      tieBeam x.2 (bothSolder pump x) a (C.chart.freq (C.chart.focus x)) k p d d') := by
  filter_upwards [hx.deck hc.toArena] with _ hx
  rw [Core.vibration, show (C.chart.pt (C.pluck x).1).2 = x.2 from hx.space_eq]
  rfl

omit [StageDuo] in
theorem Studio.vibration (hc : Studio C)
    (a k p : Hy ℝ) (d d' : Hy (V 4)) :
    Ev (vibration C.chart a k p d d' (C.pluck C.vertex) =
      tieBeam C.head.q C.head.e a C.head.matrix k p d d') := by
  simp only [Cell.head_matrix]
  exact (hc.peg .cyl).vibration hc ..

variable [BeamAPI]

theorem beam_echo [StageOK] (hx : Here .cyl C r x) (hc : Studio C)
    {a k p : Hy ℝ} (hk : CapScales k a) (hp : CapScales p a)
    {d d' : Hy (V 4)} (hd : Ev (‖d‖ ≤ 0.9)) (hd' : Ev (‖d'‖ ≤ 0.9)) :
    Echo (k ^ 3 * p ^ 4)
      (tieBeam x.2 (bothSolder pump x) a (C.chart.freq (C.chart.focus x)) k p d d')
      (tieBeam C.head.q C.head.e a C.head.matrix k p d d') := by
  refine Echo.congr ?_ ((hx.vibration hc ..).mono Eq.symm) ((hc.vibration ..).mono Eq.symm)
  have jet (z : Hy Pluck) (hz : Quiet z) :=
    vibration_jet C.chart faint hk hp hd hd' hz 0
  simp only [pow_zero, div_one] at jet
  have q := hx.quiet hc.toArena
  have lip := Deck.jet_lip (fun z h => (jet z (q.segment hc.vertex h)).jet)
  exact ⟨(jet _ q).val, lip.trans
    (by ugrow [hx.pluck hc, dust_scale, hc.scale.dust_scale])⟩

end

/-! ## One tie kernel -/

open Years
variable {e : Hy Event} {w : Hy Shade} {p : Hy ℝ}

omit [Request] [Design] [Scene] in
private theorem short (X : Hy (V 4)) : Ev (‖intoCube X‖ ≤ 0.9) :=
  .of_forall ((norm_intoCube X).trans (by norm_num))

theorem Match.delta {x y : Hy ESU} {X Y : Hy (V 4)} (hx : Match .cyl C view x X)
    (hy : Match .cyl C view y Y) (hc : Arena C) :
    Ev (C.chart.focus x - C.chart.focus y = intoCube (X - Y)) := by
  filter_upwards [hx.eq, hy.eq, hx.cube hc, hy.cube hc] with _ ex ey hx hy
  change C.focus .cyl x - C.focus .cyl y = _
  rw [← ex, ← ey, ← cube_sub X Y]
  exact (intoCube_eq (((norm_sub_le ..).trans (add_le_add hx hy)).trans_lt (by norm_num))).symm

section
variable [Mosaic] [Stage] [Span]

omit [Stage] [Span] in
theorem curtain (hc : Arena C) (he : Home C e) {x : Hy ESU}
    (hx : Here .cyl C view x) :
    Echo 1 (e.tile.curtain x * C.half .cyl (C.base .cyl)) 1 := by
  have a := hc.half_echo (hc.mem_halo (hx.near hc))
  let u : Hy ℝ := C.chart.half (C.chart.focus x)
  have b : u ≐ 1 := Deck.half C.chart (deck_bound (hx.deck hc))
  refine (a.symm.scale (.refl (show ‖u⁻¹‖ ≲[faint] 1 by ugrow [b]))).congr ?_ ?_
  · filter_upwards [hx.chart hc, he.chart] with _ hx e1
    rw [Tile.curtain_eq (e1 ▸ hx.1), Tile.trim, e1,
      meshCap_eq_one (show ‖C.chart.focus x‖ ≤ 1/6 from hx.2.trans (by norm_num)), one_mul]
    rfl
  · exact .of_forall (inv_mul_cancel₀ (C.chart.half_pos _).ne').symm

/-- A core tie kernel and model (including a window). -/
structure Reed (C : Hy Cell) (e : Hy Event) (w : Hy Shade) (p : Hy ℝ) : Prop where
  studio : Studio C
  spherical : Ev C.head.Spherical
  window : WindowModel C e w
  k : High C e.k
  pHigh : High C p
  le : Ev (e.k ≤ p)

abbrev opening (e : Event) : ℝ :=
  e.tile.aperture e.k

abbrev kernelCost (e : Event) (p : ℝ) := e.k ^ 3 * p ^ 4

namespace Reed

variable (h : Reed C e w p)
include h

section
omit [LocalGeoAPI]

theorem cost : kernelCost e p ≐[coarse] 1 := by
  unfold kernelCost
  ugrow [h.k.poly h.studio.scale, h.pHigh.poly h.studio.scale]

theorem basic : Ev (1 ≤ e.k ∧ e.k ≤ p ∧ e.tile ∈ tiles e.k) := by
  filter_upwards [h.k.one_le, h.le, h.window.tile] with _ a b c using ⟨a, b, c⟩

variable [Pace] [MosaicOK]

theorem scale :
    Ev (0 < opening e) ∧ (opening e ≐[faint] (e.k * C.R) ^ (-1/3 : ℝ)) := by
  unfold opening Tile.aperture
  ugrow [h.k.fast, h.studio.scale.fast, h.window.radius, h.window.limits]

theorem width : 1 ≺[faint] e.k * opening e * C.R * pitch := by
  ugrow [h.scale, h.k.pitch_sep, h.k.fast, h.studio.scale.fast, pitch_scale]

theorem kCap : CapScales e.k (opening e) where
  k_pos := h.k.pos
  a_pos := h.scale.1
  a_le := by ugrow [h.scale, h.k.fast, h.studio.scale.fast]
  wide := by ugrow [h.scale, h.k.fast, h.studio.scale.fast]

theorem pCap : CapScales p (opening e) :=
  { h.kCap with
    k_pos := h.pHigh.pos
    wide := by ugrow [h.kCap.wide, h.le, h.k.pos] }

theorem audible {E : Type} [NormedAddCommGroup E] {x : Hy E} {d d' : Hy ℝ}
    (hd : Ev (0 ≤ d)) (hd' : Ev (0 ≤ d'))
    (hx : ∀ n : ℕ, ‖x‖ ≲[faint]
      kernelCost e p / (1 + e.k * opening e * d + p * opening e * d') ^ n) :
    Audible (d ≺ C.R * pitch ∧ d' ≺ C.R * pitch) x := by
  refine ⟨by ugrow [hx 0, h.cost, faint_coarse], fun hn => power_decay ?_ h.cost.1 hx⟩
  by_contra hb
  exact hn (by ugrow [hb, hd, hd', h.width, h.scale.1, h.le, h.k.pos])

end

variable [TieSym] [Pace] [MosaicOK]

theorem left [TieKernelAPI] (x y z : Hy ESU) :
    Audible (Here .cyl C booth y ∧ cdist x y ≺ C.R ∧ cdist y z ≺ C.R)
      (tieKernel e.tile e.k p x y z) := by
  have a := h.audible (.of_forall (cdist_nonneg x y)) (.of_forall (cdist_nonneg y z))
    (x := tieKernel e.tile e.k p x y z) (by
      intro n
      unfold kernelCost opening
      ugrow [kernel_est h.basic x y z n])
  by_cases he : Ev (tieKernel e.tile e.k p x y z = 0)
  · exact Audible.zero.congr he
  have hy := h.window.here (((kernel_exact h.basic).and (ev_not.mpr he)).mono fun v =>
    left_ne_zero_of_mul (v.1.support v.2).1)
  exact a.mono fun u => ⟨hy, by ugrow [u, pitch_scale]⟩

omit [Pace] [MosaicOK] in
theorem model (X Y Z : Hy (V 4)) :
    Ev (preKernel C.head e p X Y Z =
      tieBeam C.head.q C.head.e (opening e) C.head.matrix e.k p
        (intoCube (X - Y)) (intoCube (Y - Z))) := by
  filter_upwards [h.spherical, h.k.pos, h.pHigh.pos] with _ hs hk hp
  obtain ⟨l, hl⟩ := intoCube_shift (X - Y)
  obtain ⟨l', hl'⟩ := intoCube_shift (Y - Z)
  rw [hl, hl']
  exact (funext (hs.beam_grid hk hp (opening e) (X-Y) (Y-Z) l l')).symm

variable [BeamAPI] [StageDuo]

theorem right (X Y Z : Hy (V 4)) :
    Audible (There .cyl C booth Y ∧ Touch C X Y ∧ Touch C Y Z)
      (w Y • preKernel C.head e p X Y Z) := by
  apply (h.window.stereo C.vertex Y).right.smul
  refine (Audible.congr ?_ (h.model X Y Z))
  refine Audible.congr ?_ ((h.studio.vibration ..).mono Eq.symm)
  exact h.audible (.of_forall (norm_nonneg _)) (.of_forall (norm_nonneg _)) fun n =>
    (vibration_jet C.chart faint h.kCap h.pCap (short _) (short _) h.studio.vertex n).val

theorem echo [StageOK] {x y z : Hy ESU} {X Y Z : Hy (V 4)} (hx : Match .cyl C view x X)
    (hy : Match .cyl C view y Y) (hz : Match .cyl C view z Z) :
    Echo (kernelCost e p)
      (C.jac .cyl ^ 2 • tieKernel e.tile e.k p x y z)
      (w Y • preKernel C.head e p X Y Z) := by
  have c := h.studio.toArena
  have b := beam_echo hy.here h.studio h.kCap h.pCap (short (X-Y)) (short (Y-Z))
  have f {u : Hy ESU} := curtain c h.window.toHome (x := u)
  refine ((((b.scale ((h.window.stereo y Y).echo hy)).scale (f hx.here)).scale
    (f hy.here)).scale ((f hz.here).scale (f hy.here))).congr ?_ ?_
  · filter_upwards [h.window.chart, hy.here.untrim h.studio h.k.one_le,
      hx.delta hy c, hy.delta hz c] with _ he hs d d'
    rw [BeamAPI.kernel_eq, he, d, d', hs.1, Complex.coe_smul]
    simp only [smul_smul, smul_eq_mul, Cell.jac, opening]
    refine congrArg₂ (· • ·) ?_ rfl
    ring
  · filter_upwards [h.model X Y Z] with _ he
    simp only [he, one_smul]

theorem stereo [StageOK] [TieKernelAPI] (x y z : Hy ESU) (X Y Z : Hy (V 4)) :
    Stereo (kernelCost e p)
      (Match .cyl C view x X ∧ Match .cyl C view y Y ∧ Match .cyl C view z Z)
      (Here .cyl C booth y ∧ cdist x y ≺ C.R ∧ cdist y z ≺ C.R)
      (There .cyl C booth Y ∧ Touch C X Y ∧ Touch C Y Z)
      (C.jac .cyl ^ 2 • tieKernel e.tile e.k p x y z)
      (w Y • preKernel C.head e p X Y Z) where
  left := (h.left x y z).scale (by ugrow [h.studio.toArena.jac_rate .cyl, faint_coarse])
  right := h.right X Y Z
  echo m := h.echo m.1 m.2.1 m.2.2

end Reed

end

/-! ## Iterated integration -/

section
omit [Request] [Design] [Scene] [LocalGeoAPI]

theorem hint_tvol {n : ℕ} {f : V n → ℂ} (hf : Continuous f) :
    hintegral tvol f = ∫ X, f X ∂tvol :=
  hintegral_eq _ (integrable_tvol hf)

variable [BaseAPI] [Period]

theorem hint_cyl {f : ESU → ℂ} (hf : Continuous f) :
    hintegral cylVol f = ∫ x, f x ∂cylVol :=
  hintegral_eq _ (memLp_one_iff_integrable.mp (memLp_cylVol hf))

theorem continuous_hint_cyl {D : Type} [TopologicalSpace D] [LocallyCompactSpace D]
    [FirstCountableTopology D] {f : D → ESU → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => hintegral cylVol (f x)) := by
  have h x : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  simp_rw [hint_cyl (h _)]
  unfold cylVol timeVol
  rw [restrict_Ioc_eq_restrict_Icc,
    show area3 = area3.restrict Set.univ by rw [Measure.restrict_univ], Measure.prod_restrict]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_univ)

end

variable [BaseAPI] {A B : Hy ℝ}

section
variable {check left right : Prop}

private theorem one_integral {f : Hy (ESU → ℂ)} {g : Hy (V 4 → ℂ)} (hc : Arena C)
    (ha : 1 ≲[coarse] A) (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (h : ∀ (y : Hy ESU) (Y : Hy (V 4)),
      Stereo A (check ∧ Match .cyl C view y Y)
        (left ∧ Here .cyl C view y) (right ∧ There .cyl C view Y)
        (C.jac .cyl • f y) (g Y)) :
    Stereo (C.R ^ 4 * A) check left right (hintegral cylVol f) (hintegral tvol g) := by
  refine ((hc.pocket .cyl view).integral_absorb ha
    (hf.mono fun v => v.aestronglyMeasurable) (hg.mono fun v => v.aestronglyMeasurable)
    (fun y Y => (h y Y).relabel id (fun v => ⟨v.1, fun _ => v.2⟩)
      (fun v => ⟨v.1, fun _ => v.2⟩))).congr (hf.mono hint_cyl) (hg.mono hint_tvol)

private theorem two_integrals {f : Hy (ESU → ESU → ℂ)} {g : Hy (V 4 → V 4 → ℂ)}
    (hc : Arena C) (ha : 1 ≲[coarse] A)
    (hf : Ev (Continuous (Function.uncurry f))) (hg : Ev (Continuous (Function.uncurry g)))
    (h : ∀ (y z : Hy ESU) (Y Z : Hy (V 4)),
      Stereo A ((check ∧ Match .cyl C view y Y) ∧ Match .cyl C view z Z)
        ((left ∧ Here .cyl C view y) ∧ Here .cyl C view z)
        ((right ∧ There .cyl C view Y) ∧ There .cyl C view Z)
        (C.jac .cyl ^ 2 • f y z) (g Y Z)) :
    Stereo (C.R ^ 4 * (C.R ^ 4 * A)) check left right
      (hintegral cylVol fun y => hintegral cylVol (f y)) (hintegral tvol fun Y => hintegral tvol (g Y)) := by
  refine one_integral hc (by ugrow [ha, show C.R ^ 4 ≐[coarse] 1 from hc.scale.vol_scale .cyl])
    (hf.mono continuous_hint_cyl) (hg.mono continuous_hintegral) ?_
  intro y Y
  have hf' : Ev (Continuous (C.jac .cyl • f y)) :=
    hf.mono fun v => continuous_const.smul (v.comp (continuous_const.prodMk continuous_id))
  have hg' : Ev (Continuous (g Y)) :=
    hg.mono fun v => v.comp (continuous_const.prodMk continuous_id)
  refine (one_integral hc ha hf' hg' ?_).congr
    (.of_forall (LinearMap.map_smul_of_tower ..).symm) (.of_forall rfl)
  intro z Z
  simpa only [Pi.smul_apply, smul_smul, sq] using h y z Y Z

end

section
variable {I : Type} [Fintype I] {zone : CylZone}

omit [LocalGeoAPI] in
theorem Link.splice {f : Hy (ESU → I → ℂ)} {g : Hy (V 4 → I → ℂ)}
    (h : Link C zone A f g) (hf : Ev (Continuous f)) (hp : Ev (Per f))
    (hg : Ev (Continuous g)) :
    Splice C zone A (coeff f) g where
  lit := by
    filter_upwards [hf, hp] with _ hf hp
    exact ⟨fits_coeff (memLp_cylVol hf), by rwa [toFn_coeff hp hf]⟩
  cont := hg
  link := h.congr ((hp.and hf).mono fun v => toFn_coeff v.1 v.2) (.of_forall rfl)

private theorem two_splice {f : Hy (ESU → I → ESU → ESU → ℂ)}
    {g : Hy (V 4 → I → V 4 → V 4 → ℂ)}
    (hc : Arena C) (ha : 1 ≲[coarse] A) (hs : Stable C zone)
    (hf : Ev (∀ i, Continuous fun x : (ESU × ESU) × ESU => f x.1.1 i x.1.2 x.2))
    (hp : Ev (Per f))
    (hg : Ev (∀ i, Continuous fun X : (V 4 × V 4) × V 4 => g X.1.1 i X.1.2 X.2))
    (h : ∀ (i : I) (x y z : Hy ESU) (X Y Z : Hy (V 4)),
      Stereo A (((zone.check ∧ Match .cyl C view x X) ∧
          Match .cyl C view y Y) ∧ Match .cyl C view z Z)
        ((zone.left x ∧ Here .cyl C view y) ∧ Here .cyl C view z)
        ((zone.right X ∧ There .cyl C view Y) ∧ There .cyl C view Z)
        (C.jac .cyl ^ 2 • f x i y z) (g X i Y Z)) :
    Splice C zone (C.R ^ 4 * (C.R ^ 4 * A))
      (coeff fun x i => hintegral cylVol fun y => hintegral cylVol (f x i y))
      (fun X i => hintegral tvol fun Y => hintegral tvol (g X i Y)) := by
  apply Link.splice
  · refine ⟨hs, fun x X => Stereo.pi fun i => two_integrals hc ha ?_ ?_
      (fun y z Y Z => h i x y z X Y Z)⟩
    · exact hf.mono fun v => (v i).comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    · exact hg.mono fun v => (v i).comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  · exact hf.mono fun v => continuous_pi fun i => continuous_hint_cyl (continuous_hint_cyl (v i))
  · filter_upwards [hp] with _ hp x
    simp only [hp x]
  · exact hg.mono fun v => continuous_pi fun i =>
      continuous_hintegral (continuous_hintegral (v i))

end

/-! ## Comparing pre-cutoff fields -/

abbrev overlap (C : Hy Cell) (U V' : CylZone) : CylZone :=
  (.patch C : CylZone).meet (U.meet V')

variable {U V' : CylZone}

omit [BaseAPI] in
theorem Stable.overlap' (hu : Stable C U) (hv : Stable C V') (hc : Arena C) :
    Stable C (overlap C U V') :=
  (Stable.area hc booth).meet (hu.meet hv)

section
variable [Pace] [Mosaic] [MosaicOK] [Stage] [StageDuo] [StageOK] [Span]
variable [TieSym] [BeamAPI] [TieKernelAPI]

theorem Reed.integrate (h : Reed C e w p)
    {u v : Hy RawField} {f g : Hy Signal}
    (hu : Splice C U A u f) (hv : Splice C V' B v g)
    (ha : 1 ≲[coarse] A) (hb : 1 ≲[coarse] B) :
    Splice C (overlap C U V') (C.R ^ 4 * (C.R ^ 4 * (B * (kernelCost e p * A))))
      (coeff (tieKernelOp e.tile e.k p (toFn u) (toFn v)))
      (fun X i => hintegral tvol fun Y => hintegral tvol fun Z =>
        w Y * (g Y ⬝ᵥ preKernel C.head e p X Y Z i *ᵥ f Z)) := by
  have c := h.studio.toArena
  unfold tieKernelOp
  refine two_splice c (by ugrow [ha, hb, h.cost])
    (hu.link.stable.overlap' hv.link.stable c) ?_ ?_ ?_ ?_
  · filter_upwards [hu.lit, hv.lit, kernel_exact h.basic] with _ hu hv he i
    have acc : Continuous (fun x : (ESU × ESU) × ESU =>
        tieKernel e.tile e.k p x.1.1 x.1.2 x.2) :=
      he.continuous.comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact (hv.cont.comp continuous_fst.snd).dotProduct
      (((continuous_apply i).comp acc).matrix_mulVec (hu.cont.comp continuous_snd))
  · filter_upwards [kernel_exact h.basic] with _ he x
    funext i y z
    simp only [he.per_x y z x]
  · filter_upwards [hu.cont, hv.cont, h.window.window.continuous,
      h.spherical, h.k.pos, h.pHigh.pos] with _ hf hg hw hs hk hp i
    exact (hw.comp continuous_fst.snd).mul ((hg.comp continuous_fst.snd).dotProduct
      ((hs.kernel_cont hk hp i).matrix_mulVec (hf.comp continuous_snd)))
  · intro i x y z X Y Z
    have t := (hv.link.stereo y Y).dot
      (((h.stereo x y z X Y Z).eval i).mulVec (hu.link.stereo z Z))
    refine (t.relabel ?_ ?_ ?_).congr ?_ ?_
    · rintro ⟨⟨⟨⟨-, a, b⟩, hx⟩, hy⟩, hz⟩
      exact ⟨⟨b, hy⟩, ⟨hx, hy, hz⟩, a, hz⟩
    · rintro ⟨b, ⟨hy, d, d'⟩, a⟩
      have d'' : cdist z y ≺ C.R := by
        have e : Ev (cdist z y = cdist y z) := .of_forall (cdist_comm ..)
        ugrow [d', e]
      exact ⟨⟨⟨hy.shift c d, hu.link.stable.shift (hu.link.stable.shift a d') d,
        hv.link.stable.shift b d⟩, hy.mono booth_le_view⟩,
        (hy.shift c d'').mono booth_le_view⟩
    · rintro ⟨b, ⟨hy, d, d'⟩, a⟩
      have hy' : There .cyl C view Y :=
        hy.imp (fun _ m => m.mono booth_le_view)
      exact ⟨⟨⟨hy.touch c d.symm, hu.link.stable.touch a (d.trans d').symm,
        hv.link.stable.touch b d.symm⟩, hy'⟩, hy'.touch c d'⟩
    · exact .of_forall (by intro; simp only [Pi.smul_apply, Matrix.smul_mulVec, dotProduct_smul])
    · exact .of_forall (by
        intro
        simp only [Pi.smul_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])

end

section
omit [LocalGeoAPI] [BaseAPI]
variable {u v : Hy RawField} {f g : Hy Signal}

theorem Splice.zero (hs : Stable C U) : Splice (I := Ix.State) C U A 0 0 where
  lit := .of_forall Lit.zero
  cont := .of_forall continuous_const
  link := (Link.zero hs).congr (.of_forall (map_zero ..)) (.of_forall rfl)

theorem Splice.add (hu : Splice C U A u f) (hv : Splice C U A v g) :
    Splice C U A (u + v) (f + g) where
  lit := (hu.lit.and hv.lit).mono fun x => x.1.add x.2
  cont := (hu.cont.and hv.cont).mono fun x => x.1.add x.2
  link := (hu.link.add hv.link).congr (.of_forall (map_add ..)) (.of_forall rfl)

theorem Splice.average (hu : Splice C (overlap C U V') A u f)
    (hv : Splice C (overlap C V' U) A v g) :
    Splice C (overlap C U V') A ((2 : ℂ)⁻¹ • (u + v)) ((2 : ℂ)⁻¹ • (f + g)) := by
  have hv' : Splice C (overlap C U V') A v g :=
    ⟨hv.lit, hv.cont, hv.link.relabel hu.link.stable (fun x => ⟨x.1, x.2.2, x.2.1⟩)
      (fun _ x => ⟨x.1, x.2.2, x.2.1⟩)
      (fun _ x => ⟨x.1, x.2.2, x.2.1⟩)⟩
  exact ((hu.add hv').smul (B := 1) _ (by ugrow []) (by ugrow [])).mono (by ugrow [])

end

/-- Before-cutoff model for a tied field. -/
def Playback (C : Hy Cell) (k : Hy ℝ) (U : CylZone) (v : Hy RawField) (f : Hy Signal) : Prop :=
  ∃ u : Hy RawField, Ev (v = cut k u) ∧
    Splice C U (C.P ^ 3 * (C.R * C.P) ^ 16) u f

section
variable [Stage] [KitSym] [Kit]

/-- A model as in `Candle` for an ordinary slot at a dyadic frequency. -/
structure Mic (C : Hy Cell) (p : Hy ℝ) (U : CylZone) (x : Hy RunField) (l : Hy Clip) : Prop extends
    Candle C p U x l where
  band : Band C p

variable [Pace] [Mosaic] [MosaicOK] [StageDuo] [StageOK] [Span]
variable [TieSym] [BeamAPI] [TieKernelAPI] [BandsAPI]
variable {x y : Hy RunField} {l l' : Hy Clip} {q : Hy ℝ}

private theorem Playback.term (hc : InTune C) (he : WindowModel C e w) (hk : High C e.k)
    (hx : Mic C p U x l) (hy : Mic C q V' y l') (hle : Ev (e.k ≤ p)) :
    Playback C e.k (overlap C U V')
      (tieRaw e.tile e.k p q (injectPair x) (injectPair y)) (preTerm C.head e w p q l l') := by
  have h : Reed C e w p :=
    ⟨hc.toStudio, hc.symbol.mono (fun v => v.toSpherical), he, hk, hx.high, hle⟩
  have hb : 1 ≲[coarse] C.P ^ 2 * (C.R * C.P) ^ 4 := by ugrow [hc.scale.fast]
  refine ⟨_, .of_forall rfl, (h.integrate hx.fast hy.fast hb hb).mono ?_⟩
  unfold kernelCost
  ugrow [hk.high, hx.high.high]

theorem Mic.play (hc : InTune C) (he : WindowModel C e w) (hk : Band C e.k)
    (hx : Mic C p U x l) (hy : Mic C q V' y l') :
    Playback C e.k (overlap C U V')
      (e.correction p q x y) (pre C.head e w p q l l') := by
  have eq : Ev (e.correction p q x y = tieBlock e.tile e.k p q (injectPair x) (injectPair y)) := by
    filter_upwards [he.flip, hk.band, hx.band.band, hy.band.band] with _ hf hk hp hq
    simp [Event.correction, hk, hp, hq, Event.turnRaw, hf]
  by_cases h : Ev (e.tile.Ties e.k p q)
  · have le : Ev (e.k ≤ min p q) := by
      filter_upwards [hk.one_le, h] with _ hk h
      linarith [h.2.1]
    obtain ⟨u, eu, hu⟩ := Playback.term hc he hk.toHigh hx hy
      (le.mono fun a => (le_min_iff.mp a).1)
    obtain ⟨v, ev, hv⟩ := Playback.term hc he hk.toHigh hy hx
      (le.mono fun a => (le_min_iff.mp a).2)
    refine ⟨_, ?_, (hu.average hv).congr (.of_forall rfl) ?_⟩
    · filter_upwards [eq, h, eu, ev] with _ he h eu ev
      rw [he, tieBlock, ite_eq_left h, eu, ev, map_smul, map_add]
    · filter_upwards [h] with _ h; rw [pre, ite_eq_left h]
  · have hs := hx.fast.link.stable.overlap' hy.fast.link.stable hc.toArena
    refine ⟨_, ?_, (Splice.zero hs).congr (.of_forall rfl) ?_⟩
    · filter_upwards [eq, ev_not.mpr h] with _ he h
      rw [he, tieBlock, ite_eq_right h, map_zero]
    · filter_upwards [ev_not.mpr h] with _ h; rw [pre, ite_eq_right h]

end

/-! ## Integration -/

/-- Comparison for forms. There is a density factor on the model side. -/
def Hearing (C : Hy Cell) (U : CylZone) (A : Hy ℝ) (x y : Hy ℂ) : Prop :=
  Stereo A U.check True (∃ X : Hy (V 4), U.right X) x (C.jac .cyl • y)

namespace Hearing

variable {x y x' y' : Hy ℂ}
section
omit [LocalGeoAPI] [BaseAPI]

theorem echo (h : Hearing C U A x y) (hu : U.check) : Echo A x (C.jac .cyl • y) :=
  Stereo.echo h hu

theorem mono (h : Hearing C U A x y) (ha : A ≲[faint] B) : Hearing C U B x y :=
  Stereo.mono h ha

theorem congr (h : Hearing C U A x y) (hx : Ev (x' = x)) (hy : Ev (y' = y)) :
    Hearing C U A x' y' :=
  Stereo.congr h hx (hy.mono (congrArg _))

theorem relabel (h : Hearing C U A x y) (hc : V'.check → U.check)
    (hr : ∀ X : Hy (V 4), U.right X → V'.right X) :
    Hearing C V' A x y :=
  Stereo.relabel h hc id (Exists.imp hr)

theorem add (h : Hearing C U A x y) (h' : Hearing C U A x' y') :
    Hearing C U A (x + x') (y + y') :=
  (Stereo.add h h').congr (.of_forall rfl) (.of_forall (smul_add ..))

theorem scale (h : Hearing C U A x y) {k : Hy ℝ} (hk : k ≲[faint] 1) :
    Hearing C U A (k • x) (k • y) :=
  (Stereo.scale h (.unit (by ugrow [hk]))).congr (.of_forall rfl) (.of_forall (smul_comm ..))

theorem half (h : Hearing C U A x y) : Hearing C U A (x / 2) (y / 2) := by
  refine (h.scale (k := 2⁻¹) (by ugrow [])).congr ?_ ?_ <;>
    apply Ev.of_forall <;> intro <;> rw [Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, div_eq_inv_mul]

end

omit [BaseAPI]

theorem audible (h : Hearing C U A x y) (hc : Arena C) :
    Audible (∃ X : Hy (V 4), U.right X) y :=
  (Stereo.right h).smaller (by simp only [norm_smul]; ugrow [hc.jac_rate .cyl, faint_coarse])

end Hearing

/-- Continuous pair for a scalar integrand. -/
structure Cord (C : Hy Cell) (U : CylZone) (A : Hy ℝ) (f : Hy (ESU → ℂ)) (g : Hy Shade) : Prop where
  link : Link C U A f g
  left : Ev (Continuous f)
  right : Ev (Continuous g)

namespace Cord

variable {f f' : Hy (ESU → ℂ)} {g g' : Hy Shade}

theorem hint (h : Cord C U A f g) (hc : Arena C) (ha : 1 ≲[coarse] A)
    (hl : ∀ x : Hy ESU, U.left x → Here .cyl C booth x)
    (hr : ∀ X : Hy (V 4), U.right X → There .cyl C booth X) :
    Hearing C U (C.R ^ 4 * A) (hintegral cylVol f) (hintegral tvol g) := by
  apply Hearing.congr _ (h.left.mono hint_cyl) (h.right.mono hint_tvol)
  exact h.link.integral hc (fun x hx => (hl x hx).mono booth_le_view)
    (fun X hx => (hr X hx).imp fun _ ha => ha.mono booth_le_view) ha
    (h.left.mono fun v => v.aestronglyMeasurable) (h.right.mono fun v => v.aestronglyMeasurable)

omit [LocalGeoAPI] [BaseAPI]

theorem mul (h : Cord C U A f g) (h' : Cord C V' B f' g') :
    Cord C (U.meet V') (A * B) (fun x => f x * f' x) (fun X => g X * g' X) :=
  ⟨h.link.mul h'.link, (h.left.and h'.left).mono (fun v => v.1.mul v.2),
   (h.right.and h'.right).mono (fun v => v.1.mul v.2)⟩

theorem add (h : Cord C U A f g) (h' : Cord C U A f' g') :
    Cord C U A (f + f') (g + g') :=
  ⟨h.link.add h'.link, (h.left.and h'.left).mono (fun v => v.1.add v.2),
   (h.right.and h'.right).mono (fun v => v.1.add v.2)⟩

theorem sum {I : Type} [Fintype I] {a : Hy (ESU → I → ℂ)} {b : Hy (V 4 → I → ℂ)}
    (hs : Stable C U)
    (h : ∀ i : I, Cord C U A (fun x => a x i) (fun X => b X i)) :
    Cord C U A (fun x => ∑ i, a x i) (fun X => ∑ i, b X i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero hs, .of_forall continuous_const, .of_forall continuous_const⟩
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Cord

omit [LocalGeoAPI] [BaseAPI] in
theorem Splice.cord {I : Type} [Fintype I] {u : Hy (CField I)} {f : Hy (V 4 → I → ℂ)}
    (h : Splice C U A u f) (i : I) : Cord C U A (fun x => toFn u x i) (fun X => f X i) :=
  ⟨h.link.eval i, h.lit.mono fun v => (continuous_apply _).comp v.cont,
   h.cont.mono fun v => (continuous_apply _).comp v⟩

/-! ## Pairings through a cutoff -/

omit [Request] [Design] [Scene] [LocalGeoAPI] in
theorem cbra_lit [Period] {x y : RawField} (hx : Lit x) (hy : Lit y) :
    cbra x y = hintegral cylVol (fun u => toFn x u ⬝ᵥ toFn y u) := by
  rw [hint_cyl (hx.cont.dotProduct hy.cont)]
  have e : cbar x = barOp x := by funext i; rw [cbar_apply]; rfl
  have e' : barOp x = coeff (fun u => star (toFn x u)) := by
    rw [← barOp_coeff, coeff_toFn hx.fits]
  calc
    _ = pair (coeff fun u => star (toFn x u)) (coeff (toFn y)) := by
      rw [cbra, e, e', coeff_toFn hy.fits]
    _ = _ := by
      rw [pair_coeff (memLp_cylVol hx.cont.star) (memLp_cylVol hy.cont)]
      simp only [star_star]

variable {W W' : CylZone} {q : Hy ℝ}

section
variable {x y : Hy RawField} {f g : Hy Signal}

theorem Playback.test [CutAPI] (h : Playback C p (overlap C U V') x f)
    (hc : Arena C) (hp : High C p) (hb : 1 ≲[coarse] B)
    (hy : Splice C W B (cut p y) g) :
    Hearing C ((U.meet V').meet W) (C.R ^ 4 * ((C.P ^ 3 * (C.R * C.P) ^ 16) * B))
      (cbra x y) (hears f g) := by
  obtain ⟨u, eq, hu⟩ := h
  have c : Cord C ((overlap C U V').meet W) ((C.P ^ 3 * (C.R * C.P) ^ 16) * B)
      (fun z => toFn u z ⬝ᵥ toFn (cut p y) z) (fun Z => f Z ⬝ᵥ g Z) :=
    .sum (hu.link.stable.meet hy.link.stable) (fun i => (hu.cord i).mul (hy.cord i))
  have k := c.hint hc (by ugrow [hc.scale.fast, hb]) (fun _ v => v.1.1) (fun _ v => v.1.1)
  refine (k.relabel (V' := (U.meet V').meet W) (fun v => ⟨⟨trivial, v.1⟩, v.2⟩)
    (fun _ v => ⟨v.1.2, v.2⟩)).congr ?_
    (.of_forall rfl)
  filter_upwards [eq, hp.one_le, hu.lit, hy.lit] with _ e hp hu hy
  rw [e, (cut_laws hp).cbra, cbra_lit hu hy]

variable [Stage] [KitSym] [BandsAPI] [CutAPI] [SnapAPI] [SnapFleetTorus] [KernelAPI] [RawKit]

theorem Playback.struck [Kit] [ThroughAPI] (h : Playback C p U x f)
    (hc : InTune C) (hp : High C p) (hq : High C q) (he : p ≐[.base] q) :
    Splice C U (C.P ^ 3 * (C.R * C.P) ^ 20) (cut q (opK x))
      (listen C.head p (bothSel C.head p q) f) := by
  obtain ⟨u, eq, hu⟩ := h
  refine ((hu.through hc hp hq (by ugrow [hc.scale.fast]) he).mono (by ugrow [])).congr
    (eq.mono (congrArg (fun z => cut q (opK z)))) (.of_forall rfl)

variable [Primitive] [KitPencil] [ExtractionBandsAPI]

theorem Playback.screen (h : Playback C p U x f) (hc : InTune C) (hp : High C p) :
    ScreenLink C U (C.P ^ 3 * (C.R * C.P) ^ 20) p x
      (display (listen C.head p (stateSel p) f) (listen C.head p (connSel C.head p) f)) := by
  obtain ⟨u, eq, hu⟩ := h
  exact ((hu.screen hc hp (by ugrow [hc.scale.fast])).mono (by ugrow [])).congr eq (.of_forall rfl)

end

/-! ## Cubic -/

section

open scoped ContDiff
variable [Stage] [StageOK] [StageDuo] [Pencil.API]

section
omit [BaseAPI]

private def input [StagePt] (x : ESU) : V 4 × Mat 4 4 :=
  (x.2.1, bothSolder pump x)

private def note (z : V 4 × Mat 4 4) :=
  AtI.triCell (reQ z.1, vecT 0 (-imQ z.1), reQ z.1 / 2) z.2

omit [Request] [Design] [Scene] [LocalGeoAPI] [Stage] [StageOK] [StageDuo] in
private theorem note_smooth : ContDiff ℝ ∞ note := by
  have m : ContDiff ℝ ∞ (fun z : V 4 × Mat 4 4 => vecT 0 (-imQ z.1)) := by
    rw [contDiff_pi]
    intro i
    simp only [vecT, arr4, Pi.neg_apply, imQ]
    split_ifs <;> fun_prop
  have r : ContDiff ℝ ∞ (fun z : V 4 × Mat 4 4 => reQ z.1) := by unfold reQ; fun_prop
  have h : ContDiff ℝ ∞ (fun z : V 4 × Mat 4 4 =>
      (((reQ z.1, vecT 0 (-imQ z.1), reQ z.1 / 2) : CEFE.Tcr), z.2)) :=
    (r.prodMk (m.prodMk (r.div_const _))).prodMk contDiff_snd
  have g := Pencil.API.triCell_smooth.comp h
  exact g

omit [LocalGeoAPI] [StageOK] [Pencil.API] in
private theorem input_bound (x : Hy ESU) : ‖input x‖ ≲ 1 := by
  obtain ⟨B, hB⟩ := (isCompact_univ (X := S3.carrier)).exists_bound_of_continuousOn
    (continuous_subtype_val.continuousOn)
  have h : Ev (‖x.2.1‖ ≤ B) := .of_forall (hB _ (Set.mem_univ _))
  change max ‖x.2.1‖ ‖bothSolder pump x‖ ≲ 1
  apply (Bound.of_le (.of_forall (le_max_of_le_left (norm_nonneg _)))
    (.of_forall (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)))).trans
  vgrow! [h, solder_small x]

private theorem tri_link (hc : Studio C) :
    Link (d := .cyl) C .all 1 (fun x => note (input x)) (fun _ => note (input C.vertex)) := by
  have h (x : Hy ESU) : ‖note (input x)‖ ≲[faint] 1 :=
    (smooth_jet_of_bound faint note_smooth (input_bound x)).val
  exact .all (fun x => by ugrow [h x, faint_coarse])
    (fun _ => by ugrow [h C.vertex, faint_coarse]) fun {x _} hx => by
      have d : ‖input x - input C.vertex‖ ≲ C.R := by
        have hr : Ev (‖x.2.1 - C.vertex.2.1‖ ≤ cdist x C.vertex) :=
          .of_forall (by intro; rw [← dist_eq_norm, ← Subtype.dist_eq]; exact le_max_right ..)
        change max ‖x.2.1 - C.vertex.2.1‖
          ‖bothSolder pump x - bothSolder pump C.vertex‖ ≲ C.R
        apply (Bound.of_le (.of_forall (le_max_of_le_left (norm_nonneg _)))
          (.of_forall (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)))).trans
        ugrow [hr, hx.here.vertex hc, hx.here.solder hc]
      have lip := Deck.jet_lip fun _ hz => (smooth_jet_of_bound faint note_smooth
        (Deck.segment_bound (input_bound x) (input_bound C.vertex) hz)).jet
      exact ⟨h x, by ugrow [lip, d, hc.scale.dust_scale, dust_scale]⟩

private theorem tri_cord (hc : Studio C) (a i j) :
    Cord C .all 1 (fun x => note (input x) a i j)
      (fun _ => note (input C.vertex) a i j) := by
  refine ⟨(((tri_link hc).eval a).eval i).eval j, ?_, .of_forall continuous_const⟩
  filter_upwards [StageDuo.cm] with _ h
  have hi : Continuous input :=
    (continuous_subtype_val.comp continuous_snd).prodMk h.continuous
  exact (continuous_apply _).comp ((continuous_apply _).comp
    ((continuous_apply _).comp (note_smooth.continuous.comp hi)))

end

variable [RawKit] [RawBasic] [Pace] [Mosaic] [MosaicOK] [Span]

section
omit [BaseAPI] [StageOK] [StageDuo] [Pencil.API]

private def finger (C : Ix.a → Ix.Phase → Ix.Phase → ℂ) (c : Ix.a → ℂ)
    (u v : Ix.Phase → ℂ) : ℂ :=
  ∑ a, ∑ i, ∑ j, C a i j * c a * u i * v j

private def keyed [StagePt] (x : ESU) := finger (note (input x))

private theorem tri_body (hc : Studio C) (he : Home C e) (trim : Hy Bool)
    (u v w : Hy RawField) :
    Ev (e.tri trim u v w =
      hintegral cylVol fun x => (e.tile.weight x : ℂ) *
        keyed x (fun a => realizePhase u x (.inl a)) (realizePhase v x) (realizePhase w x)) := by
  have h : Ev (∀ x, e.tile.weight x ≠ 0 → sideSign x = 1 ∧ trimming trim e.k x = 1) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hn => ?_
    have hx := he.here hn
    exact (hx.sign hc).and ((hx.untrim hc he.k).mono fun v => v.2 _)
  filter_upwards [he.flip, h] with _ hf h
  unfold Event.tri
  apply congrArg
  funext x
  have eq : e.weight x = e.tile.weight x := by simp [Event.weight, Event.turn, hf]
  rw [eq]
  by_cases hx : e.tile.weight x = 0
  · simp [hx]
  · simp only [(h x hx).2, mul_one, Complex.real_smul, triAt,
      RawBasic.triCoeff_eq, (h x hx).1, Complex.ofReal_one, one_mul]
    rfl

end

omit [Request] [Design] [Scene] [LocalGeoAPI] [BaseAPI] [Stage] [StageOK] [StageDuo]
  [RawKit] [RawBasic] [Pace] [Mosaic] [MosaicOK] [Span] in
private theorem turn_key [StagePt] (C : Cell) (p : ℝ) (u v w : Display) :
    turn C.head p u v w =
      keyed C.vertex (p⁻¹ • conn u) (extract v) (extract w) := by
  rw [turn, ← triSum_eq_legTest]
  change (∑ a, (p⁻¹ • conn u) a * (extract v ⬝ᵥ Matrix.of (note (input C.vertex) a)
    *ᵥ extract w)) = _
  unfold keyed finger
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A display comparison, at a high frequency and non-negligible cost. -/
structure Showpiece (C : Hy Cell) (U : CylZone) (A p : Hy ℝ)
    (x : Hy RawField) (f : Hy PaneView) : Prop extends ScreenLink C U A p x f where
  high : High C p
  lower : 1 ≲[coarse] A

section

variable {r D : Hy ℝ} {u v z : Hy RawField} {f g h : Hy PaneView}

private theorem tri_compare (hc : Studio C) (he : WindowModel C e w) (trim : Hy Bool)
    (hu : Showpiece C U A p u f) (hv : Showpiece C V' B q v g) (hz : Showpiece C W D r z h) :
    Hearing C (U.meet (V'.meet W)) (C.R ^ 5 * A * B * D) (e.tri trim u v z)
      (hintegral tvol fun X => w X * turn C.head p (f X) (g X) (h X)) := by
  have weight : Cord C (.patch C) 1 (fun x => Complex.ofReal (e.tile.weight x)) w :=
    ⟨he.link hc.toArena, he.continuous.mono fun v => Complex.continuous_ofReal.comp v,
      he.window.continuous⟩
  have lo (a : Ix.a) :
      Cord C U (p⁻¹ * A) (fun x => realizePhase u x (.inl a))
        (fun X => (p⁻¹ • conn (f X)) a) :=
    ⟨(hu.low hu.high).eval a,
      hu.phase.lit.mono fun v => (continuous_apply _).comp v.cont,
      hu.connection.cont.mono fun v => (continuous_apply a).comp (v.const_smul p⁻¹)⟩
  have hs := ((Stable.all.meet hu.body.link.stable).meet hv.body.link.stable).meet hz.body.link.stable
  have t : Cord C ((((Zone.all).meet U).meet V').meet W) (1 * (p⁻¹ * A) * B * D)
      (fun x => keyed x (fun a => realizePhase u x (.inl a))
        (realizePhase v x) (realizePhase z x))
      (fun X => keyed C.vertex (p⁻¹ • conn (f X)) (extract (g X)) (extract (h X))) := by
    unfold keyed finger
    exact .sum hs fun a => .sum hs fun i => .sum hs fun j =>
      (((tri_cord hc a i j).mul (lo a)).mul (hv.phase.cord i)).mul (hz.phase.cord j)
  have d := (weight.mul t).hint hc.toArena
    (by ugrow [hu.lower, hv.lower, hz.lower, hu.high.poly hc.scale])
    (fun _ m => m.1) (fun _ m => m.1)
  simp only [turn_key]
  apply Hearing.congr _ (tri_body hc he.toHome trim u v z) (.of_forall rfl)
  exact (d.mono (by ugrow [hu.high.fast])).relabel
    (fun a => ⟨trivial, ⟨⟨trivial, a.1⟩, a.2.1⟩, a.2.2⟩)
    (fun _ a => ⟨a.2.1.1.2, a.2.1.2, a.2.2⟩)

theorem cube_compare (hc : Studio C) (he : WindowModel C e w) (trim : Hy Bool)
    (hu : Showpiece C U A p u f) (hv : Showpiece C V' B q v g) (hz : Showpiece C W D r z h) :
    Hearing C (U.meet (V'.meet W)) (C.R ^ 5 * A * B * D) (e.cube trim u v z)
      (cubic C.head w p q r f g h) := by
  have d1 := tri_compare hc he trim hu hv hz
  have d2 := (tri_compare hc he trim hv hz hu).relabel (V' := U.meet (V'.meet W))
    (fun a => ⟨a.2.1, a.2.2, a.1⟩) (fun _ a => ⟨a.2.2, a.1, a.2.1⟩)
  have d3 := (tri_compare hc he trim hz hu hv).relabel (V' := U.meet (V'.meet W))
    (fun a => ⟨a.2.2, a.1, a.2.1⟩) (fun _ a => ⟨a.2.1, a.2.2, a.1⟩)
  simp only [Event.cube, triShuffle]
  refine ((d1.add (d2.mono (by ugrow []))).add (d3.mono (by ugrow []))).half.congr
    (.of_forall rfl) (.of_forall ?_)
  intro _
  rw [cubic, ← map_add, ← map_add, div_eq_inv_mul,
    ← smul_eq_mul, ← map_smul]
  apply congrArg
  funext X
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wheel, div_eq_inv_mul, ← mul_add]
  rw [mul_left_comm]

end

end

/-! ## Forms -/

omit [Request] [Design] [Scene] [LocalGeoAPI] [BaseAPI] in
theorem vote_bound (k p q : ℝ) : |vote k p q| ≤ 1 := by
  unfold vote; split_ifs <;> norm_num

variable [Stage] [KitSym] [Kit] [RawKit] [BandsAPI] [CutAPI]
variable {r s : Hy ℝ} {e' : Hy Event} {w' : Hy Shade}
variable {x y z t : Hy RunField} {a b c d' : Hy Clip}

omit [LocalGeoAPI] [BaseAPI] in
theorem Mic.single [Primitive] [KitPencil] [ExtractionBandsAPI]
    (hx : Mic C p U x a) (hc : BasicScale C) :
    Showpiece C U (C.P ^ 2 * (C.R * C.P) ^ 20) p (Null.band p x) (plain C.head p a) :=
  ⟨(hx.screen hx.band).mono (by ugrow [hc.fast]), hx.high, by ugrow [hc.fast]⟩

variable [StageOK] [StageDuo] [Pace] [Mosaic] [MosaicOK] [Span] [TieSym] [BeamAPI] [TieKernelAPI]

section

variable [Primitive] [KitPencil] [ExtractionBandsAPI]

theorem compareA [RawBasic] [Pencil.API] (hc : InTune C)
    (he : WindowModel C e w) (trim : Hy Bool)
    (hx : Mic C e.k U x a) (hy : Mic C p V' y b) (hz : Mic C q W z c) :
    Hearing C (U.meet (V'.meet W)) (C.P * (C.R * C.P) ^ 100)
      (blockA e p q trim x y z)
      (formA C.head e w p q a b c) := by
  have hv : Ev (|vote e.k p q| ≤ 1) := .of_forall (vote_bound ..)
  have g := cube_compare hc.toStudio he trim
    (hx.single hc.scale) (hy.single hc.scale) (hz.single hc.scale)
  have h := (Mic.play hc he hx.band hy hz).test hc.toArena hx.high
    (by ugrow [hc.scale.fast]) hx.struck
  unfold blockA formA
  apply Hearing.add
  · exact (g.mono (by ugrow [hc.scale.fast])).scale (by ugrow [hv])
  · exact (h.mono (by ugrow [hc.scale.fast])).relabel
      (fun v => ⟨v.2, v.1⟩) (fun _ v => ⟨v.2, v.1⟩)

variable [SnapAPI] [SnapFleetTorus] [KernelAPI]

theorem Mic.pair_raw (hc : InTune C) (he : WindowModel C e w) (hk : Band C e.k)
    (hx : Mic C p U x a) (hy : Mic C q V' y b) :
    Showpiece C (overlap C U V') (C.P ^ 3 * (C.R * C.P) ^ 20) e.k
      (e.correction p q x y) (tied C.head e w p q a b) := by
  unfold tied
  exact ⟨(Mic.play hc he hk hx hy).screen hc hk.toHigh, hk.toHigh, by ugrow [hc.scale.fast]⟩

theorem Mic.pair (hc : InTune C) (he : WindowModel C e w) (hk : Band C e.k)
    (hx : Mic C p U x a) (hy : Mic C q V' y b) :
    Showpiece C (overlap C U V') (C.P ^ 2 * (C.R * C.P) ^ 20) e.k
      (C.P⁻¹ • e.correction p q x y) (C.P⁻¹ • tied C.head e w p q a b) :=
  ⟨((pair_raw hc he hk hx hy).scale _ (by ugrow [hc.scale.fast])).mono (by ugrow []),
    hk.toHigh, by ugrow [hc.scale.fast]⟩

theorem compareB [RawBasic] [Pencil.API] (hc : InTune C)
    (he : WindowModel C e w) (he' : WindowModel C e' w') (trim : Hy Bool) (hk : Band C e'.k)
    (hx : Mic C p U x a) (hy : Mic C q V' y b)
    (hz : Mic C r W z c) (ht : Mic C s W' t d') :
    Hearing C ((U.meet V').meet (W.meet W')) (C.P ^ 2 * (C.R * C.P) ^ 100)
      (blockB e p q e' r s trim x y z t)
      (formB C.head w p q e' w' r s a b c d') := by
  have h := cube_compare hc.toStudio he trim (Mic.pair_raw hc he' hk hz ht)
    (hx.single hc.scale) (hy.single hc.scale)
  unfold blockB formB
  exact (h.mono (by ugrow [hc.scale.fast])).relabel
    (fun v => ⟨⟨trivial, v.2⟩, v.1⟩) (fun _ v => ⟨v.2, v.1.2⟩)

end

variable [SnapAPI] [SnapFleetTorus] [KernelAPI] [ThroughAPI]

theorem compareC (hc : InTune C)
    (he : WindowModel C e w) (he' : WindowModel C e' w')
    (hk : Band C e.k) (hk' : Band C e'.k) (heq : e.k ≐[.base] e'.k)
    (hx : Mic C p U x a) (hy : Mic C q V' y b)
    (hz : Mic C r W z c) (ht : Mic C s W' t d') :
    Hearing C ((U.meet V').meet (W.meet W')) (C.P ^ 2 * (C.R * C.P) ^ 100)
      (blockC e p q e' r s x y z t)
      (formC C.head e w p q e' w' r s a b c d') := by
  have h := (Mic.play hc he' hk' hz ht).test hc.toArena hk'.toHigh (by ugrow [hc.scale.fast])
    ((Mic.play hc he hk hx hy).struck hc hk.toHigh hk'.toHigh heq)
  unfold blockC formC
  exact (h.mono (by ugrow [hc.scale.fast])).relabel
    (fun v => ⟨v.2, trivial, v.1⟩) (fun _ v => ⟨v.2.2, v.1⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
