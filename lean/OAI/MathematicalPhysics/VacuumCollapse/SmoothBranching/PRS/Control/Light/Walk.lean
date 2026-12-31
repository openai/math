module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Good

/-!
# The geometry used in exterior rollout

Here we collect consequences of the exact through-ray geometry for the
solvers, including

* how a stretch is covered by clear legs;
* switching any two clear descriptions;
* lane visits to a brim;
* consequences of shape support;
* how to ensure extension by zero and how to impose packet support of
  arbitrarily small width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Ultra Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {s : Site} {c : Bool} {p : Leg} {i : UnitID} {l : Label} {t : ℝ}

/-! ## The cutoffs -/

/-- A loose age bound when the cutoff may be nonzero. -/
def loose (s : Site) (v : Voice) (i : UnitID) : ℝ :=
  match v with
  | .wave => s.H i + 1
  | .phase => 2 * s.H i + 4

lemma taper_shape {v : Voice} (h : taper s v p l t ≠ 0) :
    s.way.size p.i l < 11 ∧ p.i.age t < loose s v p.i := by
  obtain ⟨h, hv⟩ := mul_ne_zero_iff.mp h
  constructor
  · exact lt_of_not_ge fun e => h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e))
  by_contra! e
  apply hv
  cases v with
  | phase => exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e)
  | wave =>
    apply Replay.veil_zero
    rw [shift_add]
    simp only [loose, Site.H, UnitID.age] at e
    linarith only [e]

section
variable {b : Budget}

lemma transition_jet (x : Hy ℝ) : SmoothJetAt b 1 Real.smoothTransition x := by
  by_cases hx : Ev ((x : ℝ) < 0)
  · apply (const_jet (0 : ℝ)).congr
    exact hx.mono fun h => eventually_of_mem (gt_mem_nhds h)
      fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
  by_cases hy : Ev (1 < (x : ℝ))
  · apply (const_jet (1 : ℝ)).congr
    exact hy.mono fun h => eventually_of_mem (lt_mem_nhds h)
      fun _ hy => Real.smoothTransition.one_of_one_le hy.le
  refine JAt.of_compact (t := Icc 0 1) isCompact_Icc
    (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) ?_
  filter_upwards [ev_not.mpr hx, ev_not.mpr hy] with _ hx hy using ⟨le_of_not_gt hx, le_of_not_gt hy⟩

lemma Slide.const_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {f : Hy (E → ℝ)} (h : Slide b f x) (r : ℝ) :
    Slide b (fun y => r * f y) x := by
  constructor
  simp only [← mul_sub]
  exact scale_jet (const_jet r) h.center

lemma fade_jet (s : Hy Site) (v : Voice) (i : Hy UnitID) (x : Hy ℝ) :
    SmoothJetAt b 1 (fade s v i) x := by
  cases v
  · exact ((Slide.const _).sub (Slide.id.sub (Slide.const _))).pre (transition_jet _)
  · exact ((Slide.const _).sub ((Slide.id.sub (Slide.const _)).const_mul 100)).pre (transition_jet _)

lemma taper_jet {s : Hy Site} (v : Voice) {p : Hy Leg} {l : Hy Label} {t : Hy ℝ}
    (h : SmoothJetAt b 1 (s.way.size p.i) l) :
    SmoothJetAt b 1 (Function.uncurry (taper s v p)) (l, t) := by
  have id : Slide b (fun y : Label × ℝ => y) (l, t) := .id
  exact scale_jet
    (id.fst.pre (((Slide.const _).sub (Slide.of_jet h)).pre (transition_jet _)))
    (id.snd.pre (fade_jet ..))

end

/-! ## Radial constraints -/

def mouth (u : Cue) (c : Bool) : ℝ :=
  if c = u.side then u.size else 0.125 ^ 2 / u.size

lemma mouth_bound (u : Cue) (c : Bool) : mouth u c ∈ Icc 0.12 0.13 := by
  rw [mouth, Cue.size]
  split_ifs <;> constructor <;> norm_num

lemma mouth_pin {u : Cue} (h : u.pin) (c : Bool) : mouth u c = 0.125 := by
  norm_num [mouth, Cue.size, h]

private lemma other {c d : Bool} (h : c ≠ d) : c = (!d) := by
  revert h; cases c <;> cases d <;> decide

lemma mouth_swap (u : Cue) (c : Bool) : Flight.invR (mouth u c) = mouth u (!c) := by
  by_cases e : c = u.side
  · subst c; simp [mouth, Flight.invR]
  rw [other e]
  simp [mouth, Flight.invR]

  rw [Cue.size]; split <;> norm_num

variable {u : Cue} {y : V 4}

lemma brim_shape {x : V 4} (h : u.pin) (hx : x ∈ u.brim) :
    x ∉ u.shape := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Cue.shape, ite_eq_left h, putAt_mem_zone]
  have : rad (sp y) = 0.125 := by simpa [Cue.size, h] using hy
  rw [this]
  norm_num

lemma shape_same (h : u.pin) :
    putAt u.side y ∈ u.shape ↔ rad (sp y) ≤ 0.12 := by
  rw [Cue.shape, ite_eq_left h, putAt_mem_zone]

lemma shape_other (h : u.pin) (he : c ≠ u.side) :
    putAt c y ∈ u.shape ↔ 0.125 ^ 2 / 0.12 ≤ rad (sp y) := by
  rw [Cue.shape, ite_eq_left h, other he.symm, zone_other (by constructor <;> norm_num)]

lemma shape_low (h : u.pin) (hy : rad (sp y) < 0.11) :
    putAt c y ∈ u.shape ↔ c = u.side := by
  by_cases he : c = u.side
  · subst c
    rw [shape_same h]
    exact iff_of_true (hy.le.trans (by norm_num)) rfl
  · rw [shape_other h he]
    exact iff_of_false (hy.trans_le (by norm_num)).not_ge he

/-! ## Legs -/

lemma Fits.small (f : Fits s i l) : l ∈ s.way.labels i :=
  f.size.trans (by norm_num)

lemma Clear.surround (h : Clear s p l t) : cart s p l t ∈ s.surround :=
  ⟨h.cartesian, _, _, _, _, h.on, rfl, h.size, h.age⟩

lemma Clear.young (h : Clear s p l t) (hn : s.way.size p.i l < 10) (ha : p.i.age t < s.H p.i) :
    cart s p l t ∈ s.young :=
  ⟨h.cartesian, _, _, _, _, h.on, rfl, hn, ha⟩

lemma Clear.aperture (h : Clear s p l t) (hn : s.way.size p.i l < 10)
    (ha : p.i.age t < 2 * s.H p.i + 2) : cart s p l t ∈ s.aperture :=
  ⟨h.cartesian, _, _, _, _, h.on, rfl, hn, ha⟩

lemma Clear.field (h : Clear s p l t) : place s p l t ∈ Way.field := h.ext.1

lemma empty_off {x : V 4} (h : x ∉ s.surround) : aim s x = none := by
  cases he : aim s x with
  | none => rfl
  | some e =>
    obtain ⟨k, rfl⟩ := at_aim he
    exact (h k.surround).elim

/-- Where we want the equation. -/
def target (s : Site) (v : Voice) := s.window 10 (limitAge s v)

/-- Extract a leg through a given point. -/
def viaLeg (s : Site) (c : Bool) (i : UnitID) (l : Label) (y : V 4) : Leg :=
  ⟨c, i, wayHalf s c i l (y 0)⟩

lemma cart_via (h : s.way.On c i l y) :
    cart s (viaLeg s c i l y) l (y 0) = putAt c y :=
  congrArg _ h.eq

/-! ## Window facts -/

/-- Properties borrowed from the geometry toolkit for the exterior
problems. In particular a window membership reality check can use
**any** description of a lane event; we will exploit this to verify
aperture support and decay weights. -/
structure Walk (s : Site) : Prop extends s.way.Good where
  regular : s.Regular
  covers {i : UnitID} : s.has i → s.way.Covers i (s.H i)
  large {i : UnitID} : s.has i → 10 ≤ s.H i
  bounded : ∃ C, ∀ i, s.has i → s.H i ≤ C
  exterior {c : Bool} {y : V 4} (hy : y ∈ Way.field) : putAt c y ∈ s.exterior ↔ y ∈ s.way.exterior c
  surrounds : IsOpen s.surround
  window {d : ℝ} {age : UnitID → ℝ} (ha : ∀ i, s.has i → s.H i ≤ age i)
      {c : Bool} {y : V 4} (hy : y ∈ Way.field) :
    putAt c y ∈ s.window d age ↔ putAt c y ∈ s.exterior ∧
      ∃ i l, s.way.On c i l y ∧ s.way.size i l < d ∧ i.age (y 0) < age i

namespace Walk
variable (G : Walk s)
include G

lemma loose_lt (hi : s.has i) (v : Voice) : loose s v i < 3 * s.H i := by
  cases v <;> simp only [loose] <;> linarith only [G.large hi]

lemma loose_wave (hi : s.has i) : loose s .wave i < 1.5 * s.H i := by
  simp only [loose]; linarith only [G.large hi]

lemma le_loose (hi : s.has i) (v : Voice) : s.H i ≤ loose s v i := by
  cases v <;> simp only [loose] <;> linarith only [G.large hi]

lemma limit_lt (hi : s.has i) (v : Voice) : limitAge s v i < 3 * s.H i := by
  cases v <;> simp only [limitAge] <;> linarith only [G.large hi]

lemma le_limit (hi : s.has i) (v : Voice) : s.H i ≤ limitAge s v i := by
  cases v <;> simp only [limitAge] <;> linarith only [G.large hi]

lemma bound (hi : s.has i) : s.H i ≤ 3 * s.H i := by
  linarith only [G.large hi]

lemma via (h : s.way.On c i l y) (he : putAt c y ∈ s.exterior)
    (hn : s.way.size i l < 12) (ha : i.age (y 0) < 3 * s.H i) :
    Clear s (viaLeg s c i l y) l (y 0) :=
  ⟨h.toPass, h.eq.symm ▸ (G.exterior (G.on_field h)).mp he, rfl, hn, ha⟩

lemma in_window {d} {age} (ha : ∀ j, s.has j → s.H j ≤ age j) (h : s.way.On c i l y)
    (hw : putAt c y ∈ s.window d age) : s.way.size i l < d ∧ i.age (y 0) < age i := by
  obtain ⟨_, j, m, k, r⟩ := (G.window ha (G.on_field h)).mp hw
  obtain ⟨rfl, rfl⟩ := G.unique h k
  exact r

lemma via_surround (h : s.way.On c i l y) (hw : putAt c y ∈ s.surround) :
    Clear s (viaLeg s c i l y) l (y 0) :=
  let r := G.in_window (fun _ => G.bound) h hw
  G.via h hw.1 r.1 r.2

lemma surround_view {x} (h : x ∈ s.surround) :
    ∃ p l t, Clear s p l t ∧ cart s p l t = x := by
  obtain ⟨he, c, y, i, l, h, rfl, hn, ha⟩ := h
  exact ⟨_, _, _, G.via h he hn ha, cart_via h⟩

lemma via_target {v : Voice} (h : s.way.On c i l y) (hw : putAt c y ∈ target s v) :
    Clear s (viaLeg s c i l y) l (y 0) ∧ s.way.size i l < 10 ∧ i.age (y 0) < limitAge s v i :=
  let r := G.in_window (fun _ hj => G.le_limit hj v) h hw
  ⟨G.via h hw.1 (r.1.trans (by norm_num)) (r.2.trans (G.limit_lt h.has v)), r⟩

lemma target_view {v} {x} (h : x ∈ target s v) :
    ∃ p l t, Clear s p l t ∧ cart s p l t = x ∧ s.way.size p.i l < 10 ∧
      p.i.age t < limitAge s v p.i := by
  obtain ⟨_, c, y, i, l, k, rfl, hn, ha⟩ := h
  exact ⟨_, _, _, G.via k ‹_› (hn.trans (by norm_num)) (ha.trans (G.limit_lt k.has v)),
    cart_via k, hn, ha⟩

lemma width_of_beam {d} (h : Clear s p l t) (hw : cart s p l t ∈ s.beam d) :
    s.way.size p.i l < d := (G.in_window
      (age := fun j => 1.5 * s.H j) (fun _ hj => by linarith only [G.large hj])
      h.on hw).1

lemma near_window {d d' : ℝ} (hd : d' < d) (h16 : d' < 16) {age age' : UnitID → ℝ}
    (ha : ∀ i, s.has i → s.H i ≤ age' i ∧ age' i < age i ∧ age i ≤ 3 * s.H i)
    {x} (hx : x ∈ s.exterior) (he : x ∉ s.window d age) :
    ∀ᶠ x in 𝓝 x, x ∉ s.window d' age' := by
  obtain ⟨C, hc⟩ := G.bounded
  have hC (i) (hi : s.has i) : age' i ≤ 3 * C := by
    linarith only [(ha i hi).2.1, (ha i hi).2.2, hc i hi]
  obtain ⟨c, y, hy, rfl⟩ := hx
  have off := G.off_exterior ⟨_, hC⟩ hy h16 fun i l hn ht h =>
    he ⟨⟨_, _, hy, rfl⟩, _, _, _, _, h, rfl, hn.trans_lt hd, ht.trans_lt (ha i h.has).2.1⟩
  have k : ∀ᶠ y in 𝓝 y, putAt c y ∉ s.window d' age' := by
    filter_upwards [Way.isOpen_field.mem_nhds hy.1, off] with y hy off h
    obtain ⟨_, i, l, h, hn, ht⟩ := (G.window (fun i hi => (ha i hi).1) hy).mp h
    exact off i l hn.le ht.le h
  exact show _ ∈ 𝓝 (putAt c y) from
    (isOpenMap_putAt c).nhds_le y k

lemma paint_outside (a : Plan) {x} (hx : x ∈ s.exterior) (he : x ∉ s.surround) :
    ∀ᶠ x in 𝓝 x, ∀ g d θ, paint s a g d (x, θ) = 0 := by
  have near := G.near_window (d' := 11) (age' := loose s a.voice) (by norm_num) (by norm_num)
    (fun i hi => ⟨G.le_loose hi _, G.loose_lt hi _, le_rfl⟩) hx he
  filter_upwards [near] with x hx g d θ
  by_contra h
  obtain ⟨_, _, _, k, rfl, h, _⟩ := paint_of_ne_zero h
  exact hx ⟨k.cartesian, _, _, _, _, k.on, rfl, taper_shape h⟩

/-! ## The legs as time intervals -/

omit G in
lemma of_stretch (hn : s.way.size p.i l < 12)
    (h : t ∈ s.way.stretch p.c p.i l p.h) (ha : p.i.age t < 3 * s.H p.i) :
    Clear s p l t :=
  ⟨h.1.1, h.2, h.1.2, hn, ha⟩

lemma interval (p l) : IsOpen (road s p l) ∧ (road s p l).OrdConnected := by
  by_cases hn : s.way.size p.i l < 12
  · have eq : road s p l = s.way.stretch p.c p.i l p.h ∩
        Iio (3 * s.H p.i + shift p.i.slot) := by
      ext t
      exact ⟨fun h => let k : Clear s p l t := h
                      ⟨⟨⟨k.toPass, k.leg⟩, k.ext⟩, sub_lt_iff_lt_add.mp k.age⟩,
        fun h => of_stretch hn h.1 (sub_lt_iff_lt_add.mpr h.2)⟩
    rw [eq]
    exact ⟨(G.stretch_open _ _ _ _).inter isOpen_Iio,
      (G.stretch_interval ..).inter ordConnected_Iio⟩
  · have eq : road s p l = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hn (Clear.size h)
    rw [eq]
    exact ⟨isOpen_empty, ordConnected_empty⟩

lemma road_open (p l) : IsOpen (road s p l) := (G.interval p l).1

lemma seg {r : ℝ} (hr : Clear s p l r) (ht : Clear s p l t) :
    uIcc r t ⊆ road s p l :=
  (G.interval p l).2.uIcc_subset hr ht

lemma place_deriv (h : Clear s p l t) :
    HasDerivAt (place s p l) (s.way.velocity p.c (place s p l t)) t :=
  G.deriv_place h.on

lemma cont (h : Clear s p l t) : ContinuousAt (cart s p l) t :=
  (contDiff_putAt p.c).continuous.continuousAt.comp (G.place_deriv h).continuousAt

lemma read (h : Clear s p l t) : marks s p (cart s p l t) = (l, t) := by
  simp only [cart, marks, getAt_putAt]
  exact Prod.ext (G.label_eq h.on) rfl

lemma near_clear (h : Clear s p l t) :
    ∀ᶠ y in 𝓝 (place s p l t), Clear s p (s.way.label p.c y) (y 0) ∧
      place s p (s.way.label p.c y) (y 0) = y := by
  have near : ∀ᶠ y in 𝓝 (place s p l t), putAt p.c y ∈ s.surround :=
    (contDiff_putAt p.c).continuous.continuousAt (G.surrounds.mem_nhds h.surround)
  filter_upwards [near, G.near_on h.on] with y hy ⟨k, he⟩
  refine ⟨?_, k.eq⟩
  have a : wayHalf s p.c p.i (s.way.label p.c y) (y 0) = p.h := by
    classical
    simp only [wayHalf, he]
    exact h.leg
  have e : viaLeg s p.c p.i (s.way.label p.c y) y = p := by rw [viaLeg, a]
  exact e ▸ G.via_surround k hy

lemma marks_sm (h : Clear s p l t) : ContDiffAt ℝ ∞ (marks s p) (cart s p l t) := by
  apply ContDiffAt.fun_comp (g := fun y => (s.way.label p.c y, y 0)) _
    _ (contDiffAt_getAt (putAt_mem ..))
  rw [getAt_putAt]
  exact (G.label_cd h.on.lanes).prodMk ((contDiff_apply ℝ ℝ 0).contDiffAt)

/-! ## Ray starts -/

lemma early_seam (hi : s.has i) (k) : i.age (s.way.seam i k) < s.H i := by
  linarith only [G.large hi, (G.seam_in_slot hi k).2, Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 2 from by norm_num)]

lemma seam (f : Fits s i l) (k) : Clear s (here i k) l (s.way.seam i k) :=
  of_stretch f.size (G.seam_stretch f.has f.small k)
    ((G.early_seam f.has k).trans_le (G.bound f.has))

omit G in
lemma mouth_sleeve (u : Cue) (c : Bool) : mouth u c ∈ Way.sleeve :=
  Way.sleeve_mem (le_trans (by norm_num) (mouth_bound u c).1)
    ((mouth_bound u c).2.trans (by norm_num))

lemma early_meet (f : Fits s p.i l) (u : Cue) :
    p.i.age (meet s u p l) < s.H p.i :=
  (G.covers f.has).sleeve_age _ _ (Way.size_le f.small) _ (mouth_sleeve _ _)

lemma meet_clear (f : Fits s i l) (u : Cue) (c) :
    let p : Leg := ⟨c, i, .back⟩
    Clear s p l (meet s u p l) := by
  refine of_stretch f.size ?_ ((G.early_meet f u).trans_le (G.bound f.has))
  have r := G.reach_pass c f.has f.small (mouth_sleeve u c)
    ((mouth_bound u c).2.trans_lt (by norm_num))
  by_cases e : c = i.origin
  · subst c
    exact G.back_stretch f.has f.small r.after
      (G.reach_seam f.has f.small (mouth_sleeve u _)).le
  · exact G.away_stretch f.has f.small e r.after

lemma meets (f : Fits s i l) (u : Cue) (c d : Bool) :
    cart s ⟨c, i, .back⟩ l (meet s u ⟨c, i, .back⟩ l) =
      cart s ⟨d, i, .back⟩ l (meet s u ⟨d, i, .back⟩ l) := by
  by_cases e : d = c
  · rw [e]
  have k := G.reach_swap c f.has f.small (mouth_sleeve u c)
  rw [mouth_swap] at k
  rw [other e]
  exact k

lemma brim (f : Fits s i l) (u : Cue) (c) :
    let p : Leg := ⟨c, i, .back⟩
    cart s p l (meet s u p l) ∈ u.brim := by
  dsimp only
  rw [G.meets f u c u.side]
  refine ⟨_, ?_, rfl⟩
  exact (G.reach_rad u.side f.has f.small (mouth_sleeve u u.side)).trans (ite_eq_left rfl)

lemma at_brim {x} (hx : x ∈ u.brim) {d : ℝ} (hd : d ≤ 10) (hy : x ∈ s.beam d) :
    ∃ i l, Fits s i l ∧ s.way.size i l < 10 ∧
      cart s (here i .back) l (meet s u (here i .back) l) = x := by
  obtain ⟨y, hr, rfl⟩ := hx
  have m : rad (sp y) = mouth u u.side := Eq.trans hr (ite_eq_left rfl).symm
  have fy : y ∈ Way.field := m.trans_lt ((mouth_bound _ _).2.trans_lt (by norm_num))
  obtain ⟨_, i, l, h, hn, _⟩ := (G.window
    (age := fun j => 1.5 * s.H j) (fun j hj => by linarith only [G.large hj]) fy).mp hy
  have ht := G.on_reach h (mouth_sleeve u u.side)
  rw [m] at ht
  have e : meet s u ⟨u.side, i, .back⟩ l = y 0 :=
    le_antisymm (le_of_not_gt (mt ht.1.mp (lt_irrefl _)))
      (le_of_not_gt (mt ht.2.mp (lt_irrefl _)))
  have f : Fits s i l := ⟨h.has, (hn.trans_le hd).trans (by norm_num)⟩
  refine ⟨i, l, f, hn.trans_le hd, (G.meets f u i.origin u.side).trans ?_⟩
  rw [e]
  exact congrArg _ h.eq

/-! ## Switching -/

lemma from_overlap (h : Clear s p l t) (hy : y ∈ Way.field) (hne : c ≠ p.c)
    (e : cart s p l t = putAt c y) :
    s.way.On c p.i l y ∧ p.h = .back ∧ (∀ v, fade s v p.i t = 1) := by
  obtain rfl := other hne
  obtain ⟨k, hn⟩ := G.on_swap h.on hy e
  have ha : p.i.age t < s.H p.i :=
    G.overlap_age_lt (G.covers h.has) h.on ⟨y, hy, e.symm⟩
  exact ⟨k, h.leg.symm.trans ((s.way.leg_back ..).mpr hn),
    fun v => fade_one (ha.trans_le (G.le_limit h.has v))⟩

lemma switch {q : Leg} {m : Label} {r : ℝ} (h : Clear s p l t) (k : Clear s q m r)
    (e : cart s p l t = cart s q m r) :
    p.i = q.i ∧ p.h = q.h ∧ l = m ∧ ∀ v, taper s v p l t = taper s v q m r := by
  rcases p with ⟨c, i, a⟩
  rcases q with ⟨d, j, b⟩
  by_cases ed : d = c
  · subst d
    have he : place s ⟨c, i, a⟩ l t = place s ⟨c, j, b⟩ m r :=
      putAt_injective c e
    have et : t = r := congrArg (· 0) he
    subst r
    have hm : s.way.On c j m (place s ⟨c, i, a⟩ l t) := he.symm ▸ k.on
    have : i = j ∧ l = m := G.unique h.on hm
    obtain ⟨rfl, rfl⟩ := this
    have : a = b := h.leg.symm.trans k.leg
    subst b
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨hm, ha, ht⟩ := G.from_overlap h k.field ed e
    obtain ⟨_, hb, hr⟩ := G.from_overlap k h.field (Ne.symm ed) e.symm
    have : i = j ∧ l = m := G.unique hm k.on
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, ha.trans hb.symm, rfl, fun v => by rw [taper, taper, ht, hr]⟩

lemma overlap_seg {r} (hr : Clear s p l r) (ht : Clear s p l t)
    (hne : c ≠ p.c)
    (h₁ : cart s p l r ∈ putAt c '' Way.field)
    (h₂ : cart s p l t ∈ putAt c '' Way.field) {t'} (h : t' ∈ uIcc r t) :
    Clear s p l t' ∧ cart s p l t' ∈ putAt c '' Way.field := by
  obtain rfl := other hne
  have k : Clear s p l t' := G.seg hr ht h
  refine ⟨k, (G.on_overlap k.on).mpr ?_⟩
  exact h.2.trans_lt (max_lt ((G.on_overlap hr.on).mp h₁)
    ((G.on_overlap ht.on).mp h₂))

lemma other_leg (h : Clear s p l t) (hne : c ≠ p.c)
    (he : cart s p l t ∈ putAt c '' Way.field) :
    ∃ r, Clear s ⟨c, p.i, p.h⟩ l r ∧ cart s p l t = cart s ⟨c, p.i, p.h⟩ l r := by
  obtain ⟨y, hy, e⟩ := he
  have k := (G.from_overlap h hy hne e.symm).1
  have f := G.via_surround k (e.symm ▸ h.surround)
  have e₁ := (cart_via k).trans e
  have eq := (G.switch f h e₁).2.1
  rw [← eq]
  exact ⟨_, f, e₁.symm⟩

lemma collar {r} (h : Clear s (far i) l t) (k : Clear s (here i .back) l r)
    (e : cart s (far i) l t = cart s (here i .back) l r) (u : Cue) (t' : ℝ)
    (ht : t' ∈ uIcc (meet s u (far i) l) t) :
    ∃ r', Clear s (here i .back) l r' ∧ cart s (far i) l t' = cart s (here i .back) l r' := by
  have ne : i.origin ≠ (far i).c := by simp
  obtain ⟨h, he⟩ := G.overlap_seg (p := far i) (G.meet_clear h.fits u _) h ne
    ⟨_, (G.meet_clear h.fits u i.origin).field, G.meets h.fits u _ _⟩
    ⟨_, k.field, e.symm⟩ ht
  exact G.other_leg h ne he

/-! ## Echoing -/

lemma replay : s.way.Repeat s.ticks := by
  simpa only [one_mul] using! G.repeat_echo 1

lemma wait_next (hi : s.has i) : s.wait (i.shift s.ticks) = s.wait i := by
  simpa only [one_mul] using G.regular.wait i hi 1

lemma H_next (hi : s.has i) : s.H (i.shift s.ticks) = s.H i := by
  rw [Site.H, G.wait_next hi, Site.H]

lemma fits_next (f : Fits s i l) : Fits s (i.shift s.ticks) l :=
  ⟨f.has, by rw [G.replay.size f.has]; exact f.size⟩

lemma place_next (h : Clear s p l t) :
    place s (again s p) l (t + s.period) = place s p l t + tx s.period 0 :=
  G.replay.place h.has (Way.size_le h.small) h.after.le

lemma cart_next (h : Clear s p l t) :
    cart s (again s p) l (t + s.period) = dy s.ticks (cart s p l t) := by
  rw [cart, G.place_next h]
  exact putAt_dy _ _ _

omit G in
lemma age_next (s : Site) (i : UnitID) (t : ℝ) : (i.shift s.ticks).age (t + s.period) = i.age t := by
  simp [UnitID.age, shift_add, Site.period]

lemma next_clear (h : Clear s p l t) : Clear s (again s p) l (t + s.period) := by
  refine ⟨G.replay.pass.mpr h.toPass, ?_, ?_, (G.fits_next h.fits).size, ?_⟩
  · rw [G.place_next h]
    exact G.replay.exterior.mpr h.ext
  · have e : s.way.Out (again s p).c (again s p).i l (t + s.period) ↔
        s.way.Out p.c p.i l t := G.replay.out h.has
    classical
    simp only [wayHalf, e]
    exact h.leg
  · simp only [again, age_next, G.H_next h.has]
    exact h.age

lemma taper_next (h : Clear s p l t) (v : Voice) :
    taper s v (again s p) l (t + s.period) = taper s v p l t := by
  simp only [taper, again, G.replay.size h.has]
  congr 1
  cases v with
  | phase => rw [fade, age_next, G.H_next h.has, fade]
  | wave =>
    rw [fade, G.wait_next h.has, UnitID.shift_toTag, Tag.shift_slot, add_right_comm]
    exact Replay.veil_add ..

lemma meet_next (f : Fits s p.i l) (u : Cue) :
    meet s u (again s p) l = meet s u p l + s.period :=
  G.replay.reach f.has (Way.size_le f.small) (mouth_sleeve u p.c) p.c

set_option backward.isDefEq.respectTransparency.types false in
lemma born_next (f : Fits s p.i l) (a : Plan) :
    born s a (again s p) l = born s a p l + s.period := by
  simp only [born, again, UnitID.shift_origin]
  split
  · exact G.replay.seam f.has _
  · exact G.meet_next (p := p) f _

lemma loops (hs : ∀ x, dy s.ticks x ∈ s.surround → x ∈ s.surround)
    (hl : ∀ (p : Leg) l t, Clear s p l t → ∀ v,
      line s v (again s p) l (t + s.period) = line s v p l t) :
    Loops s := by
  refine ⟨fun f => G.fits_next f, fun h => G.next_clear h, fun h => G.cart_next h, ?_,
    fun f => G.born_next f, fun f => G.meet_next f, fun h => G.taper_next h, fun h => hl _ _ _ h⟩
  intro x e
  apply empty_off
  intro h
  obtain ⟨_, _, _, k, rfl⟩ := G.surround_view (hs x h)
  obtain ⟨_, ha⟩ := k.aim
  cases ha.symm.trans e

/-! ## Pinned propagation -/

omit G in
lemma pin_of_outside {x} (h : x ∉ u.shape) : u.pin := by
  by_contra e; simp [Cue.shape, e] at h

/-- Outgoing legs are entirely inside or entirely outside. -/
lemma shape_out (hu : u.pin) (h : Clear s (here i .out) l t) :
    cart s (here i .out) l t ∈ u.shape ↔ i.origin = u.side :=
  shape_low hu (G.out_rad h.has h.small (h.out rfl).2.le)

/-- On one leg, if outside at both ends, then outside in-between. -/
lemma shape_seg {r} (hr : Clear s p l r) (ht : Clear s p l t)
    (er : cart s p l r ∉ u.shape) (et : cart s p l t ∉ u.shape)
    (t') (h : t' ∈ uIcc r t) :
    cart s p l t' ∉ u.shape := by
  have hu := pin_of_outside er
  have hc : Clear s p l t' := G.seg hr ht h
  by_cases e : p.c = u.side
  · have ee {t} (h : Clear s p l t) :
        cart s p l t ∉ u.shape ↔ t < s.way.reach p.c p.i l 0.12 := by
      rw [G.lt_reach h.has h.small (Way.sleeve_mem (by norm_num) (by norm_num)) h.after.le]
      rw [cart, place, e, shape_same hu, not_le]
    exact (ee hc).mpr (h.2.trans_lt (max_lt ((ee hr).mp er) ((ee ht).mp et)))
  · have ee {t} (h : Clear s p l t) :
        cart s p l t ∉ u.shape ↔ s.way.reach p.c p.i l (0.125 ^ 2 / 0.12) < t := by
      rw [G.reach_lt h.has h.small (Way.sleeve_mem (by norm_num) (by norm_num)) h.after.le]
      rw [cart, place, shape_other hu e, not_le]
    exact (ee hc).mpr ((lt_min ((ee hr).mp er) ((ee ht).mp et)).trans_le h.1)

lemma kick (f : Fits s i l) : Clear s (here i .back) l (s.way.kick i.origin i) :=
  of_stretch f.size (G.kick_stretch _ f.has f.small)
    (((sub_lt_sub_right (G.kick_seam f.has) _).trans (G.early_seam f.has .back)).trans_le
      (G.bound f.has))

lemma kick_outside (f : Fits s i l) (hu : u.pin) (e : i.origin = u.side) :
    cart s (here i .back) l (s.way.kick i.origin i) ∉ u.shape := by
  have h := G.kick_rad i.origin f.has f.small
  rw [cart, here_c, e, shape_same hu, not_le, ← e]
  exact lt_trans (by norm_num) h.1

end Walk

/-- Launches on a pin: no rear data, outgoing data only for
the designated side. -/
def Spare (s : Site) (a : Plan) (d : Start) : Prop :=
  a.cue.pin → a.rim ∧ ∀ i k l, Fits s i l →
    (k = .back ∨ i.origin ≠ a.cue.side) → ∀ θ, d i k l θ = 0

namespace Casting
variable {a : Plan} {g : WaveFn} {d : Start} (hs : Casting s a g d)
include hs

lemma rear_start (f : Fits s i l) (hr : a.rim) (θ : ℝ) :
    raw s a g d (here i .back) l θ (meet s a.cue (here i .back) l) = d i .back l θ := by
  rw [← born_brim s a hr]
  exact hs.start_here f _ θ

lemma shape_raw (G : Walk s) (hg : ∀ x ∈ s.exterior, x ∉ a.cue.shape → ∀ θ, g (x, θ) = 0)
    (hd : Spare s a d) (h : Clear s p l t) (he : cart s p l t ∉ a.cue.shape) (θ : ℝ) :
    raw s a g d p l θ t = 0 := by
  have hp := Walk.pin_of_outside he
  obtain ⟨hr, zero⟩ := hd hp
  suffices pair : cart s p l (born s a p l) ∉ a.cue.shape ∧ initial s a g d p l θ = 0 from
    hs.silent h θ pair.2 fun r hu => hg _ (Clear.cartesian (hs.reach h a hu))
      (G.shape_seg (hs.born_clear h a) h pair.1 he r hu) θ
  rcases h.here_far with ⟨i, k, rfl⟩ | ⟨i, rfl⟩
  · rw [initial_here]
    cases k with
    | out =>
      have ne := (G.shape_out hp h).not.mp he
      exact ⟨(G.shape_out hp (hs.born_clear h a)).not.mpr ne, zero _ _ _ h.fits (.inr ne) θ⟩
    | back =>
      rw [born_brim s a hr]
      exact ⟨brim_shape hp (G.brim h.fits a.cue _), zero _ _ _ h.fits (.inl rfl) θ⟩
  · rw [born_far, initial_far, hs.rear_start (i := i) h.fits hr]
    exact ⟨brim_shape hp (G.brim h.fits a.cue _), zero _ _ _ h.fits (.inl rfl) θ⟩

lemma shape_paint (G : Walk s)
    (hg : ∀ x ∈ s.exterior, x ∉ a.cue.shape → ∀ θ, g (x, θ) = 0)
    (hd : Spare s a d) {x} (hx : x ∉ a.cue.shape) (θ : ℝ) :
    paint s a g d (x, θ) = 0 := by
  by_contra h
  obtain ⟨_, _, _, k, rfl, _, hn⟩ := paint_of_ne_zero h
  exact hn (hs.shape_raw G hg hd k hx θ)

/-! ## Vanishing on the target -/

lemma target_zero (G : Walk s) (h : Clear s p l t) (ha : p.i.age t < limitAge s a.voice p.i)
    (θ : ℝ) (hd : d p.i p.h l θ = 0)
    (hg : ∀ c t, let q : Leg := ⟨c, p.i, p.h⟩; Clear s q l t →
      p.i.age t < limitAge s a.voice p.i → g (cart s q l t, θ) = 0) :
    paint s a g d (cart s p l t, θ) = 0 := by
  rw [hs.painted h]
  apply smul_eq_zero_of_right
  have birth (q : Leg) (f : Fits s q.i l) :
      q.i.age (born s a q l) < limitAge s a.voice q.i := by
    apply lt_of_lt_of_le _ (G.le_limit f.has a.voice)
    unfold born
    split
    · exact G.early_seam f.has _
    · exact G.early_meet f a.cue
  have dry (c : Bool) (t : ℝ) :
      let q : Leg := ⟨c, p.i, p.h⟩
      Clear s q l t → q.i.age t < limitAge s a.voice q.i →
      initial s a g d q l θ = 0 → raw s a g d q l θ t = 0 := by
    intro q k ha h₀
    refine hs.silent k θ h₀ fun r hr => hg c r (hs.reach k a hr) ?_
    exact sub_lt_iff_lt_add.mpr (hr.2.trans_lt
      (max_lt (sub_lt_iff_lt_add.mp (birth q k.fits)) (sub_lt_iff_lt_add.mp ha)))
  suffices he : initial s a g d p l θ = 0 from dry p.c t h ha he
  rcases h.here_far with ⟨i, k, rfl⟩ | ⟨i, rfl⟩
  · rw [initial_here]; exact hd
  · rw [initial_far]
    refine dry i.origin _ (hs.meet_here h.fits _) ((G.early_meet (p := here i .back)
      h.fits a.cue).trans_le (G.le_limit h.has a.voice)) ?_
    exact (initial_here s a g d (i := i) _ θ).trans hd

end Casting

/-! ## Narrow support -/

def Narrow (s : Site) (δ : ℝ) (d : Start) : Prop :=
  ∀ i k l, Fits s i l → δ ≤ s.way.size i l → ∀ θ, d i k l θ = 0

def Thin (s : Site) (δ : ℝ) (v : WaveFn) : Prop :=
  ∀ x ∈ s.exterior, x ∉ s.beam δ → ∀ θ, v (x, θ) = 0

namespace Casting
variable {a : Plan} {g : WaveFn} {d : Start} (hs : Casting s a g d) {δ : ℝ}
include hs

lemma narrow_raw (G : Walk s) (hg : Thin s δ g) (hd : Narrow s δ d)
    (h : Clear s p l t) (he : δ ≤ s.way.size p.i l) (θ) :
    raw s a g d p l θ t = 0 :=
  hs.dry h θ (hd _ _ _ h.fits he θ) fun _ _ k =>
    hg _ k.cartesian (fun hm => (G.width_of_beam k hm).not_ge he) θ

lemma narrow (G : Walk s) (hg : Thin s δ g) (hd : Narrow s δ d) :
    ∀ x, x ∉ s.window δ (loose s a.voice) → ∀ θ, paint s a g d (x, θ) = 0 := by
  intro x he θ
  by_contra h
  obtain ⟨p, l, t, k, rfl, ht, hn⟩ := paint_of_ne_zero h
  have hw : s.way.size p.i l < δ :=
    lt_of_not_ge fun hw => hn (hs.narrow_raw G hg hd k hw θ)
  exact he ⟨k.cartesian, _, _, _, _, k.on, rfl, hw, (taper_shape ht).2⟩

lemma launch (G : Walk s) (hr : a.rim) (h : Thin s 10 (paint s a g d))
    {v : WaveFn} (hv : Thin s 10 v)
    (e : ∀ i l, Fits s i l → ∀ θ, d i .back l θ =
      v (cart s (here i .back) l (meet s a.cue (here i .back) l), θ))
    {x} (he : x ∈ s.exterior) (hx : x ∈ a.cue.brim) (θ : ℝ) :
    paint s a g d (x, θ) = v (x, θ) := by
  by_cases hm : x ∈ s.beam 10
  · obtain ⟨i, l, f, hn, rfl⟩ := G.at_brim hx le_rfl hm
    have ha := G.early_meet (p := here i .back) f a.cue
    rw [hs.bright (hs.meet_here f _) hn (ha.trans_le (G.le_limit f.has _)),
      hs.rear_start f hr, e i l f]
  rw [h x he hm, hv x he hm]

end Casting

lemma Walk.separate (G : Walk s) {δ d : ℝ} (hd : δ < d) (hδ : δ < 16)
    {x} (hx : x ∈ s.exterior) (he : x ∉ s.beam d) :
    ∀ᶠ y in 𝓝 x, y ∉ s.window δ (loose s .wave) :=
  G.near_window hd hδ (age := fun i => 1.5 * s.H i)
    (fun i hi => ⟨G.le_loose hi _, G.loose_wave hi, by linarith only [G.large hi]⟩)
    hx he

/-! ## For verifying transport alignment -/

theorem Walk.aligned (G : Walk s)
    (net : ∀ v p l, Network (line s v p l) (road s p l))
    (play : ∀ (p : Leg) l t, Clear s p l t → ∀ v u, ContDiffAt ℝ ∞ u (cart s p l t) → ∀ f,
      Signal (line s v p l) (trace s u p l) f t ↔ test s v u (cart s p l t) = f) :
    Aligned s :=
  ⟨net, fun h => G.cont h, fun h => play _ _ _ h, fun f => G.seam f, fun f => G.meet_clear f,
    fun f u => G.meets f u _ _, fun h => G.read h, fun h k => G.switch h k,
    fun h k => G.collar h k⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
