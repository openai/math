module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.EpochDressed

/-!
# The aperture on a dressed half

Pure properties of the masks, in launch and affine-shot
coordinates. No hypotheses yet on the congruence geometry.

* `Drawn` records the defining formulas relative to fixed
  parameters (some nondegeneracy and pulse shape included).
* The nested erasures: if an inner layer shows, an outer layer
  is at full brightness. Also emergence/disappearance bounds
  in terms of the natural geometric coordinates.
* Hinge monotonicity, switching and convexity of the chord
  windows. Ink margins toward launch.
* The clamp into the cabin.
* Then motion of the masks: for moves respecting relative
  depth on both seams. This doesn't require a uniform width
  on either side of the layer; that flexibility will matter
  for wax transport near an exposure.
* Also criteria in the uniform case.
* Rendering.

Contracts: compare `Yard` and `Stagecast.Ward`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Silo Set Paint

open scoped ZoomCalc.Brace ZoomCalc.ZMove ZoomCalc.ZMove.Side KArith

variable [Request] [Design] [Forecast]

variable [Zoom]

def stamp (B : Bay K) (k : Kit K) (a : Coord K) :=
  k.pulse (B.normCoord gloss a)

/-- A dressed half, in terms of a kit, the bay, year, and mesh.
Some elementary bounds and pulse shape included. -/
structure Drawn (B : Bay K) (A : Almanac K) (k : Kit K)
    (m : Weft.Pattern K) (f : Half K) : Prop where
  bay : k.fan.bay = B
  year : k.year = A
  positive : B.Positive
  narrow : 0 < A.width.narrow
  pole : 0 < A.width.pole
  shape : PulseShape k.pulse
  guide : f.guide = k.fan.guide
  fringe : f.fringe = k.fan.fringe
  hit : f.hit = f.fringe.hit f.guide
  pos : f.win.pos = k.fan.guide.Z ∘ clamp gloss B
  origin : f.win.origin = 0
  window : f.win.tau = f.tau
  tau : f.tau = A.leaflet.tau cell
  port : f.port = 1 / 10^8
  ink : f.ink = coat gloss B A 40 0.426 0.667
  tag (i) : f.win.tag i = coat gloss B A 41 0.424 0.666
  flag : f.flag = coat gloss B A 42 0.422 0.665
  haze (i) : f.haze i = f.flag
  mark (i) : f.mark i = coat gloss B A 43.5 0.418 0.664
  light : f.light = coat gloss B A 44.5 0.415 0.663
  canvas : f.canvas = coat gloss B A 45.5 0.413 0.662
  shine : f.shine = gleam B A gloss
  hinge (a) : f.hinge a = gloss.rise (3 * stamp B k a - 1)
  plus (a) : f.plus a = gloss.rise (3 - 3 * stamp B k a)
  minus (a) : f.minus a = gloss.rise (3 * stamp B k a)
  knit : f.knit = m.knit
  fine : f.fine = m.fine
  q : f.q = fun _ => matQ
  p : f.p = fun _ => matP

section

variable {B : Bay K} {A : Almanac K} {k : Kit K} {m : Weft.Pattern K} {f : Half K}

theorem drawn (p : Hy Print)
    (bay : k.fan.bay = B) (year : k.year = A) (positive : B.Positive)
    (narrow : 0 < A.width.narrow) (pole : 0 < A.width.pole) (shape : PulseShape k.pulse) :
    Drawn B A k (Weft.woven (Kit.weave p)) (k.half p) := by
  subst B A
  constructor
  all_goals first | assumption | exact Eq.refl _ | exact fun _ => Eq.refl _

/-! ## Smoothing and the clamp -/

section
omit [Request] [Design] [Forecast]
variable {x y z : K}

theorem rise_mem : gloss.rise x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem rise_zero : x ≤ 0 → gloss.rise x = 0 := K.smoothTransition.zero_of_nonpos

theorem rise_one : 1 ≤ x → gloss.rise x = 1 := K.smoothTransition.one_of_one_le

theorem rise_pos (h : gloss.rise x ≠ 0) : 0 < x :=
  lt_of_not_ge (fun k => h (rise_zero k))

theorem rise_lt (h : gloss.rise x ≠ 1) : x < 1 :=
  lt_of_not_ge (fun k => h (rise_one k))

theorem rise_mono : Monotone gloss.rise := K.smoothTransition.monotone

theorem fall_mem : fall gloss y x ∈ Icc 0 1 := rise_mem

theorem fall_edge (h : fall gloss y x ≠ 0) : x ≤ y := by
  unfold fall at h
  karith [rise_pos h]

theorem fall_zero (h : y ≤ x) : fall gloss y x = 0 :=
  rise_zero (by karith [h])

theorem fall_one (h : x ≤ y - 0.00001) : fall gloss y x = 1 :=
  rise_one (by karith [h])

theorem fall_anti (h : x ≤ y) : fall gloss z y ≤ fall gloss z x :=
  rise_mono (by karith [h])

private theorem mul_mem (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x * y ∈ Icc 0 1 := by brace [hx, hy]

theorem clip_eq (h : |x| ≤ 0.8) : clip gloss x = x := by
  rw [clip, fall_one (by brace [h]), mul_one]

theorem clip_range : |clip gloss x| ≤ 0.9 := by
  unfold clip
  by_cases h : fall gloss (0.9^2) (x^2) = 0
  · rw [h]; brace
  · brace [fall_edge h, fall_mem (x := x^2) (y := 0.9^2)]

/-- Margin in the cabin where clamping doesn't affect the chart. -/
def bunk : Set (V4 K) :=
  {c | |c 1| ≤ 0.8 ∧ |c 2| ≤ 0.8 ∧ |c 3| ≤ 0.8}

theorem bunk_subset : bunk ⊆ berth := by
  intro c h
  brace [h]

theorem fence_eq {c} (h : c ∈ bunk) : fence gloss c = c :=
  ext4 rfl (clip_eq h.1) (clip_eq h.2.1) (clip_eq h.2.2)

theorem fence_berth (c) : fence gloss c ∈ berth :=
  ⟨clip_range.trans (by brace), clip_range.trans (by brace), clip_range.trans (by brace)⟩

theorem clamp_eq (p : B.Positive) {a} (h : B.normCoord gloss a ∈ bunk) :
    clamp gloss B a = a := by
  rw [clamp, fence_eq h, p.param_normCoord]

theorem lit (h : Stave.Bright x) : 0 < x :=
  let ⟨_, p, q⟩ := h
  (map_zero K.real).symm.trans_lt ((K.real_strictMono p).trans_le q)

theorem lit_one (h : x = 1) : 0 < x := zero_lt_one.trans_eq h.symm

end

/-! ## Edges

Plateaux extend across the previous skirt thresholds.
-/

variable {c : V4 K} {a : Coord K} {l : Launch K}
variable {d d' j j' e e' : K}

/-- Emergence bounds for the seams and impact. -/
structure Hem (B : Bay K) (A : Almanac K) (d j : K) (c : V4 K) : Prop where
  upper : d ≤ lip B A (c 1) true
  lower : d ≤ lip B A (c 1) false
  impact : c 2 ^ 2 ≤ j ^ 2

/-- Also bound on reach. -/
structure Skirt (B : Bay K) (A : Almanac K) (d j e : K) (c : V4 K) : Prop
    extends Hem B A d j c where
  reach : Kit.reach c ≤ e^2

theorem trim_mem {z i} : trim gloss B A d j z i ∈ Icc 0 1 :=
  mul_mem (mul_mem rise_mem rise_mem) fall_mem

theorem coat_mem : coat gloss B A d j e a ∈ Icc 0 1 :=
  mul_mem trim_mem fall_mem

theorem hem (h : trim gloss B A d j (c 1) (c 2) ≠ 0) : Hem B A d j c := by
  unfold trim at h
  have h' := left_ne_zero_of_mul h
  exact
    { upper := by karith [rise_pos (left_ne_zero_of_mul h')]
      lower := by karith [rise_pos (right_ne_zero_of_mul h')]
      impact := fall_edge (right_ne_zero_of_mul h) }

theorem skirt (h : 0 < coat gloss B A d j e a) :
    Skirt B A d j e (B.normCoord gloss a) := by
  unfold coat trimPlus at h
  exact ⟨hem (left_ne_zero_of_mul h.ne'), fall_edge (right_ne_zero_of_mul h.ne')⟩

theorem Hem.trim_one (h : Hem B A d j c)
    (hd : d' ≤ d - 0.5) (hj : j^2 ≤ j'^2 - 0.00001) :
    trim gloss B A d' j' (c 1) (c 2) = 1 := by
  rw [trim, rise_one (by karith [hd, h.upper]), rise_one (by karith [hd, h.lower]),
    fall_one (h.impact.trans hj), one_mul, one_mul]

theorem Skirt.one (h : Skirt B A d j e (B.normCoord gloss a))
    (hd : d' ≤ d - 0.5) (hj : j^2 ≤ j'^2 - 0.00001) (he : e^2 ≤ e'^2 - 0.00001) :
    coat gloss B A d' j' e' a = 1 := by
  rw [coat, trimPlus, h.trim_one hd hj, one_mul]
  exact fall_one (h.reach.trans he)

/-! ## Chord monotonicity -/

variable {s t v : K}

theorem coat_toward (h : |s| ≤ |t|) :
    coat gloss B A d j e (l, t) ≤ coat gloss B A d j e (l, s) := by
  unfold coat trimPlus
  refine mul_le_mul_of_nonneg_left (fall_anti ?_) trim_mem.1
  apply add_le_add le_rfl
  change (s / B.unit gloss)^2 ≤ (t / B.unit gloss)^2
  rw [sq_le_sq, abs_div, abs_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

theorem coat_between (hs : s ≤ t) (hv : t ≤ v) :
    min (coat gloss B A d j e (l, s)) (coat gloss B A d j e (l, v)) ≤
      coat gloss B A d j e (l, t) := by
  rcases le_total t 0 with h | h
  · refine min_le_of_left_le (coat_toward ?_)
    rwa [abs_of_nonpos h, abs_of_nonpos (hs.trans h), neg_le_neg_iff]
  · refine min_le_of_right_le (coat_toward ?_)
    rwa [abs_of_nonneg h, abs_of_nonneg (h.trans hv)]

namespace Drawn

variable (P : Drawn B A k m f)
include P

/-! ## Paint nesting -/

theorem ink_mem (a) : f.ink a ∈ Icc 0 1 := by
  rw [P.ink]
  exact coat_mem

theorem ink_edge (h : 0 < f.ink a) :
    Skirt B A 40 0.426 0.667 (B.normCoord gloss a) := by
  rw [P.ink] at h
  exact skirt h

theorem tag_mem (i a) : f.win.tag i a ∈ Icc 0 1 := by
  rw [P.tag]
  exact coat_mem

theorem tag_edge {i} (h : 0 < f.win.tag i a) :
    Skirt B A 41 0.424 0.666 (B.normCoord gloss a) := by
  rw [P.tag] at h
  exact skirt h

theorem ink_tag {i} (h : 0 < f.win.tag i a) : f.ink a = 1 := by
  rw [P.ink]
  apply (P.tag_edge h).one <;> brace

theorem flag_mem (a) : f.flag a ∈ Icc 0 1 := by
  rw [P.flag]
  exact coat_mem

theorem flag_edge (h : 0 < f.flag a) :
    Skirt B A 42 0.422 0.665 (B.normCoord gloss a) := by
  rw [P.flag] at h
  exact skirt h

theorem tag_flag (i) (h : 0 < f.flag a) : f.win.tag i a = 1 := by
  rw [P.tag]
  apply (P.flag_edge h).one <;> brace

theorem mark_mem (i a) : f.mark i a ∈ Icc 0 1 := by
  rw [P.mark]
  exact coat_mem

theorem mark_edge {i} (h : 0 < f.mark i a) :
    Skirt B A 43.5 0.418 0.664 (B.normCoord gloss a) := by
  rw [P.mark] at h
  exact skirt h

theorem flag_mark {i} (h : 0 < f.mark i a) : f.flag a = 1 := by
  rw [P.flag]
  apply (P.mark_edge h).one <;> brace

theorem light_mem (a) : f.light a ∈ Icc 0 1 := by
  rw [P.light]
  exact coat_mem

theorem light_edge (h : 0 < f.light a) :
    Skirt B A 44.5 0.415 0.663 (B.normCoord gloss a) := by
  rw [P.light] at h
  exact skirt h

theorem mark_light (i) (h : 0 < f.light a) : f.mark i a = 1 := by
  rw [P.mark]
  apply (P.light_edge h).one <;> brace

theorem canvas_mem (a) : f.canvas a ∈ Icc 0 1 := by
  rw [P.canvas]
  exact coat_mem

theorem canvas_edge (h : 0 < f.canvas a) :
    Skirt B A 45.5 0.413 0.662 (B.normCoord gloss a) := by
  rw [P.canvas] at h
  exact skirt h

theorem light_canvas (h : 0 < f.canvas a) : f.light a = 1 := by
  rw [P.light]
  apply (P.canvas_edge h).one <;> brace

theorem haze_mem (i a) : f.haze i a ∈ Icc 0 1 := by
  rw [P.haze]
  exact P.flag_mem _

theorem haze_mark {i} (h : 0 < f.mark i a) : f.haze i a = 1 := by
  rw [P.haze]
  exact P.flag_mark h

theorem flag_light (h : 0 < f.light a) : f.flag a = 1 :=
  P.flag_mark (lit_one (P.mark_light false h))

theorem haze_light (i) (h : 0 < f.light a) : f.haze i a = 1 := by
  rw [P.haze]
  exact P.flag_light h

theorem flag_visible (h : f.Visible a) : 0 < f.flag a := by
  rcases h with ⟨i, h⟩ | h
  · rwa [P.haze] at h
  · exact h

theorem check_light (h : 0 < f.light a) : f.Check a :=
  .inl (.inr (lit_one (P.flag_light h)))

theorem cover (h : f.Visible a) :
    ∃ b j, f.win.pos a = f.win.pos b ∧ 9/10 ≤ f.win.tag j b :=
  ⟨a, 0, rfl, by rw [P.tag_flag _ (P.flag_visible h)]; brace⟩

theorem ink_flag (h : 0 < f.flag a) : f.ink a = 1 :=
  P.ink_tag (lit_one (P.tag_flag 0 h))

theorem ink_check (h : f.Check a) : f.ink a = 1 := by
  rcases h with h | ⟨i, h⟩
  · exact P.ink_flag (P.flag_visible h)
  · exact P.ink_tag (lt_trans (by brace) h)

theorem ink_light (h : 0 < f.light a) : f.ink a = 1 :=
  P.ink_check (P.check_light h)

theorem ink_haze {i} (h : 0 < f.haze i a) : f.ink a = 1 :=
  P.ink_check (.inl (.inl ⟨i, h⟩))

/-! ## Regions -/

theorem lip_deep :
    d ≤ lip B A (c 1) true ∧ d ≤ lip B A (c 1) false ↔ k.deep d c := by
  rw [Kit.deep, P.bay, P.year]
  exact and_congr (le_div_iff₀ P.narrow) (le_div_iff₀ P.pole)

theorem height (h : Hem B A d j c) (hd : 0 ≤ d) : |c 1| ≤ 0.5 := by
  have dz : k.deep 0 c := P.lip_deep.mp ⟨hd.trans h.upper, hd.trans h.lower⟩
  rw [Kit.deep, P.bay, zero_mul, zero_mul] at dz
  have h₁ := nonneg_of_mul_nonneg_right dz.1 P.positive.h_pos
  have h₂ := nonneg_of_mul_nonneg_right dz.2 P.positive.h_pos
  brace [h₁, h₂]

theorem pen (h : 0 < f.ink a) :
    let c := B.normCoord gloss a
    |c 1| ≤ 0.5 ∧ |c 2| ≤ 0.426 ∧ |c 3| ≤ 0.667 := by
  have e := P.ink_edge h
  refine ⟨P.height e.toHem (by brace), ?_⟩
  have r := e.reach
  unfold Kit.reach at r
  brace [r, e.impact]

theorem bunk_ink (h : 0 < f.ink a) : B.normCoord gloss a ∈ bunk := by
  obtain ⟨p, q, r⟩ := P.pen h
  brace [p, q, r]

theorem berth_ink (h : 0 < f.ink a) : B.normCoord gloss a ∈ berth :=
  bunk_subset (P.bunk_ink h)

theorem pos_bunk (h : B.normCoord gloss a ∈ bunk) :
    f.win.pos a = k.fan.guide.Z a := by
  rw [P.pos, Function.comp_apply, clamp_eq P.positive h]

theorem pos_ink (h : 0 < f.ink a) :
    f.win.pos a = k.fan.guide.Z a :=
  P.pos_bunk (P.bunk_ink h)

/-! ## The chord switch -/

theorem shine_at (a : Coord K) :
    f.shine a.1 = trim gloss B A 46.5 0.411 (B.normCoord gloss a 1)
      (B.normCoord gloss a 2) := congrFun P.shine a.1

theorem shine_mem (l) : f.shine l ∈ Icc 0 1 := by
  rw [P.shine, gleam]
  exact trim_mem

theorem shine_edge (h : 0 < f.shine a.1) :
    Hem B A 46.5 0.411 (B.normCoord gloss a) := by
  rw [P.shine_at] at h
  exact hem h.ne'

theorem canvas_shine (h : 0 < f.shine a.1)
    (e : Kit.reach (B.normCoord gloss a) ≤ 0.661^2) :
    f.canvas a = 1 := by
  have t : Skirt B A _ _ _ _ := ⟨P.shine_edge h, e⟩
  rw [P.canvas]
  apply t.one <;> brace

theorem canvas_short (h : 0 < f.shine a.1) (e : |B.normCoord gloss a 3| ≤ 0.01) :
    f.canvas a = 1 := by
  apply P.canvas_shine h
  unfold Kit.reach
  brace [(P.shine_edge h).impact, e]

theorem plus_stamp (h : 0 < f.plus a) : stamp B k a < 1 := by
  rw [P.plus] at h
  karith [rise_pos h.ne']

theorem minus_stamp (h : 0 < f.minus a) : 0 < stamp B k a := by
  rw [P.minus] at h
  karith [rise_pos h.ne']

theorem hinge_range (a) : f.hinge a ∈ Icc 0 1 := by
  rw [P.hinge]
  exact rise_mem

theorem hinge_zero (h : B.normCoord gloss a 3 ≤ -0.01) : f.hinge a = 0 := by
  rw [P.hinge, stamp, P.shape.lower h]
  exact rise_zero (by brace)

theorem hinge_one (h : 0.01 ≤ B.normCoord gloss a 3) : f.hinge a = 1 := by
  rw [P.hinge, stamp, P.shape.upper h]
  exact rise_one (by brace)

theorem switch (h : 0 < f.shine l) :
    ∃ s t, f.canvas (l, s) = 1 ∧ f.canvas (l, t) = 1 ∧
      f.hinge (l, s) = 0 ∧ f.hinge (l, t) = 1 := by
  have chord (s : K) : B.normCoord gloss (l, s * B.unit gloss) 3 = s :=
    mul_div_cancel_right₀ _ P.positive.unit.ne'
  exact
    ⟨_, _,
      P.canvas_short h (by rw [chord]; brace),
      P.canvas_short h (by rw [chord]; brace),
      P.hinge_zero (chord (-0.01)).le,
      P.hinge_one (chord 0.01).ge⟩

theorem stamp_mono (l) (h : s ≤ t) : stamp B k (l, s) ≤ stamp B k (l, t) :=
  P.shape.mono (B.normLabel l) (div_le_div_of_nonneg_right h P.positive.unit.le)

theorem hinge_mono (l) (h : s ≤ t) : f.hinge (l, s) ≤ f.hinge (l, t) := by
  rw [P.hinge, P.hinge]
  exact rise_mono (by karith [P.stamp_mono l h])

theorem plus_mem (a) : f.plus a ∈ Icc 0 1 := by
  rw [P.plus]
  exact rise_mem

theorem plus_anti (l) (h : s ≤ t) : f.plus (l, t) ≤ f.plus (l, s) := by
  rw [P.plus, P.plus]
  exact rise_mono (by karith [P.stamp_mono l h])

theorem minus_mem (a) : f.minus a ∈ Icc 0 1 := by
  rw [P.minus]
  exact rise_mem

theorem minus_mono (l) (h : s ≤ t) : f.minus (l, s) ≤ f.minus (l, t) := by
  rw [P.minus, P.minus]
  exact rise_mono (by karith [P.stamp_mono l h])

theorem plus_guard (h : f.hinge a ≠ 1) : f.plus a = 1 := by
  rw [P.hinge] at h
  rw [P.plus]
  exact rise_one (by karith [rise_lt h])

theorem minus_guard (h : f.hinge a ≠ 0) : f.minus a = 1 := by
  rw [P.hinge] at h
  rw [P.minus]
  exact rise_one (by karith [rise_pos h])

theorem stretch (a) (h : s ∈ uIcc 0 a.2) : f.ink a ≤ f.ink (a.1, s) := by
  rw [P.ink]
  apply coat_toward (l := a.1) (t := a.2)
  rcases mem_uIcc.mp h with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
    exact neg_le_neg h.1

theorem between (l) (hs : s ≤ t) (hv : t ≤ v) :
    min (f.light (l, s)) (f.light (l, v)) ≤ f.light (l, t) := by
  rw [P.light]
  exact coat_between hs hv

theorem betweenCanvas (l) (hs : s ≤ t) (hv : t ≤ v) :
    min (f.canvas (l, s)) (f.canvas (l, v)) ≤ f.canvas (l, t) := by
  rw [P.canvas]
  exact coat_between hs hv

/-! ## Package for a shot -/

theorem aperture {h : ℝ} (extent : ∀ a, 0 < f.ink a → Price (-h) a.2) :
    f.shot.Aperture h where
  ink := P.ink_mem
  stretch a := P.stretch a
  extend := P.ink_light
  extent ha := extent _ (lit ha)
  shine := P.shine_mem
  canvas := P.canvas_mem
  hinge := P.hinge_range
  light := P.light_canvas
  between l := P.betweenCanvas l
  switch := P.switch
  mono _ := fun _ _ => P.hinge_mono _
  plus := P.plus_mem
  minus := P.minus_mem
  antitone l := fun _ _ => P.plus_anti l
  monotone l := fun _ _ => P.minus_mono l
  guard_plus _ _ := P.plus_guard
  guard_minus _ _ := P.minus_guard

/-! ## Paint in normalized coordinates -/

theorem paintAt (a : Coord K) : k.PaintAt f (B.normCoord gloss a) a where
  pos h j r := P.pos_bunk ⟨h.trans (by brace), j, r⟩
  edge h := by
    have ht : 0 < f.flag a := by
      rcases h with h | h | h | ⟨_, h⟩
      · exact lit_one (P.flag_light h)
      · exact h
      · exact P.flag_visible (.inl h)
      · exact lit_one (P.flag_mark h)
    have r := P.flag_edge ht
    exact ⟨P.lip_deep.mp ⟨r.upper, r.lower⟩, by brace [r.impact], r.reach⟩
  fill h := by
    obtain ⟨u, v⟩ := P.lip_deep.mpr h.1
    have t : Hem B A 47 0.410 (B.normCoord gloss a) :=
      ⟨u, v, sq_le_sq.mpr (h.2.1.trans (le_abs_self _))⟩
    have s : f.shine a.1 = 1 := by
      rw [P.shine_at]
      apply t.trim_one <;> brace
    have c := P.canvas_shine (lit_one s) h.2.2
    have e := P.light_canvas (lit_one c)
    exact ⟨e, s, c, P.flag_light (lit_one e)⟩
  taper := P.canvas_shine
  plus := P.plus_stamp
  minus := P.minus_stamp

theorem coord (c : V4 K) : k.coord c = B.param gloss c := by
  rw [Kit.coord, P.bay]

theorem painted : k.Painted f where
  guide := P.guide
  fringe := P.fringe
  q := P.q
  p := P.p
  atCoord c := by
    rw [P.coord]
    have h := P.paintAt (B.param gloss c)
    rwa [P.positive.normCoord_param] at h

/-- Same paint with the same year and mesh. -/
theorem same {k' f'} (Q : Drawn B A k' m f') : k.SamePaint k' f f' where
  light := P.light.trans Q.light.symm
  shine := P.shine.trans Q.shine.symm
  flag := P.flag.trans Q.flag.symm
  canvas := P.canvas.trans Q.canvas.symm
  knit := P.knit.trans Q.knit.symm
  fine := P.fine.trans Q.fine.symm
  hinge h := by
    rw [P.hinge, Q.hinge, P.coord, stamp, stamp, P.positive.normCoord_param, h]
  pos e := by
    rw [P.pos, Q.pos]
    funext a
    have h := e _ (fence_berth (B.normCoord gloss a))
    rw [P.coord, Q.coord] at h
    exact h

end Drawn

end

/-! ## Motion relative to depth

Protection of a seam asks for relative control of changes in
depth—relative to a width plus the initial absolute depth.
This makes sense even when not in the aperture.
-/

section
omit [Request] [Design] [Forecast]

theorem price_of_small {x : K} (h : |x| ≤ 1000) : Price 0 x :=
  Price.of_abs_le (b := 1000) (by zprice []) (h.trans (le_abs_self _))

theorem tiny {x : K} (h : High 0 x) : |x| ≤ 0.01 := by
  have e : Low 0 (0.01 : K) := by zprice []
  brace [h.abs_lt e]

/-- Relative motion at zero cost, using 1 as the reference size. -/
def Similar (x y : K) : Prop :=
  High 0 ((y-x) / (|x| + 1))

namespace Similar

variable {x y z : K}

theorem via (h : High 0 (y-x)) : Similar x y := by
  have l : Low 0 (|x| + 1) := ExactPrice.one.low.of_abs_le (by brace)
  simpa only [Similar, sub_zero] using h.div l

theorem refl (x) : Similar x x := via (by rw [sub_self]; exact .zero)

theorem high (h : Similar x y) (b : Price 0 x) : High 0 (y-x) := by
  unfold Similar at h
  simpa only [add_zero, div_mul_cancel₀ _ (show |x| + 1 ≠ 0 by brace)]
    using h.mul_price (b.abs.add Price.one)

theorem close (h : Similar x y) : |y - x| ≤ 0.01 * (|x|+1) := by
  have e := tiny h
  have p : 0 < |x| + 1 := by brace
  rwa [abs_div, abs_of_pos p, div_le_iff₀ p] at e

private theorem alter {a : K} (h : High 0 (a / (|x|+1)))
    (e : |x|+1 ≤ 1000 * (|y|+1)) : High 0 (a / (|y|+1)) := by
  have p : Price 0 ((|x|+1) / (|y|+1)) := by
    apply price_of_small
    rw [abs_of_pos (div_pos (by brace) (by brace)), div_le_iff₀ (by brace)]
    exact e
  have q := h.mul_price p
  rwa [add_zero, ← mul_div_assoc, div_mul_cancel₀ _ (by brace)] at q

private theorem exchange (h : Similar x y) :
    |x|+1 ≤ 1000 * (|y|+1) := by
  have a := abs_sub_abs_le_abs_sub x y
  rw [abs_sub_comm] at a
  karith [a, h.close, abs_nonneg y]

theorem symm (h : Similar x y) : Similar y x := by
  unfold Similar
  rw [← neg_sub, neg_div]
  exact (alter h h.exchange).neg

theorem trans (h : Similar x y) (k : Similar y z) : Similar x z := by
  unfold Similar
  rw [← sub_add_sub_cancel z y x, add_div]
  exact (alter k h.symm.exchange).add h

/-- Measuring in width units. -/
theorem units {w : K} (hw : 0 < w) :
    Similar (x / w) (y / w) ↔ High 0 ((y - x) / (|x| + w)) := by
  rw [Similar, ← sub_div, abs_div, abs_of_pos hw, div_add_one hw.ne',
    div_div_div_cancel_right₀ hw.ne']

end Similar
end

/-- Protect both seams in a move of the height label. -/
def Preserve (B : Bay K) (A : Almanac K) (x y : K) : Prop :=
  ∀ b, Similar (lip B A x b) (lip B A y b)

namespace Preserve

variable {B : Bay K} {A : Almanac K} {x y z : K}

theorem refl (x) : Preserve B A x x := fun _ => Similar.refl _
theorem symm (h : Preserve B A x y) : Preserve B A y x := fun b => (h b).symm
theorem trans (h : Preserve B A x y) (k : Preserve B A y z) : Preserve B A x z :=
  fun b => (h b).trans (k b)

/-- Automatic if the absolute movement is small compared with
both aperture widths. -/
theorem of_high {u : ℝ} (p : Price 0 B.h)
    (upper : Low u A.width.narrow) (lower : Low u A.width.pole)
    (h : High u (y-x)) : Preserve B A x y := by
  intro b
  apply Similar.via
  cases b
  · change High 0 (B.h * (0.5 + y) / _ - B.h * (0.5 + x) / _)
    rw [← sub_div, ← mul_sub, add_sub_add_left_eq_sub]
    zprice [p, h, lower]
  · change High 0 (B.h * (0.5 - y) / _ - B.h * (0.5 - x) / _)
    rw [← sub_div, ← mul_sub, sub_sub_sub_cancel_left, ← neg_sub]
    zprice [p, h, upper]

end Preserve

/-! ## Holomorphic motion

These statements will serve both for uniform thickness (in
actual shot labels) and for more anisotropic motion where
we track relative depth changes.

Though the markers are defined globally, some intermediate
expressions can be very large even at the natural widths.
We use the fact that rise saturates. Uniform quadratic cutoffs
then follow from boundedness on support; and a relative move
suffices for either seam factor. See `Label` for Swirl and Quiet.
-/

section

variable {X : Type} [Arcs X] {S : Span X} {u : ℝ}

section
omit [Request] [Design] [Forecast]

variable {f g : X → K} {d y : K}

private theorem quiet_eq (h : Quiet S u f) (e : f S.x = g S.x)
    (k : EqOn f g S.s) : Quiet S u g :=
  ⟨h.toSwirl.congr e k, h.nonneg, e ▸ h.price⟩

/-- Nonzero somewhere in the motion. -/
private def Live (S : Span X) (f : X → K) : Prop :=
  ∃ w ∈ insert S.x S.s, f w ≠ 0

private theorem quiet_if_live (e : 0 ≤ u) (h : Live S f → Quiet S u f) : Quiet S u f := by
  by_cases p : Live S f
  · exact h p
  · unfold Live at p
    push Not at p
    exact quiet_eq (Quiet.const e Price.zero) (p _ (mem_insert _ _)).symm
      (fun _ hw => (p _ (mem_insert_of_mem _ hw)).symm)

private theorem quiet_short (e : 0 ≤ u) (hf : Swirl S u f)
    {w} (hw : w ∈ insert S.x S.s) (b : |f w| ≤ 2) : Quiet S u f := by
  apply hf.quiet e
  have p := price_of_small (b.trans (by brace))
  rcases hw with rfl | h
  · exact p
  · simpa only [sub_sub_cancel] using p.sub ((hf.moves h).price.mono e)

variable [ArcTheory] [ElemTheory]

private theorem quiet_fall (hf : Quiet S u f) (hy : Price 0 y) :
    Quiet S u (fun x => fall gloss y (f x)) := by
  exact ((Quiet.const hf.nonneg (by zprice [])).mul ((Quiet.const hf.nonneg hy).sub hf)).rise

/-- Width-preserving on a sum of squares, even in an unbounded
part of the chart. -/
private theorem quiet_round (e : 0 ≤ u) (hy : |y| ≤ 1)
    (hf : Swirl S u f) (hg : Swirl S u g) :
    Quiet S u (fun x => fall gloss (y^2) (f x ^ 2 + g x ^ 2)) := by
  refine quiet_if_live e ?_
  rintro ⟨w, hw, h⟩
  have r := fall_edge h
  exact quiet_fall ((quiet_short e hf hw (by brace [r, hy])).sq.add
    (quiet_short e hg hw (by brace [r, hy])).sq) (price_of_small (by brace [hy]))

private theorem quiet_square (e : 0 ≤ u) (hy : |y| ≤ 1)
    (hf : Swirl S u f) :
    Quiet S u (fun x => fall gloss (y^2) (f x ^ 2)) := by
  simpa only [sq, zero_mul, add_zero] using quiet_round e hy hf (.const 0)

theorem quiet_clip (e : 0 ≤ u) (hf : Swirl S u f) :
    Quiet S u (fun x => clip gloss (f x)) := by
  refine quiet_if_live e ?_
  rintro ⟨w, hw, h⟩
  unfold clip at h
  exact (quiet_short e hf hw (by brace [fall_edge (right_ne_zero_of_mul h)])).mul
    (quiet_square e (by brace) hf)

theorem swirl_fence {b : X → V4 K} (e : 0 ≤ u) (h : Swirl S u b) :
    Swirl S u (fun x => fence gloss (b x)) :=
  (h.atIdx 0).vec4 (quiet_clip e (h.atIdx 1)).toSwirl (quiet_clip e (h.atIdx 2)).toSwirl
    (quiet_clip e (h.atIdx 3)).toSwirl

private theorem quiet_seam (hd : |d| ≤ 100) (hf : Hol f S.s)
    (h : ∀ w ∈ S.s, Similar (f S.x) (f w)) :
    Quiet S 0 (fun x => gloss.rise (2 * (f x - d))) := by
  rcases le_total (f S.x) (-1000) with lo | l
  · refine quiet_eq (Quiet.const le_rfl Price.zero)
      (rise_zero (by brace [hd, lo])).symm ?_
    intro w hw
    have e := (h w hw).close
    rw [abs_of_nonpos (show f S.x ≤ 0 by brace [lo])] at e
    exact (rise_zero (by karith [(abs_le.mp hd).1, lo, (abs_le.mp e).2])).symm
  rcases le_total 1000 (f S.x) with hi | r
  · refine quiet_eq (Quiet.const le_rfl Price.one)
      (rise_one (by brace [hd, hi])).symm ?_
    intro w hw
    have e := (h w hw).close
    rw [abs_of_nonneg (show 0 ≤ f S.x by brace [hi])] at e
    exact (rise_one (by karith [(abs_le.mp hd).2, hi, (abs_le.mp e).1])).symm
  have p := price_of_small (abs_le.mpr ⟨l, r⟩)
  have q : Quiet S 0 f := ⟨⟨hf, fun hw => (h _ hw).high p⟩, le_rfl, p⟩
  exact ((Quiet.const le_rfl (by zprice [])).mul (q.sub
    (Quiet.const le_rfl (price_of_small (by brace [hd]))))).rise

end

/-- Depth-respecting motion in normalized coordinates. -/
structure Glide (S : Span X) (B : Bay K) (A : Almanac K) (c : X → V4 K) : Prop where
  swirl : Swirl S 0 c
  guards (w) : w ∈ S.s → Preserve B A (c S.x 1) (c w 1)

/-- A motion in the shot labels. -/
structure Stroke (S : Span X) (B : Bay K) (A : Almanac K)
    (k : X → Kit K) (m : Weft.Pattern K) (f : X → Half K) (a : X → Coord K) : Prop where
  draw (w) : Drawn B A (k w) m (f w)
  glide : Glide S B A (fun w => B.normCoord gloss (a w))
  pulse : Hol (fun w => stamp B (k w) (a w)) S.s

variable {B : Bay K} {A : Almanac K}

theorem hol_lip {z : X → K} {s} (h : Hol z s) (b : Bool) :
    Hol (fun w => lip B A (z w) b) s := by
  unfold lip
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> zmove <;> exact h

variable {k : X → Kit K} {m : Weft.Pattern K} {f : X → Half K} {a : X → Coord K}

section
variable [ArcTheory] [ElemTheory]

namespace Glide

variable {c : X → V4 K} {d j e : K}

theorem trimQuiet (g : Glide S B A c) (hd : |d| ≤ 100) (hj : |j| ≤ 1) :
    Quiet S 0 (fun w => trim gloss B A d j (c w 1) (c w 2)) := by
  have q (b : Bool) := quiet_seam (S := S) hd
    (hol_lip (g.swirl.atIdx 1).hol b) (fun w hw => g.guards w hw b)
  exact ((q true).mul (q false)).mul (quiet_square le_rfl hj (g.swirl.atIdx 2))

theorem coatQuiet (g : Glide S B A (fun w => B.normCoord gloss (a w)))
    (hd : |d| ≤ 100) (hj : |j| ≤ 1) (he : |e| ≤ 1) :
    Quiet S 0 (fun w => coat gloss B A d j e (a w)) :=
  (g.trimQuiet hd hj).mul
    (quiet_round le_rfl he (g.swirl.atIdx 2) (g.swirl.atIdx 3))

end Glide

namespace Stroke

variable (s : Stroke S B A k m f a)
include s

theorem ink : Quiet S 0 (fun w => (f w).ink (a w)) := by
  simp only [fun w => (s.draw w).ink]
  apply s.glide.coatQuiet <;> brace

theorem tag (i) : Quiet S 0 (fun w => (f w).win.tag i (a w)) := by
  simp only [fun w => (s.draw w).tag]
  apply s.glide.coatQuiet <;> brace

theorem flag : Quiet S 0 (fun w => (f w).flag (a w)) := by
  simp only [fun w => (s.draw w).flag]
  apply s.glide.coatQuiet <;> brace

theorem mark (i) : Quiet S 0 (fun w => (f w).mark i (a w)) := by
  simp only [fun w => (s.draw w).mark]
  apply s.glide.coatQuiet <;> brace

theorem light : Quiet S 0 (fun w => (f w).light (a w)) := by
  simp only [fun w => (s.draw w).light]
  apply s.glide.coatQuiet <;> brace

theorem canvas : Quiet S 0 (fun w => (f w).canvas (a w)) := by
  simp only [fun w => (s.draw w).canvas]
  apply s.glide.coatQuiet <;> brace

theorem haze (i) : Quiet S 0 (fun w => (f w).haze i (a w)) := by
  simp only [fun w => (s.draw w).haze]
  exact s.flag

theorem shine : Quiet S 0 (fun w => (f w).shine (a w).1) := by
  simp only [fun w => (s.draw w).shine_at (a w)]
  apply s.glide.trimQuiet <;> brace

end Stroke
end

variable [ElemTheory]

omit [Request] [Design] [Forecast] in
private theorem tint {x : X → K} {s} (h : Hol x s) (e : ∀ w, |x w| ≤ 1000) :
    Hol (fun w => gloss.rise (x w)) s :=
  fun _ p q => (h p q).smoothTransition (fun _ _ =>
    (price_of_small (e _)).sub (price_of_small (e _)))

namespace Stroke

variable (s : Stroke S B A k m f a)
include s

omit [ElemTheory] in
private theorem stamp_mem (w) : stamp B (k w) (a w) ∈ Icc 0 1 :=
  (s.draw w).shape.range _

theorem hinge : Hol (fun w => (f w).hinge (a w)) S.s := by
  simp only [fun w => (s.draw w).hinge]
  exact tint (((Hol.const _).mul s.pulse).sub (.const _))
    (fun w => by brace [s.stamp_mem w])

theorem plus : Hol (fun w => (f w).plus (a w)) S.s := by
  simp only [fun w => (s.draw w).plus]
  exact tint ((Hol.const _).sub ((Hol.const _).mul s.pulse))
    (fun w => by brace [s.stamp_mem w])

theorem minus : Hol (fun w => (f w).minus (a w)) S.s := by
  simp only [fun w => (s.draw w).minus]
  exact tint ((Hol.const _).mul s.pulse) (fun w => by brace [s.stamp_mem w])

end Stroke
end

/-! ## Uniformity over actual labels -/

section
omit [Request] [Design] [Forecast]
variable (B : Bay K)

theorem lifts_normLabel : Lifts B.normLabel := by
  unfold Bay.normLabel Bay.tile; zmove

theorem lifts_normCoord : Lifts (B.normCoord gloss) := by
  unfold Bay.normCoord withLast; zmove [lifts_normLabel]; zside

theorem lifts_rise : Lifts gloss.rise := by
  change Lifts K.smoothTransition
  zmove

theorem lifts_fence : Lifts (fence gloss) := by
  unfold fence clip fall
  zmove [lifts_rise] <;> zside
end

private theorem lifts_trim (B : Bay K) (A : Almanac K) (d j) :
    Lifts (Function.uncurry (trim gloss B A d j)) := by
  unfold trim fall lip
  simp only [Bool.false_eq_true, ↓reduceIte]
  zmove [lifts_rise] <;> zside

/-- Uniform motion inputs for one family of cap pens. -/
structure Tapestry (u : ℝ) (B : Bay K) (A : Almanac K)
    (k : K → Kit K) (m : Weft.Pattern K) (f : K → Half K) : Prop where
  draw (v) : Drawn B A (k v) m (f v)
  glide (x : K × Coord K) :
    Glide (around u x) B A (fun w => B.normCoord gloss w.2)
  lifts : Lifts (fun x : K × V4 K => (k x.1).pulse x.2)
  pulse (x : K × Coord K) :
    Hol (fun w => stamp B (k w.1) w.2) (disc u x)

namespace Tapestry

variable {u : ℝ} {B : Bay K} {A : Almanac K}
  {k : K → Kit K} {m : Weft.Pattern K} {f : K → Half K}
  (s : Tapestry u B A k m f)
include s

theorem liftStamp : Lifts (fun w : K × Coord K => stamp B (k w.1) w.2) := by
  unfold stamp
  zmove [s.lifts, lifts_normCoord] <;> zside

theorem stroke (x : K × Coord K) :
    Stroke (around u x) B A (fun w => k w.1) m (fun w => f w.1) Prod.snd :=
  ⟨fun w => s.draw w.1, s.glide x, s.pulse x⟩

variable [ElemTheory]

theorem hinge : UniformZ u (fun w : K × Coord K => (f w.1).hinge w.2) where
  lifts := by
    simp only [fun w => (s.draw w).hinge]
    zmove [lifts_rise, s.liftStamp]; zside
  hol x := (s.stroke x).hinge

theorem plus : UniformZ u (fun w : K × Coord K => (f w.1).plus w.2) where
  lifts := by
    simp only [fun w => (s.draw w).plus]
    zmove [lifts_rise, s.liftStamp]; zside
  hol x := (s.stroke x).plus

theorem minus : UniformZ u (fun w : K × Coord K => (f w.1).minus w.2) where
  lifts := by
    simp only [fun w => (s.draw w).minus]
    zmove [lifts_rise, s.liftStamp]; zside
  hol x := (s.stroke x).minus

variable [ArcTheory]

omit s [ElemTheory] [ArcTheory] in
private theorem striped {d j e : K} {F : K → Coord K → K}
    (h : ∀ v, F v = coat gloss B A d j e)
    (p : ∀ x : K × Coord K, Quiet (around u x) 0 (fun w => F w.1 w.2)) :
    UniformZ u (fun w : K × Coord K => F w.1 w.2) where
  lifts := by
    simp only [h]
    unfold coat trimPlus fall
    zmove [lifts_trim, lifts_rise, lifts_normCoord] <;> zside
  hol x := (p x).hol

theorem ink : UniformZ u (fun w : K × Coord K => (f w.1).ink w.2) :=
  striped (F := fun v => (f v).ink)
    (fun v => (s.draw v).ink) (fun x => (s.stroke x).ink)

theorem tag (i) : UniformZ u (fun w : K × Coord K => (f w.1).win.tag i w.2) :=
  striped (F := fun v => (f v).win.tag i)
    (fun v => (s.draw v).tag i) (fun x => (s.stroke x).tag i)

theorem flag : UniformZ u (fun w : K × Coord K => (f w.1).flag w.2) :=
  striped (F := fun v => (f v).flag)
    (fun v => (s.draw v).flag) (fun x => (s.stroke x).flag)

theorem mark (i) : UniformZ u (fun w : K × Coord K => (f w.1).mark i w.2) :=
  striped (F := fun v => (f v).mark i)
    (fun v => (s.draw v).mark i) (fun x => (s.stroke x).mark i)

theorem light : UniformZ u (fun w : K × Coord K => (f w.1).light w.2) :=
  striped (F := fun v => (f v).light)
    (fun v => (s.draw v).light) (fun x => (s.stroke x).light)

theorem canvas : UniformZ u (fun w : K × Coord K => (f w.1).canvas w.2) :=
  striped (F := fun v => (f v).canvas)
    (fun v => (s.draw v).canvas) (fun x => (s.stroke x).canvas)

theorem haze (i) : UniformZ u (fun w : K × Coord K => (f w.1).haze i w.2) := by
  simp only [fun v => (s.draw v).haze]
  exact s.flag

theorem shine : UniformZ u (fun w : K × Launch K => (f w.1).shine w.2) where
  lifts := by
    simp only [fun v => (s.draw v).shine]
    unfold gleam
    zmove [lifts_trim, lifts_normLabel] <;> zside
  hol x := by
    let S := around u x
    have h := Swirl.id u x
    have q : Swirl S u (fun w => (w.1, (w.2, (0:K)))) :=
      h.fst.pair (h.snd.pair (.const _))
    exact q.thenHol (s.stroke _).shine.hol

end Tapestry

/-! ## Paint rendering -/

section
open scoped ZoomCalc.ZRead

section
omit [Request] [Design] [Forecast]

theorem models_rise : Models gloss.rise plain.rise := by
  unfold gloss plain; zread

private theorem models_fall :
    Models (fun p : K × K => fall gloss p.1 p.2) (fun p => fall plain p.1 p.2) := by
  unfold fall; zread [models_rise]

theorem models_fence : Models (fence gloss) (fence plain) := by
  have h : Models (clip gloss) (clip plain) := by
    unfold clip
    zread [models_fall, @read_sci]
  unfold fence
  zread [h]

end

namespace Drawn

variable {B : Bay K} {A : Almanac K} {k : Kit K} {r : Hy (Kit ℝ)}
  {m : Weft.Pattern K} {f : Half K}
  (P : Drawn B A k m f) (L : k.Link r)
include P L

theorem linkYear : A.Link r.year := P.year ▸ L.year
theorem linkBay : B.Link r.fan.bay := P.bay ▸ L.bay

theorem modelStamp : Models (stamp B k) (r.clock plain) := by
  unfold stamp Kit.clock
  zread [L.pulse, (P.linkBay L).normCoord P.positive]

theorem modelClamp : Models (clamp gloss B) (clamp plain r.fan.bay) := by
  unfold clamp
  zread [(P.linkBay L).param, models_fence, (P.linkBay L).normCoord P.positive]

private theorem modelLip (b : Bool) :
    Models (fun z => lip B A z b) (fun z => lip r.fan.bay r.year z b) := by
  unfold lip
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · zread [(P.linkBay L).h, @read_sci, (P.linkYear L).width.pole]
    exact P.pole.ne'
  · zread [(P.linkBay L).h, @read_sci, (P.linkYear L).width.narrow]
    exact P.narrow.ne'

private theorem modelTrim {d j : K} {d' j' : Hy ℝ} (hd : Reads d d') (hj : Reads j j') :
    Models (fun p : K × K => trim gloss B A d j p.1 p.2)
      (fun p => trim plain r.fan.bay r.year d' j' p.1 p.2) := by
  unfold trim
  zread [models_rise, P.modelLip L, models_fall, hd, hj]

private theorem modelCoat {d j e : K} {d' j' e' : Hy ℝ} (hd : Reads d d')
    (hj : Reads j j') (he : Reads e e') :
    Models (coat gloss B A d j e) (coat plain r.fan.bay r.year d' j' e') := by
  unfold coat trimPlus
  zread [P.modelTrim L hd hj, he, models_fall, (P.linkBay L).normCoord P.positive]

private theorem modelShine : Models f.shine (gleam r.fan.bay r.year plain) := by
  rw [P.shine]
  unfold gleam
  zread [P.modelTrim L (d := 46.5) (j := 0.411)
    (read_sci _ _ _) (read_sci _ _ _), (P.linkBay L).normLabel P.positive]

/-- From the render of the bare geometry to the full render. -/
theorem render (p : Hy Print)
    (bare : f.bare.BareRender (r.raw p).bare) :
    f.Render (r.raw p) where
  bare := bare
  shine := P.modelShine L
  ink := by
    rw [P.ink]
    change Models _ (coat plain r.fan.bay r.year 40 0.426 0.667)
    apply P.modelCoat L <;> zread [@read_sci]
  tag i := by
    rw [P.tag]
    change Models _ (coat plain r.fan.bay r.year 41 0.424 0.666)
    apply P.modelCoat L <;> zread [@read_sci]
  flag := by
    rw [P.flag]
    change Models _ (coat plain r.fan.bay r.year 42 0.422 0.665)
    apply P.modelCoat L <;> zread [@read_sci]
  light := by
    rw [P.light]
    change Models _ (coat plain r.fan.bay r.year 44.5 0.415 0.663)
    apply P.modelCoat L <;> zread [@read_sci]
  canvas := by
    rw [P.canvas]
    change Models _ (coat plain r.fan.bay r.year 45.5 0.413 0.662)
    apply P.modelCoat L <;> zread [@read_sci]
  hinge := by
    rw [funext P.hinge]
    change Models _ (fun a => plain.rise (3 * r.clock plain a - 1))
    zread [models_rise, P.modelStamp L]
  plus := by
    rw [funext P.plus]
    change Models _ (fun a => plain.rise (3 - 3 * r.clock plain a))
    zread [models_rise, P.modelStamp L]
  minus := by
    rw [funext P.minus]
    change Models _ (fun a => plain.rise (3 * r.clock plain a))
    zread [models_rise, P.modelStamp L]

end Drawn
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch
