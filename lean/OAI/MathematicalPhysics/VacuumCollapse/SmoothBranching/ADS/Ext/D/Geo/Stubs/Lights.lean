module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Current
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Apertures and pose

Signals of the coil (ADS dann). Even dim positive light is reliable.
Using jump estimates on short chords, we show exact pulse formulae on
the short window (`Wavy`) and localization by light. Then switching
and betweenness; finally we check the cheaper width in the slope
variable of the light. We also check the pose laws on the bright aperture.
Even before checking legality there is a part of the coil structure
that we isolate (a `Shell`); this is also helpful later for
rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

open Set

variable [Zoom]

namespace Shop

abbrev UnitI (x : K) := x ∈ Icc 0 1

lemma box_mul {x y} (a : UnitI x) (b : UnitI y) : UnitI (x * y) :=
  ⟨mul_nonneg a.1 b.1, (mul_le_of_le_one_left b.1 a.2).trans b.2⟩

lemma box_fill (c : Cam K) (x : K) {f} (a : ∀ y, UnitI (f y)) : UnitI (c.fill x f) := by
  unfold Cam.fill
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact box_mul (gate.box _) (a _)

lemma lit_fill {c : Cam K} {C : K → Prop} {p x} (g : c.Right C p) {f : K → K}
    (a : 0 < c.fill x f) : ∃ y, C y ∧ 0 < f y := by
  unfold Cam.fill at a
  split at a
  · exact (lt_irrefl _ a).elim
  · rename_i y e
    exact ⟨y, (g.yes e).1, pos_of_mul_pos_right a (gate.box _).1⟩

variable (s : Shop K)

lemma shine_box (l) : UnitI (s.shine l) :=
  box_fill _ _ (fun _ => Signals.beam_range ..)

lemma hinge_box (a) : UnitI (s.hinge a) := up_range ..

lemma canvas_def (t a) :
    s.canvas t a = s.door a * s.cam.fill (a.1 2) (fun y =>
      Signals.canvas s.roof t (s.highMark y a.1) (s.z y a 2)) :=
  rfl

lemma light_def (t a) :
    s.light t a = s.door a * s.cam.fill (a.1 2) (fun y =>
      Signals.light s.roof t (s.highMark y a.1) (s.z y a 2)) :=
  rfl

lemma door_box (a) : UnitI (s.door a) := gate.box _

lemma canvas_box (t a) : UnitI (s.canvas t a) := by
  rw [canvas_def]
  exact box_mul (s.door_box _) (box_fill _ _ fun _ => Signals.canvas_range ..)

lemma light_box (t a) : UnitI (s.light t a) := by
  rw [light_def]
  exact box_mul (s.door_box _) (box_fill _ _ fun _ => Signals.light_range ..)

variable {s : Shop K} {j : Case} {y : K} {l : Launch K} {a : Coord K}

namespace Prep
variable (h : s.Prep j)
include h

lemma pure_height (hy : s.Center y)
    (g : s.highMark y l ∈ Icc (0.5 * Signals.C s.roof) 3) : s.Pure y l :=
  pure_of_price_crest (h.ord.safe hy) h.ord.pattern
    (show Price 0 (s.highMark y l) by zprice +sign [g.1, g.2, (Signals.C_range s.roof).1])

lemma pure_shine (lit : 0 < s.shine l) : (s.coil j).Pure l := by
  obtain ⟨y, hy, g⟩ := lit_fill h.ord.cam lit
  exact ⟨y, hy, h.pure_height hy (Signals.heights_of_beam g)⟩

lemma door_small (d : s.door a ≠ 0) : |a.2| < 16 * s.ℓ := by
  have f := gate.scaled d (mul_pos (by norm_num) h.ord.pos_ℓ)
  linarith only [f]

lemma door_one (d : |a.2| ≤ 3 * s.ℓ) : s.door a = 1 := by
  have p := mul_pos (by norm_num : (0 : K) < 8) h.ord.pos_ℓ
  apply gate.one
  rw [abs_div, abs_of_pos p, div_le_iff₀ p]
  linarith only [d, p]

lemma wavy_of (d : s.door a ≠ 0) (hy : s.Center y) (hl : s.Pure y a.1) :
    (s.coil j).Wavy a :=
  ⟨y, hy, hl, show Price s.fee a.2 by zprice +sign [h.door_small d, h.ord.price_ℓ]⟩

lemma wavy_light (lit : 0 < s.light j.t a) : (s.coil j).Wavy a := by
  rw [light_def] at lit
  obtain ⟨y, hy, g⟩ := lit_fill h.ord.cam (pos_of_mul_pos_right lit (s.door_box _).1)
  exact h.wavy_of (left_ne_zero_of_mul lit.ne') hy
    (h.pure_height hy (Signals.heights_of_light h.taper g))

lemma wavy_canvas (lit : 0 < s.canvas j.t a) : (s.coil j).Wavy a := by
  rw [canvas_def] at lit
  obtain ⟨y, hy, g⟩ := lit_fill h.ord.cam (pos_of_mul_pos_right lit (s.door_box _).1)
  have e := Signals.light_one h.taper g
  exact h.wavy_of (left_ne_zero_of_mul lit.ne') hy
    (h.pure_height hy (Signals.heights_of_light h.taper (lt_of_lt_of_eq zero_lt_one e.symm)))

lemma plus (a) :
    s.warp.plus (s.warp.bend a) = Signals.fall s.H (2 * s.H) (a.2 - s.sw a.1) := by
  rw [← h.current.delay_bend]
  rfl

lemma minus (a) :
    s.warp.minus (s.warp.bend a) = Signals.rise (-(2 * s.H)) (-s.H) (a.2 - s.sw a.1) := by
  rw [← h.current.delay_bend]
  rfl

end Prep
end Shop

lemma lit_size {p : Pattern} {y : K} {c : Chord K} {r : Thread K} {a : Coord K}
    {t : Taper K} (h : c.Rise p y r) (g : t.Good p) (ha : p.wavy y a)
    (lit : 0 < Signals.light r.roof t (c.H p y a.1) (c.x a)) :
    |c.Y a - y| ≤ 3 * p.ℓ ∧ |a.2| ≤ 3 * p.ℓ := by
  have z := h.size ha (Signals.heights_of_light g lit).2
    (le_trans (by
      have p0 : 0 ≤ p.diam := sq_nonneg _
      linarith only [g.lo, p0]) (Signals.light_support g lit).2.le)
  exact ⟨z.1, z.2.1⟩

namespace Shop
variable {s : Shop K} {j : Case} {y : K} {l : Launch K} {a : Coord K}

variable [Jump]

namespace Prep
variable (h : s.Prep j)
include h

lemma rise (hy : s.Center y) : (s.chord y).Rise s.pat y s.toThread :=
  Jump.chord _ h.ord.pattern h.ord.thread.k (h.ord.thread.ribbon.pocket hy) (h.ord.safe hy)

lemma light_eq (hy : s.Center y) (ha : s.Wavy y a) :
    s.light j.t a = Signals.light s.roof j.t (s.highMark y a.1) ((s.chord y).x a) := by
  rw [light_def, h.ord.fill_eq hy ha.1, h.ord.z_eq ha]
  change s.door a * Signals.light _ _ _ ((s.chord y).x a) = _
  rcases (Signals.light_range s.roof j.t (s.highMark y a.1) ((s.chord y).x a)).1.eq_or_lt with e|e
  · rw [← e, mul_zero]
  · rw [h.door_one (lit_size (h.rise hy) h.taper ha e).2, one_mul]

lemma canvas_eq (hy : s.Center y) (ha : s.Wavy y a) :
    s.canvas j.t a = Signals.canvas s.roof j.t (s.highMark y a.1) ((s.chord y).x a) := by
  rw [canvas_def, h.ord.fill_eq hy ha.1, h.ord.z_eq ha]
  change s.door a * Signals.canvas _ _ _ ((s.chord y).x a) = _
  rcases (Signals.canvas_range s.roof j.t (s.highMark y a.1) ((s.chord y).x a)).1.eq_or_lt with e|e
  · rw [← e, mul_zero]
  · have q := lt_of_lt_of_eq zero_lt_one (Signals.light_one h.taper e).symm
    rw [h.door_one (lit_size (h.rise hy) h.taper ha q).2, one_mul]

lemma light_one (g : 0 < s.canvas j.t a) : s.light j.t a = 1 := by
  obtain ⟨y, hy, d⟩ := h.wavy_canvas g
  rw [h.canvas_eq hy d] at g
  rw [h.light_eq hy d, Signals.light_one h.taper g]

lemma lit : (s.coil j).Lit where
  pure := h.pure_shine
  wavy := h.wavy_light
  beam hl := by
    obtain ⟨y, hy, d⟩ := hl
    rw [h.crest hy d]
    exact h.ord.shine_eq hy d
  canvas ha := by
    obtain ⟨y, hy, d⟩ := ha
    rw [h.crest hy d.1, h.depth hy d]
    exact h.canvas_eq hy d
  light ha := by
    obtain ⟨y, hy, d⟩ := ha
    rw [h.crest hy d.1, h.depth hy d]
    exact h.light_eq hy d
  hinge hl := by rw [Coil.offset, h.switch hl]; rfl
  plus hl := by rw [Coil.offset, h.switch hl]; exact h.plus _
  minus hl := by rw [Coil.offset, h.switch hl]; exact h.minus _

/-! ## Switch and betweenness -/

lemma behind {t u} (d : u ∈ Signals.behind s.pat (s.sw l) t) :
    s.canvas j.t (l, t) ≤ s.canvas j.t (l, u) := by
  rcases lt_or_ge 0 (s.canvas j.t (l, t)) with g|g
  · obtain ⟨y, hy, a⟩ := h.wavy_canvas g
    have e := h.light_one g
    rw [h.light_eq hy a] at e
    rw [h.ord.sw_eq hy a.1] at d
    obtain ⟨b, k⟩ := ((h.rise hy).bridge a.1 (Signals.heights_of_light h.taper
      (lt_of_lt_of_eq zero_lt_one e.symm))).behind a d
    rw [h.canvas_eq hy a, h.canvas_eq hy b]
    exact Signals.canvas_mono h.taper k
  · exact g.trans (s.canvas_box _ _).1

lemma between (l) {u t v} (g : u ≤ t) (k : t ≤ v) :
    min (s.canvas j.t (l, u)) (s.canvas j.t (l, v)) ≤ s.canvas j.t (l, t) :=
  min_le_iff.mpr ((Signals.between h.ord.pattern _ g k).imp h.behind h.behind)

lemma at_switch (g : 0 < s.shine l) {u} (d : |u - s.sw l| ≤ 2 * s.H) :
    s.canvas j.t (l, u) = 1 := by
  obtain ⟨y, hy, a⟩ := h.pure_shine g
  rw [h.ord.shine_eq hy a] at g
  rw [h.ord.sw_eq hy a] at d
  obtain ⟨b, k⟩ := ((h.rise hy).bridge a (Signals.heights_of_beam g)).middle d
  rw [h.canvas_eq hy b]
  exact Signals.canvas_one h.taper g ((h.taper.cut _).trans k)

omit h [Jump] in
lemma hinge_eq (a : Coord K) : s.hinge a = Signals.rise (-s.H) s.H (a.2 - s.sw a.1) := rfl

omit [Jump] in
lemma hinge_gap : -s.H < s.H := neg_lt_self h.ord.pos_H

lemma toggle (g : 0 < s.shine l) :
    ∃ u v, s.canvas j.t (l, u) = 1 ∧ s.canvas j.t (l, v) = 1 ∧
      s.hinge (l, u) = 0 ∧ s.hinge (l, v) = 1 := by
  have p := h.ord.pos_H
  refine ⟨s.sw l + -s.H, s.sw l + s.H, h.at_switch g ?_, h.at_switch g ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_neg, abs_of_pos p]; linarith only [p]
  · rw [add_sub_cancel_left, abs_of_pos p]; linarith only [p]
  · simp only [hinge_eq, add_sub_cancel_left]; exact Signals.rise_zero h.hinge_gap le_rfl
  · simp only [hinge_eq, add_sub_cancel_left]; exact Signals.rise_one h.hinge_gap le_rfl

lemma slope_bound [ArcTheory] (lit : 0 < s.light j.t a) : |s.warp.slope a| ≤ 1 := by
  obtain ⟨y, hy, d⟩ := h.wavy_light lit
  rw [h.light_eq hy d] at lit
  have v : |a.2| ≤ 3 * s.ℓ := (lit_size (h.rise hy) h.taper d lit).2
  rw [(h.ord.calibration h.current.rich hy d).1, abs_div, abs_of_pos h.ord.pos_L,
    div_le_iff₀ h.ord.pos_L, one_mul]
  let k := (s.chord y).dτ (pivot y, 0)
  have u : k ∈ Icc 0.95 1.05 :=
    (h.ord.safe hy).dτ_bound ⟨show High _ (y - y) by rw [sub_self]; exact .zero, .zero⟩
  have uk : |k| ≤ 2 :=
    abs_le.mpr ⟨(by norm_num : (-2 : K) ≤ 0.95).trans u.1, u.2.trans (by norm_num)⟩
  have z : Price (s.fee + s.buffer) ((s.chord y).τ a - k * a.2) := (h.ord.safe hy).τ_short d
  calc
    _ ≤ |(s.chord y).τ a - k * a.2| + |k * a.2| := by
      simpa only [sub_add_cancel] using abs_add_le ((s.chord y).τ a - k * a.2) (k * a.2)
    _ ≤ s.ℓ + 2 * (3 * s.ℓ) := add_le_add
      (by zprice +sign [z, h.ord.fees, h.ord.price_ℓ, h.ord.pos_ℓ])
      (by rw [abs_mul]; exact mul_le_mul uk v (abs_nonneg _) (by norm_num))
    _ ≤ _ := by unfold L; linarith only [h.ord.pos_ℓ]

omit [Jump] in
lemma guard_plus (g : s.hinge a ≠ 1) : s.warp.plus (s.warp.bend a) = 1 := by
  rw [h.plus]
  rw [hinge_eq] at g
  exact Signals.fall_one (by linarith only [h.ord.pos_H]) (le_of_not_ge fun d =>
    g (Signals.rise_one h.hinge_gap d))

omit [Jump] in
lemma guard_minus (g : s.hinge a ≠ 0) : s.warp.minus (s.warp.bend a) = 1 := by
  rw [h.minus]
  rw [hinge_eq] at g
  exact Signals.rise_one (by linarith only [h.ord.pos_H]) (le_of_not_ge fun d =>
    g (Signals.rise_zero h.hinge_gap d))

lemma aperture [ArcTheory] {r : Stave.Gear} (hr : (s.coil j).Fits r) :
    (s.wng j).Aperture r where
  shine := s.shine_box
  canvas := s.canvas_box j.t
  hinge := s.hinge_box
  light := h.light_one
  extent b := by
    obtain ⟨_, _, d⟩ := h.wavy_light (bright_pos b)
    exact d.2.mono (show -r.b ≤ s.fee by price [h.twice hr.fee, h.ord.fees])
  slope b := abs_le.mp (h.slope_bound (bright_pos b))
  between := h.between
  switch := h.toggle
  mono _ := fun _ _ d => Signals.rise_mono h.hinge_gap (sub_le_sub_right d _)
  guard_plus _ _ := h.guard_plus
  guard_minus _ _ := h.guard_minus

/-! ## Light width in slope -/

omit [Jump] in
lemma z_price (hy : s.Center y) (d : s.Wavy y a) :
    Price 0 ((s.chord y).z s.pat y a) :=
  (((h.ord.safe hy).short d).2.div h.ord.pattern.length.low).mono (by rw [sub_self])

lemma depth_sec (hy : s.Center y) {b} (d : s.Wavy y a) (d' : s.Wavy y b)
    (e : a.1 = b.1) {p} (v : High (s.pat.fee + p) (b.2 - a.2)) :
    High (2 * s.pat.fee + p) ((s.chord y).x b - (s.chord y).x a) := by
  obtain ⟨i, k, hi, hk, f, g⟩ := (h.rise hy).secant d d' e
  unfold Chord.X at g
  rw [← sub_div, div_eq_iff h.ord.pattern.diam_pos.ne', f] at g
  rw [g]
  have r := h.rise hy
  zprice +sign [hi, hk, h.ord.pattern.buffer_pos, v, h.z_price hy d, h.z_price hy d',
    r.bend.1, r.bend.2, r.speed.1, r.speed.2, h.ord.pattern.diam, h.ord.pattern.length]

variable [ElemTheory]

lemma light_arc {p} {v : K → K} (g : j.t.Clear s.pat (2 * s.fee + p))
    (d : Visit (s.fee + p) v) :
    Arc (fun t => s.light j.t (l, v t)) := by
  have vt := d.mono (show s.fee ≤ _ by price [show 2 * s.fee ≤ 2 * s.fee + p from g.1])
  by_cases m : ∃ t ∈ delta, 0 < s.light j.t (l, v t)
  · obtain ⟨t, ht, lit⟩ := m
    obtain ⟨y, hy, w⟩ := h.wavy_light lit
    have p0 : Price s.fee (v 0) := by
      simpa only [sub_sub_cancel] using (show Price s.fee (v t) from w.2).sub (vt.high ht).price
    have ws u (hu : u ∈ delta) : s.Wavy y (l, v u) := by
      refine ⟨w.1, ?_⟩
      change Price s.fee (v u)
      simpa only [sub_add_cancel] using (vt.high hu).price.add p0
    have k := ((Visit.const l).pair vt).mono h.ord.pattern.broad_lt_fee.le
    have dep : Visit (2 * s.fee + p) (fun u => (s.chord y).x (l, v u)) :=
      ⟨((h.ord.safe hy).pos_rate.hol _ (h.ord.pattern.window (ws _ zero_mem_delta))
        k.arc (fun _ => k.high)).apply 2,
        fun hu => h.depth_sec hy (ws _ zero_mem_delta) (ws _ hu) rfl (d.high hu)⟩
    exact ((Arc.const (Signals.seat s.roof (s.highMark y l))).mul (dep.up (lower_gap g.2))).congr
      (fun _ hu => (h.light_eq hy (ws _ hu)).symm)
  · exact (Arc.const 0).congr (fun t ht => (s.light_box _ _).1.eq_or_lt.resolve_right
      (fun a => m ⟨t, ht, a⟩))

lemma cheap_light [ArcTheory] {w} (g : s.Clear j.t w) (l) :
    UniformZ (w - 2 * s.fee) (fun y => s.light j.t (l, s.warp.aff (l, y))) where
  lifts := lift_comp (h.light g).lifts (.pair (.const l)
    (lift_comp h.current.u_aff.lifts (.pair (.const l) .id)))
  hol := by
    intro _ v a d
    have hp : 0 ≤ w - 2 * s.fee := sub_nonneg.mpr (h.twice g)
    refine h.light_arc ?_ (h.current.v_aff (z := fun t => (l, v t)) hp (.const _) (.of_disc a d))
    rw [add_sub_cancel]
    exact ⟨h.twice g, g.2.mono (by price [h.ord.fees])⟩

end Prep
end Shop

/-! ## Preliminary coil structure

This structure is available before choosing inverse charts.
We'll use it also in our analysis for rotations of coils.
-/

section
variable (c : Coil)

structure Shell : Prop where
  pattern : c.toPattern.Valid
  thread : c.toThread.Good c.toPattern
  taper : c.taper.Good c.toPattern
  safe {y} : c.Center y → (c.chord y).Safe c.toPattern y c.k

  plain : c.wing.Plain
  q (l) : c.wing.q l = c.scale ^ 2 • calibrateQ c.ℓ
  p (l) : c.wing.p l = c.scale ^ 2 • calibrateP c.d.χ c.ℓ
  u (z l) : c.wing.u z l = c.scale ^ 2 * l 0

  labels {y l} : c.Center y → c.pure y l → c.Labels y l
  place {y a} : c.Center y → c.wavy y a → c.Placement y a
  lit : c.Lit
  signature {a} : c.Wavy a → c.Signature a
  coherent {y} : c.Center y → c.Coherent y

  light_range (a) : c.wing.chart.light a ∈ Icc 0 1
  canvas_range (a) : c.wing.canvas a ∈ Icc 0 1
  light_one {a} : 0 < c.wing.canvas a → c.wing.chart.light a = 1
  slope_aff (l t) : c.wing.warp.slope (l, c.wing.warp.aff (l, t)) = t
  aff_slope (l t) : c.wing.warp.aff (l, c.wing.warp.slope (l, t)) = t

end

variable {c : Coil} {y : K} {l : Launch K} {a : Coord K}

lemma shell_tuned (h : c.Tuned) : Shell c where
  light_range := h.chart_legal.light
  canvas_range := by
    obtain ⟨_, hr⟩ := h.gear_exists
    exact (h.legal hr (fun _ _ => rfl)).aperture.canvas
  light_one := h.canvas_implies_lit
  slope_aff := h.warp_legal.slope_aff
  aff_slope := h.warp_legal.aff_slope
  __ := h

lemma Shop.Prep.shell [ArcTheory] [Jump] {s : Shop K} {j : Case} (h : s.Prep j) :
    Shell (s.coil j) where
  pattern := h.ord.pattern
  thread := h.ord.thread
  taper := h.taper
  safe := h.ord.safe
  plain := s.plain j
  q _ := Eq.refl s.Q
  p _ := Eq.refl s.P
  u _ l := Eq.refl (s.u l)
  labels := h.labels
  place := h.place
  lit := h.lit
  signature := h.signature
  coherent := h.coherent
  light_range := s.light_box _
  canvas_range := s.canvas_box _
  light_one := h.light_one
  slope_aff := h.current.slope_aff
  aff_slope := h.current.aff_slope

namespace Shell
variable (h : Shell c)
include h

lemma regular : c.b.Regular c.cost := h.pattern.regular

lemma scale : Pos (10 * c.cost) c.scale := h.thread.scale
lemma nz : c.scale ≠ 0 := h.scale.pos.ne'

lemma band (hy : c.Center y) (d : c.wavy y a) : (c.chord y).pos a ∈ c.b.pocketBand :=
  h.pattern.band_region ((h.safe hy).region (h.pattern.window d))

lemma pos_eq (hy : c.Center y) (d : c.wavy y a) :
    c.wing.chart.pos a = land c.b c.rev ((c.chord y).pos a) := by
  rw [(h.place hy d).pos, Coil.cart, Coil.pocket, (h.place hy d).play]
  rfl

lemma depth_eq (hy : c.Center y) (d : c.wavy y a) : c.depth a = (c.chord y).x a :=
  congrFun (h.place hy d).play 2

lemma crest_eq (hy : c.Center y) (d : c.pure y l) :
    c.crest l = (c.chord y).H c.toPattern y l := by
  rw [Coil.crest, (h.labels hy d).crest]
  rfl

lemma rise [Jump] (hy : c.Center y) : (c.chord y).Rise c.toPattern y c.toThread :=
  Jump.chord _ h.pattern h.thread.k (h.thread.ribbon.pocket hy) (h.safe hy)

lemma short [Jump] (hy : c.Center y) (d : c.wavy y a) (lit : 0 < c.wing.chart.light a) :
    |(c.chord y).Y a - y| ≤ 3 * c.ℓ ∧ |a.2| ≤ 3 * c.ℓ := by
  rw [h.lit.light ⟨y, hy, d⟩, h.depth_eq hy d, h.crest_eq hy d.1] at lit
  exact lit_size (h.rise hy) h.taper d lit

lemma fees : 0 < c.cost ∧ 1e12 * c.cost ≤ c.buffer ∧ 1e13 * c.buffer ≤ c.fee :=
  ⟨h.pattern.cost_pos, h.pattern.buffer_ge,
    by price [h.pattern.room_ge, h.pattern.pitch_ge, h.pattern.fee_ge]⟩

omit h in
lemma fee {r} (hr : c.Fits r) : 2 * c.fee + 1e8 * c.buffer ≤ r.b :=
  (le_sub_iff_add_le.mp hr.fee.1)

lemma twice {r} (hr : c.Fits r) : 2 * c.fee ≤ r.b := by price [h.fees, fee hr]

end Shell

open Stave

lemma bright_shift {x y} (h : Bright x) (d : High 0 (y - x)) : Bright y := by
  obtain ⟨t, ht, e⟩ := h
  have p : 0 < K.real t := by simpa only [map_zero] using K.real_strictMono ht
  have v : -(K.real t / 2) ≤ y - x := by zprice +sign [d, p, ExactPrice.real ht.ne']
  refine ⟨t / 2, half_pos ht, ?_⟩
  rw [map_div₀, map_ofNat]
  linarith only [e, v]

lemma Shell.bright [ArcTheory] (h : Shell c) {p} (u : UniformZ p c.wing.chart.light)
    (ha : Bright (c.wing.chart.light a)) {b} (d : b ∈ disc p a) :
    Bright (c.wing.chart.light b) :=
  bright_shift ha (((u.hol a).high_sub_disc
    (fun _ _ => Price.one.of_le (h.light_range _).1 (h.light_range _).2)
    d mem_disc_self (mem_disc.mp d)).mono (by rw [zero_add, sub_self]))

lemma Shop.Prep.visible [ArcTheory] [ElemTheory] {s : Shop K} {j : Case}
    (h : s.Prep j) {r} (hr : (s.coil j).Fits r) :
    UniformZ r.b (s.chart j).light :=
  mono_u (h.light hr.fee) (by price [h.ord.fees])

/-! ## Pose on the bright aperture -/

open scoped Matrix
open Filter

/-- With the fallback convention in `difZ`, we can factor out
a constant rescaling without differentiability bookkeeping. -/
lemma dif_scale {A B : Type}
    [Add A] [SMul K A] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (f : A → B) {d : K} (hd : d ≠ 0) (x v) :
    difZ (fun a => d • f a) x v = d • difZ f x v := by
  by_cases h : ∃ b, HasDifZ f x v b
  · exact ((hasDifZ_of_exists h).const_smul d).difZ
  have e : ¬ ∃ b, HasDifZ (fun a => d • f a) x v b := by
    rintro ⟨b, hb⟩
    exact h ⟨d⁻¹ • b, by simpa only [inv_smul_smul₀ hd] using hb.const_smul d⁻¹⟩
  rw [difZ, difZ, dite_eq_right e, dite_eq_right h]

namespace Shell
variable (h : Shell c)
include h

lemma hit (z a) : c.wing.hit z a = c.wing.chart.pos a := by
  simp [Wing.hit, Wing.enter, h.plain.skew]

lemma jac (z a) : c.wing.jac z a = jac4 c.wing.chart.pos a := by
  ext i j
  simp only [Wing.jac, jac4, Matrix.of_apply]
  apply congrFun
  exact difZ_congr_line (.of_forall fun _ => h.hit _ _)

variable [ArcTheory]

lemma opt (z a i) : c.wing.opt z a i = if i = 0 then c.scale ^ 2 else 0 := by
  let k : (K × Coord K) →ₗ[K] K :=
    (LinearMap.proj 0).comp ((LinearMap.fst K (Launch K) K).comp (LinearMap.snd K K _))
  unfold Wing.opt
  rw [Shop.dif_lin (c.scale ^ 2 • k) (p := 0) (fun x _ => h.u x.1 x.2.1)]
  change c.scale ^ 2 * (if (0 : Fin 4) = i then 1 else 0) = _
  by_cases d : i = 0
  · simp [d]
  · simp [d, Ne.symm d]

variable (c) in
def gain (i : Fin 4) : K := if i = 0 then (c.scale ^ 2)⁻¹ else 1

lemma adapt_inv (z a) : (c.wing.adapt z a)⁻¹ = Matrix.diagonal (gain c) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.diagonal_mul, Matrix.one_apply, Wing.adapt, Matrix.of_apply, h.opt, gain]
  by_cases e : i = 0
  · subst i
    by_cases d : j = 0
    · simp [d, pow_ne_zero _ h.nz]
    · simp [d, Ne.symm d]
  · simp [e]

omit [ArcTheory] in
lemma germ_pos (hy : c.Center y) (d : c.wavy y a) :
    (fun z => land c.b c.rev ((c.chord y).pos z)) =ᶠ[nhdsZ a] c.wing.chart.pos :=
  Filter.mem_of_superset (disc_mem_nhdsZ (2 * c.fee)) fun _ e =>
    (h.pos_eq hy (wavy_disc h.pattern d e)).symm

lemma jac_comp (hy : c.Center y) (d : c.wavy y a) :
    jac4 c.wing.chart.pos a =
      T.Glide.jac (land c.b c.rev) ((c.chord y).pos a) * (c.chord y).jac a := by
  change _ = _ * jac4 (c.chord y).pos a
  rw [← jac4_comp ⟨_, (h.safe hy).pos_rate.hol _ (h.pattern.window d)⟩
    (holAt_land h.regular (h.band hy d) _)]
  ext i j
  simp only [jac4, Matrix.of_apply, difZ_congr (h.germ_pos hy d)]

lemma jac_price (hy : c.Center y) (d : c.wavy y a) :
    Price (-(2 * c.cost)) (jac4 c.wing.chart.pos a) := by
  rw [h.jac_comp hy d]
  zprice [jac_land_price h.regular (h.band hy d) c.rev, (h.safe hy).jac (h.pattern.window d)]

variable [PocketTheory]

lemma jac_det (det : ∀ {u}, u ∈ c.b.pocketBand → (c.b.gPocket u).det ≠ 0)
    (hy : c.Center y) (d : c.wavy y a) :
    Low (32 * c.cost) (jac4 c.wing.chart.pos a).det := by
  have b := h.band hy d
  obtain ⟨L, eq, k⟩ := jac_land_inverse h.regular b (det b) c.rev
  have v := h.pattern.window d
  let M := (c.chord y).readJac ((c.chord y).pos a) * L
  have m : Price (-(8 * c.cost)) M := by
    unfold M
    zprice [(h.safe hy).readJac ((h.safe hy).region v), k]
  have e : M.det * (jac4 c.wing.chart.pos a).det = 1 := by
    rw [← Matrix.det_mul, h.jac_comp hy d]
    unfold M
    rw [mul_assoc, ← mul_assoc L, eq, one_mul, (h.safe hy).inverse v, Matrix.det_one]
  have p := m.detZ
  norm_num at p
  zprice [e, p]

variable {g : K4 → Wing.M4}

lemma metric_eq (hy : c.Center y) (d : c.wavy y a)
    (hg : g (c.wing.chart.pos a) = c.model (c.wing.chart.pos a)) (z) :
    c.wing.metric g 0 z a =
      Matrix.diagonal (gain c) * (c.scale ^ 2 • (c.chord y).metric c.toPattern a) *
        Matrix.diagonal (gain c) := by
  simp only [Wing.metric, Wing.frame, h.hit, hg, Coil.model, clipMat_zero_floor,
    h.adapt_inv, h.jac, h.jac_comp hy d, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Chord.metric]
  rw [h.pos_eq hy d, div_pow, div_eq_mul_inv, land_pull h.regular (h.band hy d) c.rev, T.Glide.pull]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc]

lemma screen_eq (hy : c.Center y) (d : c.wavy y a)
    (hg : g (c.wing.chart.pos a) = c.model (c.wing.chart.pos a)) (z) :
    c.wing.screen g 0 z a = c.scale ^ 2 • (c.chord y).screen c.toPattern a := by
  have n i : gain c (Wing.ys i) = 1 := ite_eq_right (by fin_cases i <;> decide)
  ext i j
  rw [Wing.screen, h.metric_eq hy d hg, Matrix.submatrix_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, n, n, one_mul, mul_one]
  rfl

lemma screen_inv (hy : c.Center y) (d : c.wavy y a)
    (hg : g (c.wing.chart.pos a) = c.model (c.wing.chart.pos a)) (z) :
    (c.wing.screen g 0 z a)⁻¹ = (c.scale ^ 2)⁻¹ • ((c.chord y).screen c.toPattern a)⁻¹ := by
  rw [h.screen_eq hy d hg]
  have e : (c.scale ^ 2 • (1 : Wing.M2))⁻¹ = (c.scale ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, one_mul,
      inv_smul_smul₀ (pow_ne_zero _ h.nz)])
  conv_lhs => rw [← one_mul ((c.chord y).screen _ _), ← Matrix.smul_mul]
  rw [Matrix.mul_inv_rev, e, Matrix.mul_smul, mul_one]

lemma rosen (hy : c.Center y) (d : c.wavy y a)
    (hg : g (c.wing.chart.pos a) = c.model (c.wing.chart.pos a)) (z i) :
    c.wing.metric g 0 z a 3 i = if i = 0 then -1 else 0 := by
  rw [h.metric_eq hy d hg, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    (h.safe hy).rosen (h.pattern.window d), smul_eq_mul, show gain c 3 = 1 by rfl, one_mul, gain]
  split
  · rw [mul_neg_one, neg_mul, mul_inv_cancel₀ (pow_ne_zero _ h.nz)]
  · rw [mul_zero, zero_mul]

lemma w_der (hy : c.Center y) (d : c.wavy y a)
    (hg : g (c.wing.chart.pos a) = c.model (c.wing.chart.pos a)) (z) :
    difZ (c.wing.w z) a (0, 1) = (1 / 2 : K) • (c.wing.screen g 0 z a)⁻¹ := by
  have e : c.wing.w z =ᶠ[nhdsZ a] fun b => (c.scale ^ 2)⁻¹ • (c.chord y).w b :=
    Filter.mem_of_superset (disc_mem_nhdsZ _) fun _ v =>
      (h.place hy (wavy_disc h.pattern d v)).w z
  rw [difZ_congr e, dif_scale _ (inv_ne_zero (pow_ne_zero _ h.nz)),
    (h.safe hy).dif_w (h.pattern.window d), h.screen_inv hy d hg, smul_comm]

lemma ortho (hy : c.Center y) (d : c.wavy y a)
    (hg : g (c.wing.chart.pos a) = c.model (c.wing.chart.pos a)) (z) :
    (c.wing.pol z a)ᵀ * c.wing.screen g 0 z a * c.wing.pol z a = 1 := by
  rw [h.screen_eq hy d hg, (h.place hy d).pol, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul _ (c.scale ^ 2), smul_smul, sq, ← mul_assoc c.scale⁻¹ c.scale,
    inv_mul_cancel₀ h.nz, one_mul,
    Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ h.nz,
    (h.safe hy).ortho (h.pattern.window d)]

lemma pol_der (hy : c.Center y) (d : c.wavy y a)
    (hg : ∀ᶠ b in nhdsZ a, g (c.wing.chart.pos b) = c.model (c.wing.chart.pos b)) (z) :
    difZ (c.wing.pol z) a (0, 1) =
      let G := c.wing.screen g 0 z
      (-1 / 2 : K) • ((G a)⁻¹ * difZ G a (0, 1) * c.wing.pol z a) := by
  have e : c.wing.pol z =ᶠ[nhdsZ a] fun b => c.scale⁻¹ • (c.chord y).pol b :=
    Filter.mem_of_superset (disc_mem_nhdsZ _) fun _ v =>
      (h.place hy (wavy_disc h.pattern d v)).pol z
  have f : c.wing.screen g 0 z =ᶠ[nhdsZ a]
      fun b => c.scale ^ 2 • (c.chord y).screen c.toPattern b := by
    filter_upwards [disc_mem_nhdsZ (2 * c.fee), hg] with b v hb
    exact h.screen_eq hy (wavy_disc h.pattern d v) hb _
  dsimp only
  have g0 := of_eventually_nhdsZ hg
  rw [difZ_congr e, dif_scale _ (inv_ne_zero h.nz), (h.safe hy).dif_pol (h.pattern.window d),
    difZ_congr f, dif_scale _ (pow_ne_zero _ h.nz), h.screen_inv hy d g0,
    Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ (pow_ne_zero _ h.nz),
    (h.place hy d).pol, Matrix.mul_smul, smul_comm]

variable {r : Gear}

lemma pose_local (det : ∀ {u}, u ∈ c.b.pocketBand → (c.b.gPocket u).det ≠ 0)
    (hr : c.Fits r) (hy : c.Center y) (d : c.wavy y a)
    (hg : ∀ᶠ b in nhdsZ a, g (c.wing.chart.pos b) = c.model (c.wing.chart.pos b)) (z) :
    c.wing.Pose r g z a := by
  have e := of_eventually_nhdsZ hg
  have b := h.twice hr
  have w := h.pattern.window d
  refine {
    jac := by rw [h.jac]; exact (h.jac_price hy d).mono (by price [b, h.fees])
    jac_low := by rw [h.jac]; exact (h.jac_det det hy d).mono (by price [b, h.fees])
    jac_small := by rw [h.jac, h.jac, sub_self]; exact .zero
    opt := ?_
    opt_low := ?_
    opt_small := ?_
    rosen := h.rosen hy d e z
    screen := ?_
    screen_inv := ?_
    orthonormal := h.ortho hy d e z
    w_symm := by rw [(h.place hy d).w]; exact ((h.safe hy).w_symm w).smul _
    w := ?_
    w_small := by rw [h.plain.w, sub_self]; exact .zero
    dif_w := h.w_der hy d e z
    pol := ?_
    pol_small := by rw [h.plain.pol, sub_self]; exact .zero
    dif_pol := h.pol_der hy d hg z }
  · intro i
    rw [h.opt]
    split
    · zprice [h.scale.val, b, h.fees]
    · exact .zero
  · rw [h.opt, ite_eq_left rfl]
    zprice [pos_low h.scale, b, h.fees]
  · have e : c.wing.opt z a = c.wing.opt 0 a := by ext; rw [h.opt, h.opt]
    rw [e, sub_self]; exact .zero
  · rw [h.screen_eq hy d e]
    zprice [(h.safe hy).screen w, h.scale.val, hr.η, h.fees]
  · rw [h.screen_inv hy d e]
    zprice [(h.safe hy).screen_inv w, pos_low h.scale, hr.η, h.fees]
  · rw [(h.place hy d).w]
    zprice [(h.safe hy).w w, pos_low h.scale, b, h.fees]
  · rw [(h.place hy d).pol]
    zprice [(h.safe hy).pol w, pos_low h.scale, b, h.fees]

end Shell

namespace Shop.Prep
variable {s : Shop K} {j : Case} {r : Gear} {g : K4 → Wing.M4} (h : s.Prep j)
include h

lemma q_price (hr : (s.coil j).Fits r) : Price (-r.b) s.Q := by
  unfold Q calibrateQ
  zprice [h.ord.price_scale.val, h.ord.price_ℓ, h.twice hr.fee, h.ord.fees]

lemma p_price (hr : (s.coil j).Fits r) : Price (-r.b) s.P := by
  have m : Price 0 (!![-1, 0;0, 1] : Wing.M2) := by zprice []
  unfold P calibrateP
  zprice [m, h.ord.price_scale.val, h.ord.price_ℓ, h.ord.price_χ, h.twice hr.fee, h.ord.fees]

variable [Jump] [ArcTheory] [PocketTheory]

lemma trace_pos (hr : (s.coil j).Fits r) (hy : s.Center y) (d : s.Wavy y a)
    (hg : g ((s.chart j).pos a) = (s.coil j).model ((s.chart j).pos a)) :
    let t := Wing.pair ((s.coil j).wing.screen g 0 0 a)⁻¹ s.Q
    0 < t ∧ Low r.b t := by
  dsimp only
  rw [h.shell.screen_inv hy d hg]
  change 0 < Wing.pair ((s.scale ^ 2)⁻¹ • ((s.chord y).screen s.pat a)⁻¹) s.Q ∧
    Low _ (Wing.pair ((s.scale ^ 2)⁻¹ • ((s.chord y).screen s.pat a)⁻¹) s.Q)
  rw [h.ord.pair_q]
  have w := h.ord.pattern.window d
  have ht := (h.ord.safe hy).ht_bound w
  rw [(h.ord.safe hy).ht w] at ht
  zprice +sign [ht.1, h.ord.pos_L, h.ord.price_L, h.twice hr.fee, h.ord.fees]

lemma poses [ElemTheory] (hr : (s.coil j).Fits r) (chart : (s.chart j).Legal)
    (hg : ∀ x, Bright ((s.chart j).pad x) → g x = (s.coil j).model x)
    (ha : Bright ((s.chart j).light a)) :
    (∀ z, (s.wng j).Pose r g z a) ∧ (s.wng j).Calibration r g a := by
  have w := h.wavy_light (bright_pos ha)
  have sig := h.signature w
  obtain ⟨y, hy, d⟩ := w
  have e : ∀ᶠ b in nhdsZ a, g ((s.chart j).pos b) = (s.coil j).model ((s.chart j).pos b) := by
    filter_upwards [disc_mem_nhdsZ r.b] with b d
    have t : Bright ((s.chart j).light b) := h.shell.bright (h.visible hr) ha d
    exact hg _ (by rw [chart.pad_at (bright_pos t)]; exact t)
  have e0 := of_eventually_nhdsZ e
  have t := h.trace_pos hr hy d e0
  refine ⟨h.shell.pose_local h.ord.det hr hy d e, {
    q := h.q_price hr
    p := h.p_price hr
    q_symm := ?_
    p_symm := ?_
    q_pos := t.1
    q_low := t.2
    wq := sig.wq
    wp := sig.wp }⟩
  · change s.Q.IsSymm
    exact (Matrix.isSymm_one.smul _).smul _
  · have m : (!![-1, 0;0, 1] : Wing.M2).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    exact (m.smul _).smul _

end Shop.Prep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs
