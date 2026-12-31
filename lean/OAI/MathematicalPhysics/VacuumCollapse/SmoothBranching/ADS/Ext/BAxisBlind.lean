module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSlotBadge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Cutoffs for slot apertures

Elementary helpers on shading, fractions (including periods, confidence and
trimming), ramps, and the cutoff functions at slot apertures. Also matching
real procedures for rendering.

* `Bright x` means bounded from below by a strictly positive real.
* `ShadeLE x y` means $x ≤ y$ up to an infinitesimal.
* Centered fractions have a discontinuity, so for good functions one
  should blank out the edges (near $±1/2$). `trust` and `trim` are examples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open DSL Stave Ultra ZoomCalc

variable [Zoom]

namespace Stave

variable {x y : K} {r : ℝ}

theorem Bright.real (hr : 0 < r) : Bright (K.real r) := ⟨r, hr, le_rfl⟩

theorem Bright.pos (h : Bright x) : 0 < x := by
  obtain ⟨r, hr, hx⟩ := h
  exact ((map_zero K.real).symm.trans_lt (K.real_strictMono hr)).trans_le hx

theorem Bright.mono (h : Bright x) (hxy : x ≤ y) : Bright y := by
  obtain ⟨r, hr, hx⟩ := h
  exact ⟨r, hr, hx.trans hxy⟩

theorem Bright.low (h : Bright x) : Low 0 x := by
  obtain ⟨r, hr, hx⟩ := h
  apply (ExactPrice.real hr.ne').low.of_abs_le
  rw [abs_of_pos (Bright.real hr).pos]
  exact hx.trans (le_abs_self _)

theorem Bright.gt_high (h : Bright x) (g : High 0 y) : y < x :=
  (le_abs_self _).trans_lt ((g.abs_lt h.low).trans_eq (abs_of_pos h.pos))

theorem bright_one : Bright 1 := map_one K.real ▸ Bright.real one_pos

/-- For easy numeric margins, e.g., `.milli (by norm_num)`. -/
theorem Bright.milli (h : 1 / 1000 ≤ x) : Bright x :=
  (Bright.real (show 0 < 1 / 1000 by norm_num)).mono (by rwa [map_div₀, map_one, map_ofNat])

end Stave

namespace SlotAperture

namespace ShadeLE

variable {x y z w : K}

theorem of_le (h : x ≤ y) : ShadeLE x y :=
  fun g => g.pos.not_ge (sub_nonpos.mpr h)

theorem refl (x : K) : ShadeLE x x := of_le le_rfl

theorem of_high (h : High 0 (x - y)) : ShadeLE x y := fun g => g.low h

theorem lt (h : ShadeLE x y) (g : Bright (z - y)) : x < z :=
  lt_of_not_ge (fun h' => h (g.mono (sub_le_sub_right h' _)))

theorem gt (h : ShadeLE x y) (g : Bright (x - z)) : z < y :=
  lt_of_not_ge (fun h' => h (g.mono (sub_le_sub_left h' _)))

theorem sub_lt_real (h : ShadeLE x y) {r : ℝ} (hr : 0 < r) : x - y < K.real r :=
  lt_of_not_ge (fun h' => h ⟨r, hr, h'⟩)

theorem add (h : ShadeLE x y) (g : ShadeLE z w) : ShadeLE (x + z) (y + w) := by
  rintro ⟨r, hr, hle⟩
  have hadd := add_lt_add (h.sub_lt_real (half_pos hr)) (g.sub_lt_real (half_pos hr))
  rw [← map_add, add_halves, ← add_sub_add_comm] at hadd
  exact hadd.not_ge hle

theorem neg (h : ShadeLE x y) : ShadeLE (-y) (-x) := by
  rwa [ShadeLE, neg_sub_neg]

theorem sub (h : ShadeLE x y) (g : ShadeLE z w) : ShadeLE (x - w) (y - z) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem trans (h : ShadeLE x y) (g : ShadeLE y z) : ShadeLE x z := by
  have ha := h.add g
  rwa [ShadeLE, add_comm y z, add_sub_add_right_eq_sub] at ha

theorem trans_le (h : ShadeLE x y) (g : y ≤ z) : ShadeLE x z := h.trans (of_le g)

theorem of_high_left (h : ShadeLE x y) (g : High 0 (z - x)) : ShadeLE z y :=
  (of_high g).trans h

theorem of_high_right (h : ShadeLE x y) (g : High 0 (z - y)) : ShadeLE x z :=
  h.trans (of_high g.sub_symm)

theorem of_high_abs (h : ShadeLE |x| y) (g : High 0 (z - x)) : ShadeLE |z| y :=
  h.of_high_left (g.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _))

theorem bright (h : ShadeLE x y) (g : Bright x) : Bright y := by
  by_contra h'
  apply (h.trans (z := 0) (by rwa [ShadeLE, sub_zero]))
  rwa [sub_zero]

theorem pos (h : ShadeLE x y) (g : Bright x) : 0 < y := (h.bright g).pos

end ShadeLE

end SlotAperture

open SlotAperture

theorem Stave.Bright.congr {x y : K} (h : Bright x) (g : High 0 (y - x)) : Bright y :=
  (ShadeLE.of_high g.sub_symm).bright h

namespace SlotAperture

/-! ## Ramps and caps -/

variable {a b x y : K}

theorem ramp_mem (a b x : K) : ramp a b x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem price_ramp (a b x : K) : Price 0 (ramp a b x) := Price.smoothTransition _

theorem ramp_eq_zero (hab : a < b) (h : x ≤ a) : ramp a b x = 0 :=
  K.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le)

theorem ramp_eq_one (hab : a < b) (h : b ≤ x) : ramp a b x = 1 :=
  K.smoothTransition.one_of_one_le <|
    (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right h _)

theorem lt_of_ramp (h : ramp a b x ≠ 0) (hab : a < b) : a < x :=
  lt_of_not_ge (fun h' => h (ramp_eq_zero hab h'))

theorem mul_mem {x y : K} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    x * y ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem price_of_mem (h : x ∈ Set.Icc 0 1) : Price 0 x := Price.one.of_le h.1 h.2

theorem cap_mem (a b x : K) : cap a b x ∈ Set.Icc 0 1 :=
  mul_mem (ramp_mem ..) (ramp_mem ..)

theorem price_cap (a b x : K) : Price 0 (cap a b x) := price_of_mem (cap_mem ..)

theorem cap_eq_one (hab : a < b) (h : |x| ≤ a) : cap a b x = 1 := by
  rcases abs_le.mp h with ⟨h₁, h₂⟩
  rw [cap, ramp_eq_one (neg_lt_neg hab) (neg_le_neg h₂), ramp_eq_one (neg_lt_neg hab) h₁,
    one_mul]

theorem lt_of_cap (h : cap a b x ≠ 0) (hab : a < b) : |x| < b := by
  rcases mul_ne_zero_iff.mp h with ⟨h₁, h₂⟩
  exact abs_lt.mpr ⟨lt_of_ramp h₂ (neg_lt_neg hab), neg_lt_neg_iff.mp
    (lt_of_ramp h₁ (neg_lt_neg hab))⟩

theorem cap_eq_zero (hab : a < b) (h : b ≤ |x|) : cap a b x = 0 :=
  by_contra fun h' => h.not_gt (lt_of_cap h' hab)

/-! ## Centered fractions -/

theorem cfrac_mem (x : K) : cfrac x ∈ Set.Ico (-(1/2)) (1/2) := by
  rw [cfrac]
  constructor
  · linarith only [(x + 1/2).floor_le]
  · linarith only [(x + 1/2).lt_floor_add_one]

theorem abs_cfrac_le (x : K) : |cfrac x| ≤ 1/2 :=
  abs_le.mpr ⟨(cfrac_mem x).1, (cfrac_mem x).2.le⟩

theorem price_cfrac (x : K) : Price 0 (cfrac x) :=
  Price.one.of_abs_le ((abs_cfrac_le x).trans (by norm_num))

theorem int_sub_cfrac (x : K) : IntK (x - cfrac x) := by
  rw [cfrac, sub_sub_cancel]; exact IntK.floor _

theorem cfrac_eq (hy : y ∈ Set.Ico (-(1/2)) (1/2)) (h : IntK (x - y)) :
    cfrac x = y := by
  suffices (x + 1/2).floor = x - y by rw [cfrac, this, sub_sub_cancel]
  apply le_antisymm
  · apply le_of_not_gt
    intro h'
    linarith only [h.add_one_le (IntK.floor _) h', (x + 1/2).floor_le, hy.2]
  · exact h.le_floor_iff.mpr (by linarith only [hy.1])

theorem cfrac_eq' (hy : |y| < 1/2) (h : IntK (x - y)) : cfrac x = y :=
  cfrac_eq ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2⟩ h

theorem cfrac_int (h : IntK (x - y)) : cfrac x = cfrac y :=
  cfrac_eq (cfrac_mem y) (by
    simpa only [sub_add_sub_cancel] using h.add (int_sub_cfrac y))

theorem cfrac_move (h : |cfrac x + (y - x)| < 1/2) : cfrac y = cfrac x + (y - x) :=
  cfrac_eq' h (by rw [show y - (cfrac x + (y - x)) = x - cfrac x by abel]; exact int_sub_cfrac _)

theorem cfrac_close (h : Bright (1/2 - |cfrac x|)) (hd : High 0 (y - x)) :
    cfrac y = cfrac x + (y - x) := by
  apply cfrac_move
  exact (abs_add_le ..).trans_lt (lt_sub_iff_add_lt'.mp (h.gt_high hd.abs))

theorem trim_int (h : IntK (x - y)) : trim x = trim y := by rw [trim, cfrac_int h]; rfl

theorem trust_int (h : IntK (x - y)) : trust x = trust y := by rw [trust, cfrac_int h]; rfl

theorem trim_eq (h : |cfrac x| ≤ 0.46) : trim x = cfrac x := by
  rw [trim, cap_eq_one (by norm_num) h, mul_one]

theorem trust_eq_one (h : |cfrac x| ≤ 0.43) : trust x = 1 := cap_eq_one (by norm_num) h

theorem trust_lt (h : trust x ≠ 0) : |cfrac x| < 0.44 := lt_of_cap h (by norm_num)

theorem trim_of_trust (h : trust x ≠ 0) : trim x = cfrac x :=
  trim_eq ((trust_lt h).le.trans (by norm_num))

theorem price_trim (x : K) : Price 0 (trim x) :=
  ((price_cfrac x).mul (price_cap ..)).mono (by norm_num)

theorem trust_mem (x : K) : trust x ∈ Set.Icc 0 1 := cap_mem ..

theorem price_trust (x : K) : Price 0 (trust x) := price_cap ..

/-! ## Real cutoffs and rendering -/

def rampR (a b x : ℝ) : ℝ := Real.smoothTransition ((x-a)/(b-a))

def capR (a b x : ℝ) : ℝ := rampR (-b) (-a) (-x) * rampR (-b) (-a) x

def cfracR (x : ℝ) : ℝ := x - ⌊x + 1/2⌋

def trimR (x : ℝ) : ℝ := cfracR x * capR 0.46 0.47 (cfracR x)

def trustR (x : ℝ) : ℝ := capR 0.43 0.44 (cfracR x)

variable {u v t : Hy ℝ}

open OfScientific in
theorem reads_decimal {m : ℕ} {s : Bool} {e : ℕ} :
    Reads (ofScientific m s e : K) (ofScientific m s e) := by
  have h := Reads.real (ofScientific m s e : ℚ)
  rw [map_ratCast] at h
  simpa only [Rat.cast_ofScientific] using h

theorem reads_ramp (ha : Reads a u) (hb : Reads b v) (hx : Reads x t) (hab : a < b) :
    Reads (ramp a b x) (rampR u v t) :=
  ((hx.sub ha).div (hb.sub ha) (sub_pos.mpr hab).ne').smoothTransition

theorem reads_cap (ha : Reads a u) (hb : Reads b v) (hx : Reads x t) (hab : a < b) :
    Reads (cap a b x) (capR u v t) :=
  (reads_ramp hb.neg ha.neg hx.neg (neg_lt_neg hab)).mul
    (reads_ramp hb.neg ha.neg hx (neg_lt_neg hab))

omit [Zoom] in
theorem abs_cfracR_le (t : ℝ) : |cfracR t| ≤ 1/2 := by
  rw [cfracR, abs_le]
  constructor
  · linarith only [Int.floor_le (t + 1/2)]
  · linarith only [Int.lt_floor_add_one (t + 1/2)]

/-- Reading centered fractions up to ambiguity at the edges. -/
theorem reads_cfrac_aux (hx : Reads x t) :
    Reads (cfrac x) (cfracR t) ∨
    (cfrac x = -(1/2) ∧ Reads (1/2 : K) (cfracR t)) := by
  have hm : Moderate (cfracR t) := by
    apply moderate_iff.mpr
    refine ⟨0, .of_forall ?_⟩
    exact (abs_cfracR_le _).trans (by norm_num [stepR])
  obtain ⟨y, hy⟩ := hm.exists_value
  have hi : IntK (x - y) := ⟨⌊t + 1/2⌋, by simpa only [cfracR, sub_sub_cancel] using hx.sub hy⟩
  have hmem : - (1/2) ≤ y ∧ y ≤ 1/2 := abs_le.mp <| hy.abs.le
    (Reads.one.div (.ofNat 2) (by norm_num)) (.of_forall (abs_cfracR_le _))
  rcases hmem.2.lt_or_eq with h|rfl
  · exact Or.inl (cfrac_eq ⟨hmem.1, h⟩ hi ▸ hy)
  · right
    refine ⟨cfrac_eq ⟨le_rfl, by norm_num⟩ ?_, hy⟩
    rw [show x - -(1/2) = x - 1/2 + 1 by ring]
    exact hi.add .one

theorem reads_cfrac (hx : Reads x t) (h : -(1/2) < cfrac x) :
    Reads (cfrac x) (cfracR t) :=
  (reads_cfrac_aux hx).resolve_right (fun e => h.ne' e.1)

theorem reads_comp_cfrac {B R : Type} [Reps B R] (hx : Reads x t)
    (f : K → B) (g : Hy (ℝ → R)) (hf : Models f g)
    (h : f (-(1/2)) = f (1/2)) :
    Reads (f (cfrac x)) (g (cfracR t)) := by
  rcases reads_cfrac_aux hx with h'|⟨hx', h'⟩
  · exact hf trivial h'
  · rw [hx', h]
    exact hf trivial h'

private theorem trim_edge {x : K} (hx : 0.47 ≤ |x|) :
    x * cap 0.46 0.47 x = 0 := by rw [cap_eq_zero (by norm_num) hx, mul_zero]

private theorem trust_edge {x : K} (hx : 0.44 ≤ |x|) :
    cap 0.43 0.44 x = 0 := cap_eq_zero (by norm_num) hx

theorem reads_trim (hx : Reads x t) : Reads (trim x) (trimR t) :=
  reads_comp_cfrac hx (fun y => y * cap 0.46 0.47 y) (fun y => y * capR 0.46 0.47 y)
    (fun _ _ _ hy => hy.mul (reads_cap reads_decimal reads_decimal hy (by norm_num)))
    ((trim_edge (by norm_num)).trans (trim_edge (by norm_num)).symm)

theorem reads_trust (hx : Reads x t) : Reads (trust x) (trustR t) :=
  reads_comp_cfrac hx (cap 0.43 0.44) (capR 0.43 0.44)
    (fun _ _ _ hy => reads_cap reads_decimal reads_decimal hy (by norm_num))
    ((trust_edge (by norm_num)).trans (trust_edge (by norm_num)).symm)

/-! ## Regularity -/

theorem lifts_comp_cfrac {B R : Type} [Reps B R] {f : K → B}
    (hf : Lifts f) (h : f (-(1/2)) = f (1/2)) :
    Lifts (fun x => f (cfrac x)) := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨fun x => g (cfracR x), fun _ _ _ hx => reads_comp_cfrac hx f g hg h⟩

/-- Periodicize from the fundamental interval (vanishing near its edges). -/
theorem uniform_comp_cfrac {B R : Type} [Zero B] [Reps B R] [Arcs B]
    {w : ℝ} (hw : 0 ≤ w) {f : K → B} (hf : UniformZ w f)
    (h : ∀ x, f x ≠ 0 → Bright (1/2 - |x|)) :
    UniformZ w (fun x => f (cfrac x)) where
  lifts := by
    have hl : f (-(1/2)) = 0 := by
      by_contra hn
      have := (h _ hn).pos
      norm_num at this
    have hr : f (1/2) = 0 := by
      by_contra hn
      have := (h _ hn).pos
      norm_num at this
    exact lifts_comp_cfrac hf.lifts (hl.trans hr.symm)
  hol x := by
    by_cases hx : ∃ y ∈ disc w x, f (cfrac y) ≠ 0
    · obtain ⟨y, hy, hy'⟩ := hx
      rw [← disc_eq hy]
      have hg : Hol (fun z => cfrac y + (z - y)) (disc w y) :=
        (Hol.const _).add (Hol.id.sub (Hol.const _))
      have hd : Set.MapsTo (fun z => cfrac y + (z - y)) (disc w y) (disc w (cfrac y)) := by
        intro z hz
        rw [mem_disc, add_sub_cancel_left]
        exact hz
      exact ((hf.hol _).comp hg hd).congr fun z hz =>
        congrArg f (cfrac_close (h _ hy') ((mem_disc.mp hz).mono hw)).symm
    · exact (Hol.const 0).congr fun z hz => (by_contra fun hn => hx ⟨z, hz, hn⟩).symm

variable [ElemTheory]

theorem uniform_ramp {w : ℝ} (h : Low w (b - a)) : UniformZ w (ramp a b) where
  lifts := by
    unfold ramp
    simp only [div_eq_mul_inv]
    exact ((LiftsOn.id.sub (LiftsOn.const _)).mul (LiftsOn.const _)).smoothTransition
  hol x := by
    unfold ramp
    refine (hol_smoothTransition ((x - a) / (b - a))).comp ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (Hol.id.sub (Hol.const _)).mul (Hol.const _)
    · intro y hy
      rw [mem_disc, ← sub_div, sub_sub_sub_cancel_right]
      exact ((mem_disc.mp hy).div h).mono (by rw [sub_self])

theorem uniform_cap {w : ℝ} (h : Low w (b - a)) : UniformZ w (cap a b) := by
  have hr : UniformZ w (ramp (-b) (-a)) := uniform_ramp (by rwa [neg_sub_neg])
  unfold cap
  constructor
  · exact (hr.lifts.comp LiftsOn.id.neg (fun _ _ => trivial)).mul hr.lifts
  intro x
  have hd : Set.MapsTo (fun y => -y) (disc w x) (disc w (-x)) := by
    intro y hy
    rw [mem_disc, neg_sub_neg]
    exact (mem_disc.mp hy).sub_symm
  exact ((hr.hol _).comp Hol.id.neg hd).mul (hr.hol x)

theorem uniform_trim : UniformZ 0 trim := by
  have hc : UniformZ 0 (cap 0.46 0.47) := uniform_cap (Bright.milli (by norm_num)).low
  refine uniform_comp_cfrac le_rfl (f := fun y => y * cap 0.46 0.47 y)
    ⟨LiftsOn.id.mul hc.lifts, fun y => Hol.id.mul (hc.hol y)⟩ ?_
  intro y hy
  have h := lt_of_cap (mul_ne_zero_iff.mp hy).2 (by norm_num)
  exact Bright.milli (by linarith only [h])

theorem uniform_trust : UniformZ 0 trust := by
  have hc : UniformZ 0 (cap 0.43 0.44) := uniform_cap (Bright.milli (by norm_num)).low
  refine uniform_comp_cfrac le_rfl hc ?_
  intro y hy
  have h := lt_of_cap hy (by norm_num)
  exact Bright.milli (by linarith only [h])

end SlotAperture

/-! ## Aperture signals -/

namespace Wing

variable (w : Wing K) (a : Coord K)

theorem fringe_mem : w.fringe a ∈ Set.Icc 0 1 := ramp_mem ..

theorem lining_mem : w.lining a ∈ Set.Icc 0 1 := ramp_mem ..

theorem price_fringe : Price 0 (w.fringe a) := price_ramp ..

theorem price_lining : Price 0 (w.lining a) := price_ramp ..

variable {w a}

theorem canvas_of_fringe (h : w.fringe a ≠ 0) : 0.2 < w.canvas a :=
  lt_of_ramp h (by norm_num)

theorem canvas_of_lining (h : w.lining a ≠ 0) : 0.10 < w.canvas a :=
  lt_of_ramp h (by norm_num)

theorem fringe_eq_one (h : 0.3 ≤ w.canvas a) : w.fringe a = 1 :=
  ramp_eq_one (by norm_num) h

end Wing

namespace Stave

/-- Combined signal, covering the face. -/
def gate (s : Stave K) (e : Bool) (z : K) (a : Coord K) : K :=
  s.shutter e z a.1 * (s.wing e).lining a

variable (s : Stave K) (e : Bool) (z : K) (a : Coord K) (l : Launch K)

theorem shutter_mem : s.shutter e z l ∈ Set.Icc 0 1 := mul_mem (ramp_mem ..) (cap_mem ..)

theorem glow_mem : s.glow e z l ∈ Set.Icc 0 1 := mul_mem (ramp_mem ..) (cap_mem ..)

theorem taper_mem : s.taper e z a ∈ Set.Icc 0 1 :=
  mul_mem (shutter_mem ..) (Wing.fringe_mem ..)

theorem gate_mem : s.gate e z a ∈ Set.Icc 0 1 :=
  mul_mem (shutter_mem ..) (Wing.lining_mem ..)

theorem price_shutter : Price 0 (s.shutter e z l) := price_of_mem (shutter_mem ..)

theorem price_glow : Price 0 (s.glow e z l) := price_of_mem (glow_mem ..)

theorem price_taper : Price 0 (s.taper e z a) := price_of_mem (taper_mem ..)

theorem price_gate : Price 0 (s.gate e z a) := price_of_mem (gate_mem ..)

theorem offset_int {x y : K} (h : IntK (x - y)) : s.offset x = s.offset y := by
  have hi : IntK (x - s.port / 2 - (y - s.port / 2)) := by
    rwa [sub_sub_sub_cancel_right]
  rw [offset, offset, cfrac_int hi]

variable {s e z a l}

theorem shine_of_shutter (h : s.shutter e z l ≠ 0) : 0.6 < (s.wing e).shine l :=
  lt_of_ramp (mul_ne_zero_iff.mp h).1 (by norm_num)

theorem offset_of_shutter (h : s.shutter e z l ≠ 0) : |s.offset z| < 0.30 :=
  lt_of_cap (mul_ne_zero_iff.mp h).2 (by norm_num)

theorem shine_of_glow (h : s.glow e z l ≠ 0) : 0.8 < (s.wing e).shine l :=
  lt_of_ramp (mul_ne_zero_iff.mp h).1 (by norm_num)

theorem offset_of_glow (h : s.glow e z l ≠ 0) : |s.offset z| < 0.15 :=
  lt_of_cap (mul_ne_zero_iff.mp h).2 (by norm_num)

theorem open_of_glow (h : s.glow e z l ≠ 0) : s.Open e z l :=
  ⟨ShadeLE.of_le (le_trans (by norm_num) (shine_of_glow h).le),
    ShadeLE.of_le ((offset_of_glow h).le.trans (by norm_num))⟩

theorem glow_eq_one (h : 0.9 ≤ (s.wing e).shine l) (ho : |s.offset z| ≤ 0.10) :
    s.glow e z l = 1 := by
  rw [glow, ramp_eq_one (by norm_num) h, cap_eq_one (by norm_num) ho, one_mul]

theorem Open.shine_pos (h : s.Open e z l) : 0 < (s.wing e).shine l :=
  h.shine.pos (.milli (by norm_num))

theorem Open.shutter_one (h : s.Open e z l) : s.shutter e z l = 1 := by
  have hs : 0.7 ≤ (s.wing e).shine l := (h.shine.gt (.milli (by norm_num))).le
  have ho : |s.offset z| ≤ 0.25 := (h.offset.lt (.milli (by norm_num))).le
  rw [shutter, ramp_eq_one (by norm_num) hs, cap_eq_one (by norm_num) ho, one_mul]

theorem Open.fringe (h : s.Open e z a.1) (hf : (s.wing e).fringe a ≠ 0) : s.Face e z a :=
  ⟨h, ShadeLE.of_le (Wing.canvas_of_fringe hf).le⟩

theorem Open.taper_eq (h : s.Open e z a.1) : s.taper e z a = (s.wing e).fringe a := by
  rw [taper, h.shutter_one, one_mul]

theorem Face.canvas_pos (h : s.Face e z a) : 0 < (s.wing e).canvas a :=
  h.canvas.pos (.milli (by norm_num))

theorem Face.lining_one (h : s.Face e z a) : (s.wing e).lining a = 1 :=
  ramp_eq_one (by norm_num) (h.canvas.gt (.milli (by norm_num))).le

theorem Face.gate_one (h : s.Face e z a) : s.gate e z a = 1 := by
  rw [gate, h.toOpen.shutter_one, h.lining_one, one_mul]

theorem gate_of_taper (h : s.taper e z a ≠ 0) : s.gate e z a ≠ 0 := by
  obtain ⟨hs, hf⟩ := mul_ne_zero_iff.mp h
  have h₁ : (s.wing e).lining a = 1 :=
    ramp_eq_one (by norm_num) (le_trans (by norm_num) (Wing.canvas_of_fringe hf).le)
  rwa [gate, h₁, mul_one]

theorem Face.canvas_of_safe (h : s.Face e z a) (ha : ¬ (s.wing e).Danger a) :
    0.40 < (s.wing e).canvas a :=
  lt_of_not_ge fun hn => ha
    ⟨(h.shine.gt (.milli (by norm_num))).le, (h.canvas.gt (.milli (by norm_num))).le, hn⟩

theorem Face.fringe_one (h : s.Face e z a) (ha : ¬ (s.wing e).Danger a) :
    (s.wing e).fringe a = 1 :=
  Wing.fringe_eq_one (le_trans (by norm_num) (h.canvas_of_safe ha).le)

theorem Face.taper_one (h : s.Face e z a) (ha : ¬ (s.wing e).Danger a) :
    s.taper e z a = 1 :=
  h.toOpen.taper_eq.trans (h.fringe_one ha)

end Stave

/-! ## Rendering aperture signals -/

namespace Wing

def fringeR (w : Wing ℝ) (a : Coord ℝ) : ℝ := rampR 0.2 0.3 (w.canvas a)

def liningR (w : Wing ℝ) (a : Coord ℝ) : ℝ := rampR 0.10 0.18 (w.canvas a)

variable {w : Wing K} {v : Hy (Wing ℝ)} {a : Coord K} {b : Hy (Coord ℝ)}

theorem Renders.fringe (hw : w.Renders v) (ha : Reads a b) : Reads (w.fringe a) (v.fringeR b) :=
  reads_ramp reads_decimal reads_decimal (hw.canvas trivial ha) (by norm_num)

theorem Renders.lining (hw : w.Renders v) (ha : Reads a b) : Reads (w.lining a) (v.liningR b) :=
  reads_ramp reads_decimal reads_decimal (hw.canvas trivial ha) (by norm_num)

end Wing

theorem SlotAperture.cap_neg (a b x : K) : cap a b (-x) = cap a b x := by
  rw [cap, cap, neg_neg, mul_comm]

namespace Stave

def offsetR (s : Stave ℝ) (z : ℝ) : ℝ :=
  if s.tiled then cfracR (z - s.port / 2) / s.port else 0

def shutterR (s : Stave ℝ) (e : Bool) (z : ℝ) (l : Launch ℝ) : ℝ :=
  rampR 0.6 0.7 ((s.wing e).shine l) * capR 0.25 0.30 (s.offsetR z)

def taperR (s : Stave ℝ) (e : Bool) (z : ℝ) (a : Coord ℝ) : ℝ :=
  s.shutterR e z a.1 * (s.wing e).fringeR a

def glowR (s : Stave ℝ) (e : Bool) (z : ℝ) (l : Launch ℝ) : ℝ :=
  rampR 0.8 0.9 ((s.wing e).shine l) * capR 0.10 0.15 (s.offsetR z)

def gateR (s : Stave ℝ) (e : Bool) (z : ℝ) (a : Coord ℝ) : ℝ :=
  s.shutterR e z a.1 * (s.wing e).liningR a

namespace Renders

variable {s : Stave K} {t : Hy (Stave ℝ)} (hs : s.Renders t)
    (hp : s.port ≠ 0) (e : Bool) {z : K} {x : Hy ℝ}
    {l : Launch K} {y : Hy (Launch ℝ)} {a : Coord K} {u : Hy (Coord ℝ)}
include hs hp

theorem cap_offset {b c : K} {v w : Hy ℝ}
    (hb : Reads b v) (hc : Reads c w) (hz : Reads z x) (hbc : b < c) :
    Reads (cap b c (s.offset z)) (capR v w (t.offsetR x)) := by
  have h : Ev (t.tiled = s.tiled) := hs.tiled
  unfold offset offsetR
  split
  · rename_i htile
    have hx := hz.sub (hs.port.div (.ofNat 2) (by norm_num))
    have hr := reads_comp_cfrac hx (fun a => cap b c (a / s.port))
      (fun a => capR v w (a / t.port))
      (fun _ _ _ ha => reads_cap hb hc (ha.div hs.port hp) hbc)
      (by rw [neg_div, cap_neg])
    exact hr.congr (h.mono fun he => by rw [he, ite_eq_left htile])
  · rename_i htile
    exact (reads_cap hb hc .zero hbc).congr (h.mono fun he => by rw [he, ite_eq_right htile])

theorem shutter (hz : Reads z x) (hl : Reads l y) :
    Reads (s.shutter e z l) (t.shutterR e x y) :=
  (reads_ramp reads_decimal reads_decimal ((hs.wing e).shine trivial hl) (by norm_num)).mul
    (hs.cap_offset hp reads_decimal reads_decimal hz (by norm_num))

theorem glow (hz : Reads z x) (hl : Reads l y) :
    Reads (s.glow e z l) (t.glowR e x y) :=
  (reads_ramp reads_decimal reads_decimal ((hs.wing e).shine trivial hl) (by norm_num)).mul
    (hs.cap_offset hp reads_decimal reads_decimal hz (by norm_num))

theorem taper (hz : Reads z x) (ha : Reads a u) :
    Reads (s.taper e z a) (t.taperR e x u) :=
  (hs.shutter hp e hz ha.fst).mul ((hs.wing e).fringe ha)

theorem gate (hz : Reads z x) (ha : Reads a u) :
    Reads (s.gate e z a) (t.gateR e x u) :=
  (hs.shutter hp e hz ha.fst).mul ((hs.wing e).lining ha)

end Renders
end Stave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
