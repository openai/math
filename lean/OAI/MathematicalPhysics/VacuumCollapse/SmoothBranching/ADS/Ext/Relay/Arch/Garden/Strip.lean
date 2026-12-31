module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Green
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Arch lighting recipe

Here begins the provider of `Arch.GreenTheory`. This file sets up
the formulas of the pen (including what to use over the reals).
Recall three copies of the arch, a beam for each side in each copy,
and launch coordinates (three launch labels, one time). Our
construction lights each through two colors. See ADS rgeo, strips.

Little bands in label space are *additive*, much smaller than the
beam's aperture scale. Normalizing by their spacing, we use a
periodic set of bumps in two colors.

We can decorate each center by a constant (later, a tuned tile
coefficient).
Even though the choice of center by rounding isn't continuous, only
the tapered decoration matters; around a change the taper is
identically zero. So:

* holomorphicity at uniform width (even with unbounded decorations);
* simple rendering (we can round when rendering, with no corner
  cases even in a tie).

We parameterize formulas over either field by a simple kit.
After formulas and resource checks, we verify the band and periods
(see “Snapping the tile coefficients”). We also put on file some
global properties for building the stave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve KArith RealArith
open Ultra ZoomCalc Set
open scoped ZoomCalc.Fast

structure Pen (A : Type) where
  ramp : A → A
  floor : A → A

def penR : Pen ℝ where
  ramp := Real.smoothTransition
  floor x := ⌊x⌋

def pen [Zoom] : Pen K where
  ramp := K.smoothTransition
  floor := K.floor

section
variable {A : Type} [Field A]

def tint : Bool → A
| false => 0
| true => 0.5

namespace Pen
variable (p : Pen A)

def bump (r t : A) : A :=
  p.ramp (1000*(r+t)) * p.ramp (1000*(r-t))

/-- Band center by rounding. -/
def bud (c : Bool) (y : A) : A :=
  p.floor (y - tint c + 0.5) + tint c

/-- Taper of radius `r` (up to .4). -/
def shade (c : Bool) (r y : A) : A :=
  p.bump r (y - p.bud c y)

/-- Decoration by a value per center, tapered. -/
def mark (c : Bool) (r : A) (u : A → A) (y : A) : A :=
  p.shade c r y * u (p.bud c y)

end Pen
end

section
variable [Zoom]

/-! ## Clearing the padding -/

def Bud (c : Bool) (x : K) : Prop := IntK (x - tint c)

variable {c : Bool} {x x' r y t : K}

theorem bud_ok (c : Bool) (y : K) : Bud c (pen.bud c y) := by
  unfold Bud Pen.bud
  rw [add_sub_cancel_right]
  exact IntK.floor _

theorem bud_gap (c : Bool) (y : K) : |y - pen.bud c y| ≤ 0.5 := by
  change |y - (K.floor (y - tint c + 0.5) + tint c)| ≤ _
  exact abs_le.mpr ⟨by karith [K.floor_le (y - tint c + 0.5)],
    by karith [K.lt_floor_add_one (y - tint c + 0.5)]⟩

theorem Bud.unique (hx : Bud c x) (hx' : Bud c x') (h : |x - x'| < 1) :
    x = x' := by
  rcases lt_trichotomy x x' with l | e | g
  · karith [IntK.add_one_le hx hx' (sub_lt_sub_right l _), abs_lt.mp h]
  · exact e
  · karith [IntK.add_one_le hx' hx (sub_lt_sub_right g _), abs_lt.mp h]

/-- Two colors cover. -/
theorem exists_bud (y : K) : ∃ c x, Bud c x ∧ |y - x| ≤ 0.25 := by
  obtain ⟨x,hx,h,h'⟩ := IntK.exists_floor (y + 0.25)
  rcases le_total (y - x) 0.25 with l | g
  · refine ⟨false, x, ?_, abs_le.mpr ⟨by karith [h], l⟩⟩
    change IntK (x - 0)
    rwa [sub_zero]
  · refine ⟨true, x+0.5, ?_, abs_le.mpr ⟨by karith [g], by karith [h']⟩⟩
    change IntK (x + 0.5 - 0.5)
    rwa [add_sub_cancel_right]

theorem ramp_unit (t : K) : pen.ramp t ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg t, K.smoothTransition.le_one t⟩

theorem ramp_cut {t : K} (h : pen.ramp t ≠ 0) : 0 < t :=
  lt_of_not_ge fun ht => h (K.smoothTransition.zero_of_nonpos ht)

theorem ramp_one (h : 1 ≤ t) : pen.ramp t = 1 :=
  K.smoothTransition.one_of_one_le h

theorem mul_unit {a b : K} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1,
    (mul_le_mul_of_nonneg_left hb.2 ha.1).trans ((mul_one a).le.trans ha.2)⟩

theorem bump_cut (h : pen.bump r t ≠ 0) : |t| < r :=
  abs_lt.mpr ⟨by karith [ramp_cut (left_ne_zero_of_mul h)],
    by karith [ramp_cut (right_ne_zero_of_mul h)]⟩

theorem bump_one (h : |t| ≤ r - 0.001) : pen.bump r t = 1 := by
  unfold Pen.bump
  rw [ramp_one, ramp_one, mul_one] <;> karith [abs_le.mp h]

theorem shade_unit (c : Bool) (r y : K) : pen.shade c r y ∈ Icc 0 1 :=
  mul_unit (ramp_unit _) (ramp_unit _)

theorem shade_cut (h : pen.shade c r y ≠ 0) :
    |y - pen.bud c y| < r :=
  bump_cut h

theorem Bud.unique_near (hx : Bud c x) (hx' : Bud c x')
    (h : |y - x| ≤ 0.4) (h' : |y - x'| ≤ 0.55) : x = x' := by
  apply hx.unique hx'
  karith [abs_sub_le x y x', abs_sub_comm x y, h, h']

theorem Bud.unique_round (hx : Bud c x) (h : |y - x| ≤ 0.4) :
    x = pen.bud c y :=
  hx.unique_near (bud_ok c y) h ((bud_gap c y).trans (by karith))

theorem shade_one (hx : Bud c x) (hr : r ≤ 0.4)
    (h : |y - x| ≤ r - 0.001) : pen.shade c r y = 1 := by
  unfold Pen.shade
  rw [← hx.unique_round (h.trans (by karith [hr]))]
  exact bump_one h

theorem shade_eq (hx : Bud c x) (hr : r ≤ 0.4) (h : |y - x| ≤ 0.55) :
    pen.shade c r y = pen.bump r (y - x) := by
  by_cases e : x = pen.bud c y
  · rw [e]; exact rfl
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  · by_contra n
    exact e ((bud_ok c y).unique_near hx ((shade_cut n).le.trans hr) h).symm
  · by_contra n
    exact e (hx.unique_round ((bump_cut n).le.trans hr))

theorem mark_eq (hx : Bud c x) (hr : r ≤ 0.4) (h : |y - x| ≤ 0.55)
    (u : K → K) : pen.mark c r u y = pen.shade c r y * u x := by
  unfold Pen.mark
  by_cases n : pen.shade c r y = 0
  · rw [n, zero_mul, zero_mul]
  · rw [(bud_ok c y).unique_near hx ((shade_cut n).le.trans hr) h]

/-! ## Analytic width -/

theorem bud_near {y' : K} (c : Bool) (h : y' ∈ disc 0 y) :
    |y' - pen.bud c y| ≤ 0.55 := by
  have hh : High (0+0) (|y' - y| * 20) := (mem_disc.mp h).abs.mul_price (Price.ofNat 20)
  rw [add_zero] at hh
  karith [abs_lt.mp hh.abs_lt_mon, mon_zero, bud_gap c y,
    abs_sub_le y' y (pen.bud c y)]

section
variable [ElemTheory]

theorem hol_bump (r y m : K) :
    Hol (fun z => pen.bump r (z-m)) (disc 0 y) := by
  have h (x : K) : Hol pen.ramp (disc 0 x) := hol_smoothTransition x
  refine Hol.mul ((h (1000*(r+(y-m)))).comp
    ((Hol.const 1000).mul ((Hol.const r).add (Hol.id.sub (.const m)))) ?_)
    ((h (1000*(r-(y-m)))).comp
      ((Hol.const 1000).mul ((Hol.const r).sub (Hol.id.sub (.const m)))) ?_)
  · intro z hz
    rw [mem_disc, ← mul_sub, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
    exact ((Price.ofNat 1000).mul_high (mem_disc.mp hz)).mono (add_zero _).ge
  · intro z hz
    rw [mem_disc, ← mul_sub, sub_sub_sub_cancel_left, sub_sub_sub_cancel_right]
    exact ((Price.ofNat 1000).mul_high (mem_disc.mp hz).sub_symm).mono (add_zero _).ge

theorem fair_shade (hr : r ≤ 0.4) (c : Bool) (y : K) :
    FairZ 0 y (pen.shade c r) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · exact (hol_bump r y (pen.bud c y)).congr fun _ hz =>
      (shade_eq (bud_ok _ _) hr (bud_near c hz)).symm
  · intro z _
    rw [neg_zero]
    exact Price.one.of_le (shade_unit c r z).1 (shade_unit c r z).2

theorem hol_mark (hr : r ≤ 0.4) (c : Bool) (u : K → K) (y : K) :
    Hol (pen.mark c r u) (disc 0 y) :=
  ((fair_shade hr c y).hol.mul (.const (u (pen.bud c y)))).congr fun _ hz =>
    (mark_eq (bud_ok _ _) hr (bud_near c hz) u).symm

end

/-! ## Rendering -/

open OfScientific in
theorem readsSci {m : ℕ} {s : Bool} {e : ℕ} :
    Reads (ofScientific m s e : K) (ofScientific m s e) := by
  have h : K.real (ofScientific m s e) = ofScientific m s e := by
    simpa only [Rat.cast_ofScientific] using map_ratCast K.real (ofScientific m s e)
  exact h ▸ Reads.real _

theorem reads_tint (c : Bool) : Reads (tint c : K) (tint c) := by
  cases c
  · exact .zero
  · exact readsSci

variable {rR tR yR : Hy ℝ}

theorem reads_ramp (h : Reads t tR) :
    Reads (pen.ramp t) (penR.ramp tR) :=
  h.smoothTransition

theorem reads_bump (hr : Reads r rR) (ht : Reads t tR) :
    Reads (pen.bump r t) (penR.bump rR tR) :=
  (reads_ramp ((Reads.ofNat 1000).mul (hr.add ht))).mul
    (reads_ramp ((Reads.ofNat 1000).mul (hr.sub ht)))

/-- Render a floor, allowing either result when on the fence.
Compare `IntK.exists_floor`. -/
theorem reads_floor (h : Reads t tR) :
    ∃ b, Reads b (↑⌊tR⌋) ∧ b ≤ t ∧ t ≤ b+1 := by
  have hm : Moderate ↑⌊tR⌋ := by
    have : Moderate (tR - ↑⌊tR⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using h.moderate.sub this
  obtain ⟨b,hb⟩ := hm.exists_value
  exact ⟨b, hb, hb.le h (.of_forall (Int.floor_le _)),
    h.le (hb.add .one) (.of_forall (Int.lt_floor_add_one _).le)⟩

theorem reads_bud (c : Bool) (hy : Reads y yR) :
    ∃ x, Bud c x ∧ |y - x| ≤ 0.5 ∧ Reads x (penR.bud c yR) := by
  have half : Reads (0.5 : K) 0.5 := readsSci
  obtain ⟨b,hb,L,U⟩ := reads_floor ((hy.sub (reads_tint c)).add half)
  refine ⟨b + tint c, ?_, ?_, hb.add (reads_tint c)⟩
  · unfold Bud
    rw [add_sub_cancel_right]
    exact ⟨_, hb⟩
  · exact abs_le.mpr ⟨by karith [L], by karith [U]⟩

theorem reads_shade (hr : r ≤ 0.4) (hrR : Reads r rR)
    (c : Bool) (hy : Reads y yR) :
    Reads (pen.shade c r y) (penR.shade c rR yR) := by
  obtain ⟨x,hx,l,hxR⟩ := reads_bud c hy
  rw [shade_eq hx hr (l.trans (by karith))]
  exact reads_bump hrR (hy.sub hxR)

theorem reads_mark (hr : r ≤ 0.4) (hrR : Reads r rR)
    (c : Bool) (hy : Reads y yR) {u : K → K} {uR : Hy (ℝ → ℝ)}
    (hu : ∀ {x} {nR : Hy ℤ}, |y - x| ≤ 0.5 →
      Reads x ((nR : ℝ) + tint c) → Reads (u x) (uR (nR + tint c))) :
    Reads (pen.mark c r u y) (penR.mark c rR uR yR) := by
  obtain ⟨x,hx,l,hxR⟩ := reads_bud c hy
  rw [mark_eq hx hr (l.trans (by karith))]
  exact (reads_shade hr hrR c hy).mul (hu l hxR)

/-! ## Decorating with snapped values

For phase quantization a decoration must be snapped to a lattice
of some positive step. Rounding doesn't in general commute with
reading (again, ties).

Instead **in** K use decoration recovered from a given raw one,
including its snapping, by reading at actual integer lattice
representatives. It then renders automatically, and the weak
inequalities characterizing a successful snap are preserved.
-/

def snapRaw (s v : ℝ) : ℝ := ⌊v / s⌋ * s

def snap (s v : Hy ℝ) : K := K.of (snapRaw s v)

/-- `a` is a snapped value of `v` at step `s`. -/
def Snapped (s v a : K) : Prop :=
  IntK (a/s) ∧ |v-a| ≤ s

theorem snap_ok {s v : K} {sR vR : Hy ℝ}
    (hs : 0 < s) (hsR : Reads s sR) (hv : Reads v vR) :
    Reads (snap sR vR) (snapRaw sR vR) ∧ Snapped s v (snap sR vR) := by
  obtain ⟨b,hb,L,U⟩ := reads_floor (hv.div hsR hs.ne')
  unfold snap
  have h : Reads (b*s) (snapRaw sR vR) := hb.mul hsR
  rw [h.of_eq]
  refine ⟨h, ?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ hs.ne']
    exact ⟨_, hb⟩
  · exact abs_le.mpr ⟨by karith [(le_div_iff₀ hs).mp L, hs],
      by karith [(div_le_iff₀ hs).mp U]⟩

def Bud.index (hx : Bud c x) : Hy ℤ := hx.choose

def Bud.origin (hx : Bud c x) : Hy ℝ := hx.index + tint c

theorem Bud.reads_origin (hx : Bud c x) : Reads x hx.origin := by
  have h := hx.choose_spec.add (reads_tint c)
  rw [sub_add_cancel] at h
  exact h

theorem Bud.same_origin (hx : Bud c x) {n : Hy ℤ}
    (h : Reads x ((n : ℝ) + tint c)) :
    Ev (hx.origin = n + tint c) := by
  have h' : Reads (x - tint c) (↑n) := by
    simpa only [add_sub_cancel_right] using h.sub (reads_tint c)
  have eq : Ev (hx.index = n) := (hx.choose_spec.eq_int_iff h').mp rfl
  exact eq.mono fun e => congrArg (fun k : ℤ => k + tint c : ℤ → ℝ) e

open Classical in
/-- Decorate with snapped values. -/
def tune (s : Hy ℝ) (v : Hy (ℝ → ℝ)) (c : Bool) (x : K) : K :=
  if h : Bud c x then snap s (v h.origin) else 0

section
variable {s : K} {sR : Hy ℝ} {v : K → K} {vR : Hy (ℝ → ℝ)}
variable (hs : 0 < s) (hsR : Reads s sR)
include hs hsR

theorem tune_ok (hx : Bud c x)
    (hv : ∀ {zR : Hy ℝ}, Reads x zR → Reads (v x) (vR zR)) :
    Snapped s (v x) (tune sR vR c x) := by
  rw [tune, dite_eq_left hx]
  exact (snap_ok hs hsR (hv hx.reads_origin)).2

theorem tune_reads {n : Hy ℤ}
    (hv : ∀ {zR : Hy ℝ}, Reads x zR → Reads (v x) (vR zR))
    (h : Reads x ((n : ℝ) + tint c)) :
    Reads (tune sR vR c x) (snapRaw sR (vR (n + tint c))) := by
  have hx : Bud c x := by
    refine ⟨n, ?_⟩
    simpa only [add_sub_cancel_right] using h.sub (reads_tint c)
  rw [tune, dite_eq_left hx]
  exact (snap_ok hs hsR (hv hx.reads_origin)).1.congr
    ((hx.same_origin h).mono fun e => congrArg (fun z => snapRaw sR (vR z)) e)

end

end

/-! ## Rooted fees

Our labels can be unbounded. When dealing with functions of them one
often only wants to pay for the *variation* of the function from its
value at the root (center of the disc); of course this is also what
derivatives see. Then `Rooted` is convenient alongside `FairZ`.

For example, composing these tapers into pen formulas, one may have
an inner function with a rooted fee (the normalized label), a
taper with a fair fee, and another function where only
holomorphicity on the requisite discs matters.
-/

section
variable [Zoom]
variable {X A B : Type} [Prices X] [Arcs X] [Prices A] [Arcs A] [Prices B] [Arcs B]
variable {p q : ℝ} {x : X} {f g : X → A}

/-- Rooted fee at a point. -/
structure Rooted [Sub X] [Sub A] (p : ℝ) (x : X) (f : X → A) : Prop where
  nonneg : 0 ≤ p
  hol : Hol f (disc p x)
  bound {y} : y ∈ disc p x → Price (-p) (f y - f x)

namespace Rooted

theorem id [Sub X] : Rooted 0 x (fun y => y) :=
  ⟨le_rfl, .id, fun hy => (mem_disc.mp hy).price.mono (neg_zero).le⟩

section
variable [Sub X] [Sub A]

theorem mono (hf : Rooted p x f) (h : p ≤ q) : Rooted q x f :=
  ⟨hf.nonneg.trans h, hf.hol.mono (disc_anti h),
    fun hy => (hf.bound (disc_anti h hy)).mono (neg_le_neg h)⟩

theorem holAt (hf : Rooted p x f) : HolAt f x := ⟨p, hf.hol⟩

theorem pair [Sub B] {g : X → B} (hf : Rooted p x f) (hg : Rooted p x g) :
    Rooted p x (fun y => (f y, g y)) :=
  ⟨hf.nonneg, hf.hol.pair hg.hol, fun hy => (hf.bound hy).pair (hg.bound hy)⟩

theorem fst [Sub B] {f : X → A × B} (hf : Rooted p x f) :
    Rooted p x (fun y => (f y).1) :=
  ⟨hf.nonneg, hf.hol.fst, fun hy => (hf.bound hy).fst⟩

theorem snd [Sub B] {f : X → A × B} (hf : Rooted p x f) :
    Rooted p x (fun y => (f y).2) :=
  ⟨hf.nonneg, hf.hol.snd, fun hy => (hf.bound hy).snd⟩

theorem apply {ι : Type} {f : X → ι → A} (hf : Rooted p x f) (i : ι) :
    Rooted p x (fun y => f y i) :=
  ⟨hf.nonneg, hf.hol.apply i, fun hy => (hf.bound hy).apply i⟩

end

section
variable [AddCommGroup X] [PriceGroup X] [AddCommGroup A] [PriceGroup A]

theorem center (hf : Rooted p x f) {y : X} (hy : y ∈ disc p x) : Rooted p y f := by
  refine ⟨hf.nonneg, hf.hol.center hy, fun {z} hz => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (f x)]
  exact (hf.bound (disc_subset hy hz)).sub (hf.bound hy)

theorem of_fair (hf : FairZ p x f) : Rooted p x f :=
  ⟨hf.nonneg, hf.hol, fun hy => (hf.bound _ hy).sub hf.price⟩
end

variable [AddCommGroup A] [Module K A] [Cart A]

section
variable [Sub X]

theorem const (a : A) : Rooted 0 x (fun _ => a) :=
  ⟨le_rfl, .const _, fun _ => by rw [sub_self]; exact .zero⟩

theorem paid (hf : Rooted p x f) :
    FairZ p x (fun y => f y - f x) :=
  ⟨hf.nonneg, hf.hol.sub (.const _), fun _ hy => hf.bound hy⟩

theorem neg (hf : Rooted p x f) : Rooted p x (fun y => -f y) := by
  refine ⟨hf.nonneg, hf.hol.neg, fun hy => ?_⟩
  rw [← neg_sub']
  exact (hf.bound hy).neg

theorem add (hf : Rooted p x f) (hg : Rooted p x g) :
    Rooted p x (fun y => f y + g y) := by
  refine ⟨hf.nonneg, hf.hol.add hg.hol, fun hy => ?_⟩
  rw [add_sub_add_comm]
  exact (hf.bound hy).add (hg.bound hy)

theorem plus (hf : Rooted p x f) (hg : Rooted q x g) :
    Rooted (p+q) x (fun y => f y + g y) :=
  (hf.mono (le_add_of_nonneg_right hg.nonneg)).add
    (hg.mono (le_add_of_nonneg_left hf.nonneg))

theorem minus (hf : Rooted p x f) (hg : Rooted q x g) :
    Rooted (p+q) x (fun y => f y - g y) := by
  simp only [sub_eq_add_neg]; exact hf.plus hg.neg

theorem smul (hf : Rooted p x f) {a : K} (hq : 0 ≤ q) (ha : Price (-q) a) :
    Rooted (p+q) x (fun y => a • f y) := by
  have hpq := le_add_of_nonneg_right (a := p) hq
  refine ⟨hf.nonneg.trans hpq, (Hol.const a).smul (hf.mono hpq).hol, fun hy => ?_⟩
  rw [← smul_sub, neg_add_rev]
  exact ha.smul (hf.bound (disc_anti hpq hy))

end

variable [AddCommGroup X] [Module K X] [Cart X] [ArcTheory]

theorem maps (hf : Rooted p x f) (hq : 0 ≤ q) :
    MapsTo f (disc (2*p+q) x) (disc q (f x)) := by
  have e : p ≤ 2*p+q := by rarith [hf.nonneg, hq]
  intro y hy
  have h := hf.paid.high_sub (disc_anti e hy) (mem_disc.mp hy)
  rw [sub_sub_sub_cancel_right, add_sub_cancel_left] at h
  exact h

omit [Prices B] in
theorem chainHol (hf : Rooted p x f) {g : A → B}
    (hg : Hol g (disc q (f x))) (hq : 0 ≤ q) :
    Hol (fun y => g (f y)) (disc (2*p+q) x) :=
  hg.comp (hf.mono (by rarith [hf.nonneg, hq])).hol (hf.maps hq)

theorem chainFair (hf : Rooted p x f) {g : A → B}
    (hg : FairZ q (f x) g) : FairZ (2*p+q) x (fun y => g (f y)) := by
  have h : q ≤ 2*p+q := by rarith [hf.nonneg]
  exact ⟨hg.nonneg.trans h, hf.chainHol hg.hol hg.nonneg,
    fun _ hy => (hg.bound _ (hf.maps hg.nonneg hy)).mono (neg_le_neg h)⟩

theorem dif (hf : Rooted p x f) {v : X} (hv : Price 0 v) :
    FairZ (2*p) x (fun y => difZ f y v) := by
  refine (hf.paid.dif hv).congr fun y hy => ?_
  have h : p ≤ 2*p := by rarith [hf.nonneg]
  dsimp only
  rw [((hf.mono h).center hy).holAt.difZ_sub (.const _), difZ_const, sub_zero]

end Rooted
end

section

/-! ## Clipping

Use guards with a smooth margin, retaining the label on a
given interval; outside that interval the retained label is still
to the correct side. -/

namespace Pen
variable {A : Type} [Field A]

/-- Clip to the given interval with margin `d`. -/
def clip (p : Pen A) (l h d x : A) :=
  x + p.ramp ((l - x) / d) * (l - x) + p.ramp ((x - h) / d) * (h - x)

end Pen

variable [Zoom]
variable {l h d x : K}

theorem ramp_zero {x : K} (hx : x ≤ 0) : pen.ramp x = 0 := K.smoothTransition.zero_of_nonpos hx

theorem reads_clip {lr hr dr xr : Hy ℝ}
    (hl : Reads l lr) (hh : Reads h hr) (hd : Reads d dr) (hd' : d ≠ 0) (hx : Reads x xr) :
    Reads (pen.clip l h d x) (penR.clip lr hr dr xr) :=
  (hx.add ((reads_ramp ((hl.sub hx).div hd hd')).mul (hl.sub hx))).add
    ((reads_ramp ((hx.sub hh).div hd hd')).mul (hh.sub hx))

theorem clip_id (hd : 0 < d) (hx : x ∈ Icc l h) : pen.clip l h d x = x := by
  unfold Pen.clip
  rw [ramp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) hd.le),
    ramp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hd.le),
    zero_mul, zero_mul, add_zero, add_zero]

theorem clip_lower (hh : l ≤ h) (hd : 0 < d) (hx : x ≤ l) :
    pen.clip l h d x ∈ Icc (l - d) l := by
  unfold Pen.clip
  rw [ramp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx.trans hh)) hd.le),
    zero_mul, add_zero]
  refine ⟨?_, add_le_of_le_sub_left ?_⟩
  · rcases le_total (l - d) x with e | e
    · exact e.trans (le_add_of_nonneg_right
        (mul_nonneg (ramp_unit _).1 (sub_nonneg.mpr hx)))
    · rw [ramp_one ((one_le_div hd).mpr (le_sub_comm.mp e)), one_mul,
        add_sub_cancel]
      exact sub_le_self _ hd.le
  · exact mul_le_of_le_one_left (sub_nonneg.mpr hx) (ramp_unit _).2

theorem clip_upper (hh : l ≤ h) (hd : 0 < d) (hx : h ≤ x) :
    pen.clip l h d x ∈ Icc h (h + d) := by
  unfold Pen.clip
  rw [ramp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh.trans hx)) hd.le),
    zero_mul, add_zero]
  refine ⟨sub_le_iff_le_add'.mp ?_, ?_⟩
  · exact (one_mul _).symm.le.trans
      (mul_le_mul_of_nonpos_right (ramp_unit _).2 (sub_nonpos.mpr hx))
  · rcases le_total x (h + d) with e | e
    · exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (ramp_unit _).1 (sub_nonpos.mpr hx))).trans e
    · rw [ramp_one ((one_le_div hd).mpr (le_sub_iff_add_le'.mpr e)), one_mul,
        add_sub_cancel]
      exact le_add_of_nonneg_right hd.le

theorem clip_range (hh : l ≤ h) (hd : 0 < d) (x : K) :
    pen.clip l h d x ∈ Icc (l-d) (h+d) := by
  have L : l-d ≤ l := sub_le_self _ hd.le
  have H : h ≤ h+d := le_add_of_nonneg_right hd.le
  rcases le_total x l with e | e
  · exact Icc_subset_Icc_right (hh.trans H) (clip_lower hh hd e)
  rcases le_total h x with g | g
  · exact Icc_subset_Icc_left (L.trans hh) (clip_upper hh hd g)
  rw [clip_id hd ⟨e,g⟩]
  exact ⟨L.trans e,g.trans H⟩

theorem clip_inside (hd : 0 < d) (hx : pen.clip l h d x ∈ Ioo l h) :
    pen.clip l h d x = x := by
  have lh := (hx.1.trans hx.2).le
  exact clip_id hd
    ⟨le_of_not_gt fun e => hx.1.not_ge (clip_lower lh hd e.le).2,
     le_of_not_gt fun e => hx.2.not_ge (clip_upper lh hd e.le).1⟩

variable {p q : ℝ}

theorem price_range (hl : Price p l) (hh : Price p h) (hx : x ∈ Icc l h) : Price p x := by
  rcases le_total 0 x with s | s
  · exact hh.of_le s hx.2
  · rw [← neg_neg x]
    exact (hl.neg.of_le (neg_nonneg.mpr s) (neg_le_neg hx.1)).neg

theorem price_unit (hx : x ∈ Icc (0 : K) 1) : Price 0 x :=
  price_range .zero .one hx

theorem fair_ramp [ElemTheory] (x : K) : FairZ 0 x pen.ramp :=
  ⟨le_rfl, hol_smoothTransition x,
   fun y _ => (price_unit (ramp_unit y)).mono (neg_zero.le)⟩

section
variable {X : Type} [Prices X] [Arcs X] {x : X} {f : X → K}

theorem Rooted.div_const [Sub X] (hf : Rooted p x f) (hq : 0 ≤ q) (hd : Low q d) :
    Rooted (p+q) x (fun y => f y / d) := by
  simp only [div_eq_inv_mul]
  exact hf.smul hq hd.inv

theorem Rooted.ramp [AddCommGroup X] [Module K X] [Cart X] [ArcTheory] [ElemTheory]
    (hf : Rooted p x f) : FairZ (2*p) x (fun y => pen.ramp (f y)) := by
  simpa only [add_zero] using hf.chainFair (fair_ramp _)

end

theorem fair_clip [ArcTheory] [ElemTheory] (hh : l ≤ h) (hd : 0 < d)
    (hp : 0 ≤ p) (pl : Price 0 l) (ph : Price 0 h)
    (pd : Price 0 d) (ld : Low p d) (x : K) :
    FairZ (2*p) x (pen.clip l h d) := by
  refine ⟨by rarith [hp], ?_, fun y _ => ?_⟩
  · have R : Rooted 0 x (fun y => y) := .id
    have L := (((Rooted.const l).minus R).div_const hp ld).ramp
    have U := ((R.minus (.const h)).div_const hp ld).ramp
    rw [add_zero, zero_add] at L U
    exact (Hol.id.add (L.hol.mul ((Hol.const l).sub .id))).add
      (U.hol.mul ((Hol.const h).sub .id))
  · exact (price_range (pl.sub pd) (ph.add pd) (clip_range hh hd y)).mono (by rarith [hp])

end

/-! ## Formula sheet

Recall from `Green`: a stock is all the raw inputs beyond
the metric, including a pigment for the scales of this stave.
We now describe the recipe for both wings. -/

open DSL Stave Geod Green
open scoped ZoomCalc.Fast.Table

/-- Parameters for one stave.

* Only `f.d` and `f.m` of the forge are needed beyond the pendant
  (for one copy) and dial.
* Includes the snapped constants, and decoration of the possible
  buds by longitudinal tile coefficients (`petal`).
-/
structure Brush (A : Type) where
  f : Forge A
  dial : Dial A
  pendant : Pendant A
  i : Copy
  c : Bool
  p : Pigment A
  pen : Pen A
  α : A
  slip : A
  comb : A
  petal : A → A

variable [Request] [Design] [Block]

section
variable {A : Type} [Field A]

def spacing (f : Forge A) := f.d ^ s 626

def slipAim (f : Forge A) := f.d ^ s 625

/-- Gate used also outside the stave. -/
def gate [Zoom] (f : Forge K) (c : Bool) (x : K) :=
  pen.shade c 0.26 (x / spacing f)

def tileStep (π : A) (p : Pigment A) := p.tau / (2*π)
def slipStep (π : A) (p : Pigment A) := p.ratio⁻¹ / (2*π)
def combStep (π : A) := (2*π)⁻¹

namespace Brush
variable (b : Brush A)

/-! ### Strip tiling -/

/-- The idealized, unsnapped longitudinal coefficient at a
given bud. A bud `y` represents the transverse label `spacing * y`.
Used only near the aperture's range of labels. -/
def seed (y : A) := b.α * b.pendant.cost (spacing b.f * y) + b.slip

def cut := b.pen.clip (-(4*b.f.w)) (4*b.f.w) b.f.w

/-- Longitudinal coefficient for all labels. Blends
the snapped center value with the continuous idealized version
(but constant at the center's value on active bands).

The label used to look up the center is first clipped; thus even
the bud label will always be safe for evaluating cost. -/
def β (x : A) :=
  let y := b.cut x / spacing b.f
  b.pen.mark b.c 0.4 b.petal y +
    (1 - b.pen.shade b.c 0.4 y) * (b.α * b.pendant.cost (b.cut x) + b.slip)

def reserve (x : A) := b.β x - b.α * b.pendant.cost (b.cut x)
def χ (x : A) := b.slip / b.reserve x

def band : Band A where
  α _ := b.α
  β := b.β
  slip _ := b.slip
  cut := b.cut
  reserve := b.reserve
  χ := b.χ

/-! ### Coordinates -/

def pace (x : A) := b.χ x * b.α / b.pendant.gain (b.cut x)

/-- Aligned affine time. -/
def t (x s : A) := b.i.hinge + b.pace x * s

def align (a : Coord A) : Coord A := (a.1, b.t (a.1 2) a.2)

/-- Use a finite working interval even inside the alignment
formula, when extending the window. -/
def work := b.pen.clip (-8) 8 1
def timed (x s : A) := b.t x (b.work s)

def stop :=
  b.pen.clip (b.dial.1.1 - 1.4*b.f.toe) (b.dial.1.2 + 1.4*b.f.toe) b.f.toe

/-- Coordinates for extending the window. -/
def tube (a : Coord A) : Coord A :=
  (b.band.narrow a.1, b.stop (b.timed (a.1 2) a.2))

/-! ### Marking pens -/

/-- Transverse mask. -/
def back (x : A) :=
  let depth := (b.cut x - b.f.bottom b.i) * (b.f.w - b.cut x) / b.f.w
  b.pen.shade b.c 0.33 (x / spacing b.f) * b.pen.ramp (depth / b.p.deep - 43)

/-- Time mask. -/
def hours (t : A) :=
  b.pen.ramp (11 + 10*((t - b.dial.1.1) / b.f.toe)) *
  b.pen.ramp (11 + 10*((b.dial.1.2 - t) / b.f.toe))

/-- Grades of marking. -/
def grade (k v : A) := b.pen.ramp (10*v - k)

/-- Mark from transverse label and aligned time, grading
transverse and time masks separately. -/
def face (k x t : A) := b.grade k (b.back x) * b.grade k (b.hours t)

def wash (k : A) (a : Coord A) := b.face k (a.1 2) (b.t (a.1 2) a.2)

def lonCenter (j : Branch) : A := if j = 0 then -1.6 else 1.6

def tag (j : Branch) (a : Coord A) :=
  b.wash 1 a * b.pen.bump 1.8 (a.1 1 - lonCenter j)

def shine (l : Launch A) := b.grade 6 (b.back (l 2))

def hinge (s : A) := b.pen.ramp (5000*s + 0.5)
def plus (s : A) := b.pen.ramp (3 - 10000*s)
def minus (s : A) := b.pen.ramp (3 + 10000*s)

def knit (l : Launch A) := b.comb • l

/-- Pencil with line and spool supplied.

Separate grading on the two masks helps ensure persistence
of the riding mark when moving along another stave's light:
its time mask, shared between staves, will be at a higher grade
on the light. -/
def blank (line : Coord A → Vec4 A) (spool : Spool A) : Blank A where
  win := {
    pos a := line (b.tube a)
    tag := b.tag
    origin := 0
    tau := b.p.tau
  }
  tau := b.p.tau
  port := b.f.port
  shine := b.shine
  canvas := b.wash 5
  light := b.wash 4
  mark _ := b.wash 3
  flag := b.wash 2
  haze _ := b.wash 2
  ink := b.wash 0
  hinge a := b.hinge a.2
  plus a := b.plus a.2
  minus a := b.minus a.2
  knit := b.knit
  fine := 0
  guide := spool.guide
  fringe := spool.fringe
  q := spool.q
  p := spool.p

end Brush
end

/-! ### Completing the recipe -/

def Brush.rawHalf (b : Brush ℝ) (e : Bool) (g : Background ℝ) : Half ℝ :=
  (b.blank
    (fun a => ((b.pendant.side e).lineRaw b.p.tau b.i g a).1)
    (finisher.raw b.p.tau b.band (b.pendant.side e) g b.f.scaleData)).flyRaw

def Brush.beam {A : Type} (b : Brush A) (e : Bool) : Beam := ⟨b.i,e⟩

def Brush.half [Zoom] (b : Brush K) (e : Bool) (g : Background K) : Half K :=
  (b.blank (b.f.lineAt (b.beam e) g) (b.f.spool b.i e g b.band)).fly

def Brush.paint [Zoom] (b : Brush K) : Paint where
  half := b.half
  pace := b.pace
  theta l := b.band.tile l / b.p.tau

/-- Recover needed parameters of the forge from the stock. -/
def model (s : Stock) : Forge ℝ where
  d := s.d
  m := s.m
  S := 0
  g := 0
  up := 0
  down := 0

/-- Before decorating the buds. -/
def prep (i : Copy) (c : Bool) (s : Stock) : Brush ℝ where
  f := model s
  dial := s.dial
  pendant := s.pendant
  i := i
  c := c
  p := s.pigment
  pen := penR
  α := snapRaw (tileStep Real.pi s.pigment) 1
  slip := snapRaw (slipStep Real.pi s.pigment) (slipAim (model s))
  comb := snapRaw (combStep Real.pi) (s.pigment.mesh⁻¹)
  petal := 0

/-- Raw parameters. -/
def raw (i : Copy) (c : Bool) (s : Stock) : Brush ℝ :=
  { prep i c s with
    petal := fun y => snapRaw (tileStep Real.pi s.pigment) ((prep i c s).seed y) }

/-- Zoom-field parameters for the same instructions. -/
abbrev mix [Zoom] (f : Forge K) (i : Copy) (c : Bool) (p : Pigment K) (s : Hy Stock) :
    Brush K where
  f := f
  dial := f.dial
  pendant := f.pendant i
  i := i
  c := c
  p := p
  pen := pen
  α := K.of (raw i c s).α
  slip := K.of (raw i c s).slip
  comb := K.of (raw i c s).comb
  petal := tune (tileStep Real.pi s.pigment) (raw i c s).seed c

/-- The recipe. -/
def plan : Recipe where
  raw i c s := (raw i c s).rawHalf
  paint f i c p s := (mix f i c p s).paint
  gate := gate

/-! ## Tests for the recipe -/

variable [Zoom]

/-- Fixed copy and strung forge. -/
structure Ground where
  f : Forge K
  i : Copy
  dw : ℝ
  C : K
  E : K
  strung : f.Strung dw C E

/-- One order for lighting it. -/
structure Bed (s : Ground) where
  c : Bool
  p : Pigment K
  stock : Hy Stock
  G : K → Background K
  u : ℝ
  r : Gear
  order : Ordered s.f s.i p stock s.dw u s.C s.E G r

abbrev Bed.brush {s : Ground} (b : Bed s) :=
  mix s.f s.i b.c b.p b.stock

namespace Ground

/-! ### Persistent costs -/

variable (o : Ground)

abbrev fee := Forge.fee o.dw

theorem dw_nonneg : 0 ≤ o.dw := by
  rcases o.strung.now with h | h
  · exact h.ge
  · exact h.ge.trans' zero_le_one

theorem nn (q : ℚ) : 0 ≤ o.fee q :=
  mul_nonneg o.dw_nonneg (Nat.cast_nonneg _)

theorem small : 0 < o.f.d ∧ o.f.d ≤ 0.5 :=
  ⟨o.strung.d_pos, o.strung.d_le⟩

theorem positive (q : ℚ) : 0 < o.f.d ^ s q := pow_pos o.small.1 _

theorem exact_fee (q : ℚ) : ExactPrice (o.fee q) (o.f.d ^ s q) := by
  unfold fee Forge.fee
  rw [mul_comm]
  exact o.strung.exact_d.pow _

theorem low (q : ℚ) : Low (o.fee q) (o.f.d ^ s q) :=
  (o.exact_fee q).low

theorem price0 (q : ℚ) : Price 0 (o.f.d ^ s q) :=
  (o.exact_fee q).price.mono (o.nn _)

set_option exponentiation.threshold 4096 in
/-- A little of the gap between slots. -/
theorem gap (p q : ℚ) (h : Slot.Valid p ∧ Slot.Valid q ∧ p < q := by decide +kernel) :
    1000000 * o.fee p ≤ o.fee q := by
  unfold fee Forge.fee
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ o.dw_nonneg

  -- As in the gap arithmetic of the solver.
  have hs : 1000000 ≤ s p :=
    (by decide : 1000000 ≤ 2^20).trans
      ((Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 20 ≤ 4096)).trans
        ((Slot.base_step Request.k).le.trans (Block.full.start h.1)))
  have two : 2 ≤ s p := (by decide : 2 ≤ 1000000).trans hs
  have g := (Slot.pow_step _).le.trans (Block.full.gap h.1 h.2.1 h.2.2)
  have nat : 1000000 * s p ≤ s q :=
    (Nat.mul_le_mul_right _ hs).trans <| (sq _).ge.trans <|
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt two) (two.trans (Nat.le_add_right ..))).trans g
  exact_mod_cast nat

theorem step (p q : ℚ) (h : Slot.Valid p ∧ Slot.Valid q ∧ p < q := by decide +kernel) :
    o.fee p ≤ o.fee q := by
  rarith [o.gap p q h, o.nn p]

theorem rooted_norm (x : K) :
    Rooted (o.fee 626) x (fun y => y / spacing o.f) := by
  simpa only [spacing, zero_add] using
    (Rooted.id (x := x)).div_const (o.nn 626) (o.low _)

/-- The gates cover and have uniform width. -/
theorem bands [ElemTheory] [ArcTheory] : Bands o.dw (gate o.f) where
  range _ _ := shade_unit ..
  cover x := by
    obtain ⟨c,y,h,L⟩ := exists_bud (x / spacing o.f)
    exact ⟨c, shade_one h (by karith) (L.trans (by karith))⟩
  uniform c := by
    have r : (0.26 : K) ≤ 0.4 := by karith
    constructor
    · exact ⟨fun [_] x => penR.shade c 0.26 (x / rep (spacing o.f)),
        fun _ _ _ hx => reads_shade r readsSci _ (hx.div (.rep _) (o.positive _).ne')⟩
    · intro x
      exact ((o.rooted_norm x).chainFair (fair_shade r c _)).hol.mono
        (disc_anti (by change _ ≤ o.fee 627; rarith [o.nn 626, o.gap 626 627]))

end Ground

namespace Bed

/-! ### Dynamic costs -/

variable {o : Ground} (b : Bed o)

theorem season (v : K) : o.f.Season o.C o.E (b.G v) := b.order.cycle.at_each v

/-- A convenient intermediate price cap (covers costs like inverse
edge depth; not assigned to the metric dynamics). -/
def dues := b.r.b / 10^99

theorem dues_limit : b.u + o.fee 650 < b.dues := by
  unfold dues
  rarith [b.order.bids.charge, b.order.bids.metric, o.nn 650]

theorem dues_pos : 0 < b.dues :=
  b.dues_limit.trans_le' (add_nonneg b.order.bids.metric (o.nn _))

theorem dues_top : o.fee 650 < b.dues := by
  rarith [b.dues_limit, b.order.bids.metric]

theorem width_pos : 0 < b.r.b := by
  have h := b.dues_pos
  unfold dues at h
  rarith [h]

theorem bid_gap : 10^24 * b.dues ≤ bid b.r := by
  unfold dues bid
  rarith

theorem dues_bid : b.dues ≤ bid b.r := by
  rarith [b.dues_pos, b.bid_gap]

theorem bid_pos : 0 < bid b.r := b.dues_pos.trans_le b.dues_bid

theorem room : Forge.Room o.dw b.u (bid b.r) :=
  ⟨b.order.bids.metric,
   (o.step 627 650).trans (b.dues_top.le.trans b.dues_bid),
   by rarith [b.bid_gap, b.dues_limit, o.nn 650]⟩

theorem drying : 1000000 * bid b.r ≤ ask b.r := by
  unfold bid ask
  rarith [b.width_pos]

theorem bid_ask : bid b.r ≤ ask b.r := by
  rarith [b.bid_pos, b.drying]

theorem ask_pos : 0 < ask b.r := b.bid_pos.trans_le b.bid_ask

theorem ask_cleared : ask b.r ≤ cleared b.r := by
  unfold ask cleared
  rarith [b.width_pos]

theorem cleared_small : cleared b.r ≤ b.r.b := by
  unfold cleared
  rarith [b.width_pos]

theorem width_pitch : b.r.b < b.r.pitch := by
  rarith [b.width_pos, b.order.bids.pitch]

theorem pitch_pos : 0 < b.r.pitch := b.width_pos.trans b.width_pitch

theorem ask_pitch : ask b.r < b.r.pitch :=
  (b.ask_cleared.trans b.cleared_small).trans_lt b.width_pitch

theorem top_pitch : o.fee 650 < b.r.pitch :=
  b.dues_top.trans ((b.dues_bid.trans b.bid_ask).trans_lt b.ask_pitch)

theorem pitch_stitch : b.r.pitch < b.r.stitch := by
  rarith [b.pitch_pos, b.order.bids.stitch]

end Bed

/-!
# Snapping the tile coefficients

Checking the arrangement of buds in our lighting recipe:

* snapping and reading ensure the snapped values used
  (from the safe range of centers) read the corresponding snapped raw
  values. Our clipped construction gives a clean band globally;
* in particular on any active band the longitudinal coefficient
  agrees with a snapped value while the reserve needed to compute the
  tilt stays well-controlled. Here we use the cost function from the
  persistent arch and the control of its variation over each bud;
* we also check uniform analytic width and rendering of the band
  and of the pace conversion.
-/

open scoped Matrix

namespace Ground

/-! ## Small aperture geometry -/

variable (o : Ground)

abbrev pnd := o.f.pendant o.i

theorem spacing_pos : 0 < spacing o.f := o.positive 626

theorem w_pos : 0 < o.f.w := o.positive 620

theorem bounds : spacing o.f ≤ o.f.w ∧
    10 * o.f.w ≤ o.f.range / 2 ∧ o.f.range / 2 ≤ o.f.breadth := by
  unfold spacing Forge.w Forge.range Forge.breadth
  ksolve (dial := o.small) []

theorem room : 10 * o.f.w ≤ o.f.breadth := o.bounds.2.1.trans o.bounds.2.2

theorem safe {x : K} (hx : |x| ≤ 5 * o.f.w) : |x| ≤ o.f.breadth :=
  hx.trans ((mul_le_mul_of_nonneg_right (by karith) o.w_pos.le).trans o.room)

theorem guide {x : K} (hx : |x| ≤ o.f.breadth) :
    o.f.Guidepost o.i o.dw (fun _ => x) := o.strung.guide hx

theorem cost_hol {x : K} (hx : |x| ≤ o.f.breadth) :
    Hol o.pnd.cost (disc (o.fee 607) x) ∧ Hol o.pnd.gain (disc (o.fee 607) x) := by
  have h : Hol (fun y => Forge.goods o.pnd (fun _ => y)) (disc (o.fee 607) x) :=
    (o.guide hx).hol.comp (hol_pi_iff.mpr fun _ => .id)
      fun _ hy => mem_disc.mpr (high_pi_iff.mpr fun _ => mem_disc.mp hy)
  exact ⟨h.fst, h.snd.snd.fst⟩

theorem derivative {x : K} (hx : |x| ≤ o.f.breadth) : |difZ o.pnd.cost x 1| ≤ 66 := by
  have m0 := o.strung.base.1.m_pos
  have m1 := (le_mul_of_one_le_left m0.le o.strung.one).trans o.strung.fits
  have μ0 : 0 < o.f.μ := pow_pos m0 _
  have μ1 : o.f.μ ≤ 1 := pow_le_one₀ m0.le m1
  have s := o.guide hx
  have h : |difZ o.pnd.cost x 1 / o.f.μ| ≤ 66 :=
    abs_le.mpr ⟨s.slope.1,s.slope.2.trans (by karith)⟩
  rw [abs_div, abs_of_pos μ0, div_le_iff₀ μ0] at h
  exact h.trans (mul_le_of_le_one_right (by karith) μ1)

theorem cost_lip [ArcTheory] [IntegrationTheory] {x y : K}
    (hx : |x| ≤ o.f.breadth) (hy : |y| ≤ o.f.breadth) :
    |o.pnd.cost x - o.pnd.cost y| ≤ 66 * |x - y| := by
  have step {x y : K} (hx : |x| ≤ o.f.breadth) (hy : |y| ≤ o.f.breadth) (hlt : y < x) :
      |o.pnd.cost x - o.pnd.cost y| ≤ 66 * |x - y| := by
    have safe {z} (hz : z ∈ Icc y x) : |z| ≤ o.f.breadth :=
      abs_le.mpr ⟨(abs_le.mp hy).1.trans hz.1, hz.2.trans (abs_le.mp hx).2⟩
    have lifts : LiftsOn o.pnd.cost (Icc y x) := by
      have l : LiftsOn (fun z _ => z : K → Launch K) (Icc y x) :=
        .pi fun _ => .id
      exact ((o.strung.lifts o.i).comp l (fun _ h => safe h)).fst
    obtain ⟨z,hz,e⟩ := mean_valueZ (f' := fun z => difZ o.pnd.cost z 1) hlt lifts
      fun _ h => HolAt.hasDifZ ⟨_,(o.cost_hol (safe (Ioo_subset_Icc_self h))).1⟩ 1
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (o.derivative (safe (Ioo_subset_Icc_self hz)))
      (abs_nonneg _)
  rcases lt_trichotomy y x with l | e | l
  · exact step hx hy l
  · rw [e, sub_self, sub_self, abs_zero, mul_zero]
  · rw [abs_sub_comm, abs_sub_comm x y]; exact step hy hx l

/-- Comparison convenient for perturbations smaller than a slot budget. -/
theorem tiny {q : ℚ} {x : K} (h : High (o.fee q) x) : |x| < o.f.d ^ s q :=
  (h.abs_lt (o.low q)).trans_eq (abs_of_pos (o.positive q))

end Ground

section
omit [Request] [Design] [Block]
theorem period_pos : 0 < (2*K.pi : K) :=
  mul_pos (by karith) K.pi_pos

theorem period_fee : ExactPrice 0 (2*K.pi) := by
  simpa only [K.pi, map_mul, map_ofNat] using ExactPrice.real
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)

theorem reads_period : Reads (2*K.pi) (2*Real.pi) :=
  (Reads.ofNat 2).mul .pi_const

end

namespace Bed

variable {o : Ground} (b : Bed o)

/-! ## Reading snapped values -/

/-- The corresponding raw brush. -/
abbrev source : Hy (Brush ℝ) := raw o.i b.c b.stock

theorem tile_pos : 0 < tileStep K.pi b.p :=
  div_pos b.order.bids.tau.1 period_pos

theorem reads_step :
    Reads (tileStep K.pi b.p) (tileStep Real.pi b.source.p) :=
  b.order.label.tau.div reads_period period_pos.ne'

theorem alpha :
    Reads b.brush.α b.source.α ∧ Snapped (tileStep K.pi b.p) 1 b.brush.α :=
  snap_ok b.tile_pos b.reads_step .one

theorem slip :
    Reads b.brush.slip b.source.slip ∧
      Snapped (slipStep K.pi b.p) (slipAim o.f) b.brush.slip := by
  have r := b.order.bids.ratio.1
  exact snap_ok (div_pos (inv_pos.mpr r) period_pos)
    ((b.order.label.ratio.inv r.ne').div reads_period period_pos.ne')
    (b.order.label.d.pow _)

theorem comb :
    Reads b.brush.comb b.source.comb ∧
      Snapped (combStep K.pi) b.p.mesh⁻¹ b.brush.comb :=
  snap_ok (inv_pos.mpr period_pos)
    (reads_period.inv period_pos.ne')
    (b.order.label.mesh.inv b.order.bids.mesh.1.ne')

theorem reads_w : Reads o.f.w b.source.f.w :=
  b.order.label.d.pow _

theorem reads_spacing : Reads (spacing o.f) (spacing b.source.f) :=
  b.order.label.d.pow _

theorem reads_cost_gain {x : K} {xr : Hy ℝ} (hx : |x| ≤ o.f.breadth)
    (hr : Reads x xr) :
    Reads (o.pnd.cost x) (b.source.pendant.cost xr) ∧
    Reads (o.pnd.gain x) (b.source.pendant.gain xr) := by
  have h := b.order.label.pendant (a := fun _ => x) hx
    (reads_pi_iff.mpr fun _ => hr)
  exact ⟨h.fst, h.snd.snd.fst⟩

theorem reads_seed {y : K} (hy : |spacing o.f * y| ≤ o.f.breadth)
    {yr : Hy ℝ} (hr : Reads y yr) : Reads (b.brush.seed y) (b.source.seed yr) :=
  (b.alpha.1.mul (b.reads_cost_gain hy (b.reads_spacing.mul hr)).1).add b.slip.1

theorem petal {y : K} (hy : |spacing o.f * y| ≤ o.f.breadth) (hb : Bud b.c y) :
    Snapped (tileStep K.pi b.p) (b.brush.seed y) (b.brush.petal y) :=
  tune_ok b.tile_pos b.reads_step hb (b.reads_seed hy)

theorem reads_petal {y : K} (hy : |spacing o.f * y| ≤ o.f.breadth)
    {n : Hy ℤ} (hr : Reads y ((n : ℝ) + tint b.c)) :
    Reads (b.brush.petal y) (b.source.petal (n + tint b.c)) :=
  tune_reads b.tile_pos b.reads_step (b.reads_seed hy) hr

/-! ## Safety and rendering of the longitudinal coefficient -/

theorem reads_cut {x : K} {xr : Hy ℝ} (hx : Reads x xr) :
    Reads (b.brush.cut x) (b.source.cut xr) := by
  have h := (Reads.ofNat 4).mul b.reads_w
  exact reads_clip h.neg h b.reads_w o.w_pos.ne' hx

theorem cut_range (x : K) : |b.brush.cut x| ≤ 5 * o.f.w := by
  change |pen.clip (-(4*o.f.w)) (4*o.f.w) o.f.w x| ≤ _
  have h := clip_range (show -(4*o.f.w) ≤ 4*o.f.w by karith [o.w_pos]) o.w_pos x
  exact abs_le.mpr ⟨by karith [h.1], by karith [h.2]⟩

theorem cut_ok (x : K) : |b.brush.cut x| ≤ o.f.breadth := o.safe (b.cut_range x)

theorem cut_id {x : K} (hx : |x| ≤ 4*o.f.w) : b.brush.cut x = x :=
  clip_id o.w_pos (abs_le.mp hx)

/-- The clipped label and the bud. -/
theorem nearby {x y : K} (hy : |b.brush.cut x / spacing o.f - y| ≤ 0.5) :
    |b.brush.cut x - spacing o.f * y| ≤ spacing o.f ∧
    |spacing o.f * y| ≤ o.f.breadth := by
  have gap : |b.brush.cut x - spacing o.f * y| ≤ spacing o.f := by
    rw [← div_le_one o.spacing_pos, ← abs_of_pos o.spacing_pos,
      ← abs_div, sub_div, abs_of_pos o.spacing_pos,
      mul_div_cancel_left₀ _ o.spacing_pos.ne']
    exact hy.trans (by karith)
  refine ⟨gap, le_trans ?_ o.room⟩
  karith [gap, b.cut_range x, o.bounds.1, o.w_pos,
    (abs_le.mp (abs_abs_sub_abs_le_abs_sub (b.brush.cut x) (spacing o.f * y))).1]

theorem reads_beta {x : K} {xr : Hy ℝ} (hx : Reads x xr) :
    Reads (b.brush.β x) (b.source.β xr) := by
  have cut := b.reads_cut hx
  have h := cut.div b.reads_spacing o.spacing_pos.ne'
  exact (reads_mark le_rfl readsSci b.c h
    (fun hy => b.reads_petal (b.nearby hy).2)).add
      ((Reads.one.sub (reads_shade le_rfl readsSci b.c h)).mul
        ((b.alpha.1.mul (b.reads_cost_gain (b.cut_ok x) cut).1).add b.slip.1))

/-- Snapping steps are tiny compared with even the bud spacing. -/
theorem tile_tiny : tileStep K.pi b.p < spacing o.f := by
  have h := b.order.bids.tau.2.price.div period_fee.low
  rw [sub_zero] at h
  exact lt_of_le_of_lt (le_abs_self _) (o.tiny (h.high ((o.step 626 650).trans_lt b.top_pitch)))

theorem slip_tiny : slipStep K.pi b.p < spacing o.f := by
  have h := b.order.bids.ratio.2.div period_fee.low
  rw [sub_zero] at h
  exact lt_of_le_of_lt (le_abs_self _) (o.tiny (h.mono
    ((o.step 626 650).trans (b.top_pitch.trans b.pitch_stitch).le)))

theorem alpha_mem : b.brush.α ∈ Icc (0.99 : K) 1.01 := by
  have h := b.alpha.2.2.trans b.tile_tiny.le
  unfold spacing at h
  constructor <;> ksolve (dial := o.small) [h]

theorem slip_gap : |slipAim o.f - b.brush.slip| ≤ spacing o.f :=
  b.slip.2.2.trans b.slip_tiny.le

theorem alpha_abs : |b.brush.α| ≤ 2 :=
  abs_le.mpr ⟨le_trans (by karith) b.alpha_mem.1,
    b.alpha_mem.2.trans (by karith)⟩

section
variable [ArcTheory] [IntegrationTheory]

/-- Even through the blend with local snapped values, the reserve
remains very close to the slip. This uses transverse control of the
ideal coefficient at scale `spacing`. -/
theorem reserve_gap (x : K) : |b.brush.reserve x - b.brush.slip| ≤ 133 * spacing o.f := by
  let z := b.brush.cut x
  let u := z / spacing o.f
  let y := pen.bud b.c u
  let a := pen.shade b.c 0.4 u
  let r := b.brush.α * o.pnd.cost z
  let v := r + b.brush.slip
  obtain ⟨gap, safe⟩ := b.nearby (x := x) (y := y) (bud_gap b.c u)
  have snap := (b.petal safe (bud_ok b.c u)).2.trans b.tile_tiny.le
  have ideal : |v - b.brush.seed y| ≤ 2 * (66 * spacing o.f) := by
    change |(b.brush.α * o.pnd.cost z + b.brush.slip) -
      (b.brush.α * o.pnd.cost (spacing o.f * y) + b.brush.slip)| ≤ _
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul b.alpha_abs ((o.cost_lip (b.cut_ok x) safe).trans
      (mul_le_mul_of_nonneg_left gap (by karith))) (abs_nonneg _) (by karith)
  have petal : |b.brush.petal y - v| ≤ 133 * spacing o.f := by
    rw [abs_sub_comm]
    exact (abs_sub_le _ (b.brush.seed y) _).trans (by karith [ideal, snap])
  have eq : b.brush.reserve x - b.brush.slip = a * (b.brush.petal y - v) := by
    change a * b.brush.petal y + (1-a)*v - r - b.brush.slip = _
    dsimp only [v]
    karith
  have ha : a ∈ Icc (0 : K) 1 := shade_unit ..
  rw [eq, abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans petal

theorem ratios (x : K) :
    b.brush.reserve x ∈ Icc (0.1 * slipAim o.f) (10 * slipAim o.f) ∧
    b.brush.χ x ∈ Icc (0.99 : K) 1.01 := by
  have s := b.slip_gap
  have r := b.reserve_gap x
  unfold slipAim spacing at s
  unfold spacing at r
  unfold Brush.χ slipAim
  -- Compare at scale d^(slot 625).
  change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
  ksolve (dial := o.small) [s,r]

theorem reserve_pos (x : K) : 0 < b.brush.reserve x :=
  lt_of_lt_of_le (mul_pos (by karith) (o.positive _)) (b.ratios x).1.1

omit [ArcTheory] [IntegrationTheory] in
theorem reads_reserve {x : K} {xr : Hy ℝ} (hx : Reads x xr) :
    Reads (b.brush.reserve x) (b.source.reserve xr) :=
  (b.reads_beta hx).sub
    (b.alpha.1.mul (b.reads_cost_gain (b.cut_ok x) (b.reads_cut hx)).1)

theorem reads_chi {x : K} {xr : Hy ℝ} (hx : Reads x xr) :
    Reads (b.brush.χ x) (b.source.χ xr) :=
  b.slip.1.div (b.reads_reserve hx) (b.reserve_pos x).ne'

/-- Global rendering of the band. -/
theorem models_band : Models b.brush.band.values b.source.band.values := by
  intro x _ xr hx
  exact b.alpha.1.pair ((b.reads_beta hx).pair (b.slip.1.pair
    ((b.reads_chi hx).pair ((b.reads_cut hx).pair (b.reads_reserve hx)))))

theorem reads_pace {x : K} {xr : Hy ℝ} (hx : Reads x xr) :
    Reads (b.brush.pace x) (b.source.pace xr) :=
  ((b.reads_chi hx).mul b.alpha.1).div
    (b.reads_cost_gain (b.cut_ok x) (b.reads_cut hx)).2
    (lt_of_lt_of_le (by karith) (o.guide (b.cut_ok x)).gain.1).ne'

theorem pace_mem (x : K) : b.brush.pace x ∈ Icc (0.5 : K) 0.7 := by
  have h : o.pnd.gain (b.brush.cut x) ∈ Icc _ _ := (o.guide (b.cut_ok x)).gain
  change 0.5 ≤ b.brush.χ x * b.brush.α / o.pnd.gain (b.brush.cut x) ∧
    b.brush.χ x * b.brush.α / o.pnd.gain (b.brush.cut x) ≤ 0.7
  ksolve [h.1,h.2,(b.ratios x).2.1,(b.ratios x).2.2,b.alpha_mem.1,b.alpha_mem.2]

end

end Bed

section
omit [Request] [Design] [Block]
variable {x y : K} {p : ℝ}

theorem low_of_le (hl : Low p x) (hx : 0 ≤ x) (h : x ≤ y) : Low p y :=
  hl.of_abs_le (by rw [abs_of_nonneg hx]; exact h.trans (le_abs_self _))

theorem price_sandwich (hp : ExactPrice p x) (hx : 0 < x)
    (lo : x ≤ 10*y) (hi : y ≤ 10*x) : ExactPrice p y := by
  have pos : 0 ≤ y := by karith [hx,lo]
  refine ⟨?_,?_⟩
  · exact (((Price.ofNat 10).mul hp.price).mono (zero_add p).ge).of_le pos hi
  · intro h
    exact low_of_le hp.low hx.le lo (((Price.ofNat 10).mul_high h).mono (zero_add p).ge)

theorem price_compact (lo : 0.1 ≤ x) (hi : x ≤ 10) : ExactPrice 0 x :=
  price_sandwich .one zero_lt_one (by karith [lo]) (by karith [hi])

/-- Price exponents unchanged by an ordinary numerical factor. -/
theorem price_mul (hx : Price 0 x) (hy : Price p y) : Price p (x * y) :=
  (hx.mul hy).mono (zero_add p).ge

end

namespace Bed

variable {o : Ground} (b : Bed o)

/-! ## Width -/

theorem reserve_width [ArcTheory] [IntegrationTheory] (x : K) :
    ExactPrice (o.fee 625) (b.brush.reserve x) := by
  have r := (b.ratios x).1
  unfold slipAim at r
  exact price_sandwich (o.exact_fee _) (o.positive _) (by karith [r.1]) r.2

theorem gain_width (x : K) : ExactPrice 0 (o.pnd.gain (b.brush.cut x)) :=
  let g := (o.guide (b.cut_ok x)).gain
  price_compact (le_trans (by karith) g.1) (g.2.trans (by karith))

section
variable [ArcTheory] [ElemTheory]

theorem fair_cut (x : K) : FairZ (o.fee 626) x b.brush.cut := by
  have p : Price 0 (4*o.f.w) := price_mul (Price.ofNat 4) (o.price0 _)
  exact (fair_clip (show -(4*o.f.w) ≤ 4*o.f.w by karith [o.w_pos]) o.w_pos
    (o.nn 620) p.neg p (o.price0 _) (o.low _) x).mono
      (by rarith [o.gap 620 626, o.nn 620])

variable [IntegrationTheory]

theorem width (x : K) :
    Hol b.brush.band.values (disc (o.fee 626.4) x) ∧
    Hol b.brush.pace (disc (o.fee 626.4) x) := by
  let D := disc (o.fee 626.4) x
  have cut := Rooted.of_fair (b.fair_cut x)
  have cc := o.cost_hol (b.cut_ok x)
  have sub : 2 * o.fee 626 + o.fee 607 ≤ o.fee 626.4 := by
    rarith [o.gap 626 626.4,o.nn 626,o.step 607 626]
  have base : Hol (fun y => b.brush.α * o.pnd.cost (b.brush.cut y)) D :=
    (Hol.const _).mul ((cut.chainHol cc.1 (o.nn _)).mono (disc_anti sub))
  have β : Hol b.brush.β D := by
    let u y := b.brush.cut y / spacing o.f
    have hu : Rooted (o.fee 626 + o.fee 626) x u :=
      cut.div_const (o.nn _) (o.low _)
    have shr : 2*(o.fee 626 + o.fee 626)+0 ≤ o.fee 626.4 := by
      rarith [o.gap 626 626.4,o.nn 626]
    have m := hol_mark le_rfl b.c b.brush.petal (u x)
    have s := fair_shade le_rfl b.c (u x)
    exact ((hu.chainHol m le_rfl).mono (disc_anti shr)).add
      (((Hol.const (1 : K)).sub ((hu.chainHol s.hol le_rfl).mono (disc_anti shr))).mul
        (base.add (.const b.brush.slip)))
  have reserve : Hol b.brush.reserve D := β.sub base
  have χ : Hol b.brush.χ D :=
    (Hol.const _).div reserve (fun y _ => b.reserve_width y)
  constructor
  · exact (Hol.const _).pair (β.pair ((Hol.const _).pair
      (χ.pair ((cut.hol.mono (disc_anti (o.step 626 626.4))).pair reserve))))
  · exact (χ.mul (.const _)).div
      ((cut.chainHol cc.2 (o.nn _)).mono (disc_anti sub))
      (fun y _ => b.gain_width y)

/-- The band is clean even at inactive labels. -/
theorem clean : b.brush.band.Clean o.f o.dw where
  uniform := ⟨⟨_, b.models_band⟩, fun x => (b.width x).1⟩
  cut x := (b.cut_range x).trans
    (le_trans (by karith [o.w_pos]) o.bounds.2.1)
  α _ := b.alpha_mem
  χ x := (b.ratios x).2
  reserve x := (b.ratios x).1

theorem fair_pace (x : K) : FairZ (o.fee 626.4) x b.brush.pace := by
  refine ⟨o.nn _, (b.width x).2, fun y _ => ?_⟩
  have h := b.pace_mem y
  exact (price_unit ⟨le_trans (by karith) h.1,h.2.trans (by karith)⟩).mono
    (neg_nonpos.mpr (o.nn _))

end

/-! ## Active buds -/

/-- A label glued to snapped coefficients throughout its disc. -/
structure Glued (x : K) : Prop where
  active : b.brush.band.Active o.f o.i o.dw x
  snapped : IntK (b.brush.β x / tileStep K.pi b.p)

namespace Glued

variable {b} {x y : K}

theorem cut (h : b.Glued x) : b.brush.cut x = x :=
  (h.active x mem_disc_self).1

theorem fixed (h : b.Glued x) (hy : y ∈ disc (o.fee 626.5) x) :
    b.brush.β y = b.brush.β x :=
  (h.active y hy).2.2.1

theorem through (h : b.Glued x) (hy : y ∈ disc (o.fee 626.5) x) : b.Glued y := by
  constructor
  · intro z hz
    obtain ⟨cut,_,fixed,_,etc⟩ := h.active z (disc_subset hy hz)
    exact ⟨cut,rfl,fixed.trans (h.fixed hy).symm,rfl,etc⟩
  · rw [h.fixed hy]
    exact h.snapped

theorem stretch (h : b.Glued x) :
    o.f.stretch o.i b.brush.band x = b.brush.pace x := by
  unfold Brush.pace
  rw [h.cut]
  rfl

theorem align {a : Coord K} (h : b.Glued (a.1 2)) :
    o.f.align o.i b.brush.band a = b.brush.align a := by
  change (a.1,o.i.hinge + o.f.stretch o.i b.brush.band (a.1 2) * a.2) = _
  rw [h.stretch]
  rfl

end Glued

/-- Inside a bud's plateau. -/
theorem plateau {x y : K} (hy : Bud b.c y)
    (r : |x / spacing o.f - y| ≤ 0.39) (cut : b.brush.cut x = x) :
    b.brush.β x = b.brush.petal y := by
  have m := mark_eq hy le_rfl (r.trans (by karith)) b.brush.petal
  have s := shade_one hy le_rfl (r.trans (by karith))
  change pen.mark b.c 0.4 b.brush.petal (b.brush.cut x / spacing o.f) +
    (1 - pen.shade b.c 0.4 (b.brush.cut x / spacing o.f)) * _ = _
  rw [cut, m, s, one_mul, sub_self, zero_mul, add_zero]

/-- Our transverse mask uses this smaller taper (.33), leaving
room for gluing on a whole disc. -/
theorem glued [ArcTheory] [IntegrationTheory] {x : K} (hx : |x| ≤ 2 * o.f.w)
    (shade : pen.shade b.c 0.33 (x / spacing o.f) ≠ 0) : b.Glued x := by
  let y := pen.bud b.c (x / spacing o.f)
  have hy : Bud b.c y := bud_ok ..
  have r : |x / spacing o.f - y| < 0.33 := shade_cut shade
  have cut := b.cut_id (hx.trans (by karith [o.w_pos]))
  have xβ := b.plateau hy (r.le.trans (by karith)) cut
  constructor
  · intro z hz
    have near : High (o.fee 626) (z-x) :=
      (mem_disc.mp hz).mono (o.step 626 626.5)
    have dx : |z-x| ≤ o.f.w :=
      (o.tiny near).le.trans o.bounds.1
    have id := b.cut_id (x := z) (by
      karith [dx, hx, abs_sub_abs_le_abs_sub z x, o.w_pos])
    have scaled : High (o.fee 626) (20 * |z-x|) :=
      ((Price.ofNat 20).mul_high near.abs).mono (zero_add _).ge
    have gap : |z / spacing o.f - x / spacing o.f| ≤ 0.05 := by
      rw [← sub_div, abs_div, abs_of_pos o.spacing_pos, div_le_iff₀ o.spacing_pos]
      have e : |20 * (|z-x|)| < spacing o.f := o.tiny scaled
      karith [abs_lt.mp e]
    have zβ := b.plateau hy (by
      karith [gap, r, abs_sub_le (z / spacing o.f) (x / spacing o.f) y]) id
    refine ⟨id,rfl,zβ.trans xβ.symm,rfl,?_,?_⟩
    · change _ = b.brush.reserve z
      unfold Brush.reserve
      rw [id]
      rfl
    · exact div_mul_cancel₀ _ (b.reserve_pos z).ne'
  · rw [xβ]
    exact (b.petal (b.nearby (x := x) (by
      rw [cut]
      exact r.le.trans (by karith))).2 hy).1

/-! ## Prices of the coefficients -/

theorem alpha_price : Price 0 b.brush.α :=
  (Price.ofNat 2).of_abs_le (b.alpha_abs.trans (le_abs_self _))

theorem beta_price [ArcTheory] [IntegrationTheory] (x : K) : Price 0 (b.brush.β x) := by
  have c : o.pnd.cost (b.brush.cut x) ∈ Icc (0 : K) 1 :=
    Icc_subset_Icc (by karith) (by karith) (o.guide (b.cut_ok x)).cost
  have r := (b.reserve_width x).price.mono (o.nn _)
  have e : b.brush.reserve x + b.brush.α * o.pnd.cost (b.brush.cut x) = b.brush.β x :=
    sub_add_cancel _ _
  exact e ▸ r.add (price_mul b.alpha_price (price_unit c))

theorem comb_price : ExactPrice (-b.r.stitch) b.brush.comb := by
  have m := b.order.bids.mesh.2.inv
  have err : Price 0 (b.p.mesh⁻¹ - b.brush.comb) :=
    (period_fee.low.inv.mono neg_zero.ge).of_abs_le
      (b.comb.2.2.trans (le_abs_self _))
  have tiny := err.high (neg_neg_of_pos (b.pitch_pos.trans b.pitch_stitch))
  rw [← sub_sub_cancel b.p.mesh⁻¹ b.brush.comb]
  exact ⟨m.price.sub tiny.price, m.low.sub tiny⟩

/-! ## Mesh -/

abbrev side (e : Bool) (v : K) := b.brush.half e (b.G v)

theorem knit_add (l k : Launch K) : b.brush.knit (l+k) = b.brush.knit l + b.brush.knit k :=
  smul_add _ _ _

theorem grid [ArcTheory] (e : Bool) (v : K) (l : Launch K) :
    (b.side e v).bare.Grid b.r l := by
  have mesh : (b.side e v).bare.shot.mesh l = b.brush.comb • 1 := by
    ext i j
    change difZ (fun k => b.brush.comb • k) l (Pi.single j 1) i = _
    rw [HolAt.id.difZ_const_smul, difZ_id, Pi.smul_apply, Matrix.smul_apply,
      Pi.single_apply, Matrix.one_apply]
  constructor
  · rw [mesh]
    exact (b.comb_price.price.smul Price.one).mono (by rarith [b.ask_pos])
  · rw [mesh, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact (b.comb_price.low.pow 3).mono (by push_cast; rarith [b.ask_pos])
  · intro d _
    rw [mesh, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact b.knit_add l d

theorem thread [ArcTheory] (e : Bool) (v : K) (l : Launch K) :
    Half.Thread b.r (fun t => (b.side e t).bare) v l where
  knit {d} hd := by
    have h (z : K × Launch K) : (b.side e z.1).bare.knit z.2 = b.brush.comb • z.2 :=
      rfl
    rw [funext h]
    rw [HolAt.id.snd.difZ_const_smul, HolAt.id.difZ_snd, difZ_id]
    exact (b.comb_price.price.smul hd.snd).mono (by rarith [b.ask_pos])
  fine {d} _ := by
    change Price _ (difZ (fun _ => (0 : K)) (v,l) d)
    rw [difZ_const]
    exact .zero

/-! ## Phase periods -/

abbrev theta : Launch K → K := b.brush.paint.theta

theorem theta_eq (l : Launch K) :
    b.theta l = (b.brush.α*l 0 + b.brush.β (l 2)*l 1) / b.p.tau :=
  rfl

theorem tile_jump (l : Launch K) (t z : K) :
    b.brush.band.tile (l + Turnover.jump t z) =
      b.brush.band.tile l + (b.brush.α*t + b.brush.β (l 2)*z) := by
  change b.brush.α * (l 0+t) + b.brush.β (l 2+0)*(l 1+z) =
    (b.brush.α * l 0 + b.brush.β (l 2)*l 1) + _
  rw [add_zero,mul_add,mul_add]
  exact add_add_add_comm ..

theorem theta_jump (l : Launch K) (t z : K) :
    b.theta (l + Turnover.jump t z) - b.theta l =
      (b.brush.α*t + b.brush.β (l 2)*z) / b.p.tau := by
  change b.brush.band.tile _ / b.p.tau - b.brush.band.tile l / b.p.tau = _
  rw [b.tile_jump, ← sub_div, add_sub_cancel_left]

theorem Glued.period {b : Bed o} {l : Launch K} (h : b.Glued (l 2)) {t z : K}
    (ht : Forge.loop t) (hz : Forge.loop z) :
    IntK (b.theta (l + Turnover.jump t z) - b.theta l) := by
  have part {a r : K} (ha : IntK (a / tileStep K.pi b.p)) (hr : Forge.loop r) :
      IntK (a*r / b.p.tau) := by
    rw [← div_mul_cancel₀ b.p.tau period_pos.ne', ← div_mul_div_comm]
    exact ha.mul hr
  rw [b.theta_jump, add_div]
  exact (part b.alpha.2.1 ht).add (part h.snapped hz)

theorem comb_period {t : K} (ht : Forge.loop t) : IntK (b.brush.comb*t) := by
  have h := b.comb.2.1.mul ht
  unfold combStep at h
  rw [div_mul_div_comm, inv_mul_cancel₀ period_pos.ne', div_one] at h
  exact h

theorem slip_period {z : K} (hz : Forge.loop z) :
    IntK (b.p.ratio * (b.brush.slip*z)) := by
  have h := b.slip.2.1.mul hz
  unfold slipStep at h
  rw [div_mul_div_comm, div_mul_cancel₀ _ period_pos.ne', div_inv_eq_mul, mul_comm] at h
  exact h

theorem base_jump (l : Launch K) (t z : K) :
    b.brush.band.base (l + Turnover.jump t z) = b.brush.band.base l - b.brush.slip*z := by
  change -(b.brush.slip * (l 1+z)) = -(b.brush.slip * l 1) - _
  rw [mul_add,neg_add,sub_eq_add_neg]

/-- Phase periods are independent of the metric and side. -/
theorem return_period (e e' : Bool) (g g' : Background K)
    {l : Launch K} (h : b.Glued (l 2)) {t z : K} (ht : Forge.loop t) (hz : Forge.loop z) :
    Return b.p.ratio (b.brush.half e g) (b.brush.half e' g') l (l + Turnover.jump t z) where
  theta := h.period ht hz
  knit j := by
    change IntK (b.brush.knit (l + _) j - b.brush.knit l j)
    rw [b.knit_add, Pi.add_apply, add_sub_cancel_left]
    fin_cases j
    · exact b.comb_period ht
    · exact b.comb_period hz
    · change IntK (b.brush.comb*0)
      rw [mul_zero]
      exact .zero
  mask := by
    change IntK ((b.p.ratio * b.brush.band.base (l+_) + 0) -
      (b.p.ratio * b.brush.band.base l + 0))
    rw [add_sub_add_right_eq_sub, b.base_jump, mul_sub, sub_right_comm, sub_self, zero_sub]
    exact (b.slip_period hz).neg

/-! ## Global widths and rendering from the spool -/

theorem metric_width (v : K) : UniformZ b.u (b.G v) :=
  b.order.width.fix_fst v

theorem fine_tau : Fine (bid b.r) b.stock.pigment.tau :=
  ⟨_, _, b.order.label.tau, b.order.bids.tau.2, b.pitch_pos,
   b.bid_ask.trans b.ask_pitch.le⟩

/- For the following platform proof, keep the spool generic when
comparing fields of packets and bare halves (reduces unfolding in
private imports too). -/

private theorem blank_platform (line : K → Coord K → Vec4 K) (spool : K → Spool K)
    (pos : UniformZ (ask b.r) (fun z : K × Coord K =>
      (b.brush.blank (line z.1) (spool z.1)).fly.win.pos z.2))
    (w : Spool.Wide (bid b.r) spool) :
    Half.Platform b.r (fun v => (b.brush.blank (line v) (spool v)).fly.bare) := by
  unfold Spool.Wide at w
  have fringe := w.snd.snd.snd
  have dep := fringe.snd.snd.snd.snd
  exact {
    tau := fun _ _ => rfl
    guide_q := w.fst.lifts
    guide_lead := w.snd.fst.lifts
    guide_j := w.snd.snd.fst.lifts
    tile := fringe.fst
    base := fringe.snd.fst
    tilt := fringe.snd.snd.fst
    focus := dep.fst
    bias := fringe.snd.snd.snd.fst
    pos := pos
    q := dep.snd.fst.mono' b.bid_ask
    p := dep.snd.snd.mono' b.bid_ask
    knit := (UniformZ.const b.brush.comb).ksmul UniformZ.id.snd
    fine := .const 0
  }

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [SpoolTheory]

/-- Platform from the spool and a width check on the window. -/
theorem platform (e : Bool)
    (pos : UniformZ (ask b.r) (fun z : K × Coord K => (b.side e z.1).win.pos z.2)) :
    Half.Platform b.r (fun v => (b.side e v).bare) :=
  b.blank_platform (fun v => b.brush.f.lineAt (b.brush.beam e) (b.G v))
    (fun v => b.brush.f.spool b.brush.i e (b.G v) b.brush.band) pos
    ((o.strung.usable o.i e).global b.order.cycle b.clean b.room b.order.width)

abbrev rawSide (e : Bool) (g : Hy (Background ℝ)) : Hy (Half ℝ) :=
  b.source.rawHalf e g

theorem bare_render (e : Bool) (v : K) (g : Hy (Background ℝ))
    (model : Models (b.G v) g)
    (pos : Models (b.side e v).win.pos (b.rawSide e g).win.pos) :
    (b.side e v).bare.BareRender (b.rawSide e g).bare := by
  have scale : Finisher.ReadsScale o.f.scaleData b.source.f.scaleData :=
    ⟨b.order.label.m.pow _, b.order.label.d.pow _, b.order.label.d.pow _⟩
  have packet := finisher_completes o.strung (b.season v)
    (b.metric_width v) b.room b.clean b.fine_tau b.order.label.pendant
      b.models_band model scale e
  exact {
    hit := .of_forall rfl
    tau := b.order.label.tau
    port := b.order.label.d.pow _
    window := b.order.label.tau
    origin := .zero
    metric := model
    pos := pos
    guide_q := fun _ h _ hx => (packet h hx).fst
    guide_lead := fun _ h _ hx => (packet h hx).snd.fst
    guide_j := fun _ h _ hx => (packet h hx).snd.snd.fst
    tile := fun _ h _ hx => (packet h hx).snd.snd.snd.fst
    base := fun _ h _ hx => (packet h hx).snd.snd.snd.snd.fst
    tilt := fun _ h _ hx => (packet h hx).snd.snd.snd.snd.snd.fst
    bias := fun _ h _ hx => (packet h hx).snd.snd.snd.snd.snd.snd.fst
    focus := fun _ h _ hx => (packet h hx).snd.snd.snd.snd.snd.snd.snd.fst
    q := fun _ h _ hx => (packet h hx).snd.snd.snd.snd.snd.snd.snd.snd.fst
    p := fun _ h _ hx => (packet h hx).snd.snd.snd.snd.snd.snd.snd.snd.snd
    knit := fun _ _ _ hx => b.comb.1.smul hx
    fine := fun _ _ _ _ => .zero
  }

omit [ArcTheory] [IntegrationTheory] [ElemTheory] [SpoolTheory] in
theorem roll_uniform (e : Bool)
    (platform : Half.Platform b.r (fun v => (b.side e v).bare)) :
    UniformZ (cleared b.r) (b.brush.paint.roll e) := by
  have tile : UniformZ (bid b.r) b.brush.band.tile := platform.tile.fix_fst 0
  change UniformZ _ (fun l => (Wing.sign e : K) * (b.brush.band.tile l / b.p.tau))
  simp only [div_eq_mul_inv]
  exact ((UniformZ.const _).mul' (tile.mul' (.const _))).mono'
    (b.bid_ask.trans b.ask_cleared)

end Bed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden
