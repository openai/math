module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Canvas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRGeometryGlideTheatreFade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock.API

/-!
# Displaying through windows

Proof of `CanvasTheory`. Using static
inverse-chart geometry (`Grain`), construct the depth and post fields
as images of paint through well-conditioned windows. Include a
spectator variable so the width conclusion also covers variation in
the metric. This is a normalization and quantitative-width step for
the beam apertures in ADS rgeo; we organize it via the coherent-chart
push of `Hammock`.

We also show global stability of the clearance (even where there
is no beam representative), and the inner gradient law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Canvas
open scoped KSolve

open Ultra Filter Set ZoomCalc AxK DSL Forge
open Geod hiding fee
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Matrix ZoomCalc.Fast

-- In chart calculations we use launches only through the API.

attribute [local irreducible] Forge.fly Forge.chart difZ iterZ

variable [Request] [Design] [Block] [Zoom]
variable {f : Forge K} {dw : ℝ} {C E : K} (H : f.Strung dw C E)
  {i : Beam} {g g' : Background K} {a b : Coord K}

section

include H in
lemma nonneg : 0 ≤ dw := by
  rcases H.now with (rfl|rfl) <;> norm_num

include H in
lemma fee_nonneg (q : ℚ) : 0 ≤ fee dw q :=
  mul_nonneg (nonneg H) (Nat.cast_nonneg _)

/-! ## Strips

A `wash` turns on over a quarter `d`. A strip uses one at each
end.
-/

section
variable {A : Type} [Field A] (S : A → A)

def wash (d x : A) := S (4*(x/d))

def strip (d l r x : A) := wash S d (x-l) * wash S d (r-x)

def crop (d l r x : A) := strip S d l r x * x

end

local notation "S" => K.smoothTransition

section
omit [Request] [Design] [Block]

lemma transition_bound (x : K) : S x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg x, K.smoothTransition.le_one x⟩

lemma unit_mul {x y : K} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x*y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

lemma wash_bound (d x) : wash S d x ∈ Icc 0 1 := transition_bound _

lemma strip_bound (d l r x) : strip S d l r x ∈ Icc 0 1 :=
  unit_mul (wash_bound ..) (wash_bound ..)

variable {d l r x : K} (hd : 0 < d)
include hd

lemma wash_zero (hx : x ≤ 0) : wash S d x = 0 :=
  K.smoothTransition.zero_of_nonpos (by ksolve [hd, hx])

lemma wash_full (hx : d/4 ≤ x) : wash S d x = 1 :=
  K.smoothTransition.one_of_one_le (by ksolve [hd, hx])

lemma strip_support (hx : strip S d l r x ≠ 0) : x ∈ Icc l r := by
  constructor
  · by_contra! h
    exact hx (by rw [strip, wash_zero hd (sub_nonpos.mpr h.le), zero_mul])
  · by_contra! h
    exact hx (by rw [strip, wash_zero hd (sub_nonpos.mpr h.le), mul_zero])

lemma strip_full (hx : x ∈ Icc (l + d/4) (r - d/4)) : strip S d l r x = 1 := by
  rw [strip, wash_full hd (by ksolve [hx.1]), wash_full hd (by ksolve [hx.2]), one_mul]

lemma crop_mem (h : 0 ∈ Icc l r) (x) : crop S d l r x ∈ Icc l r := by
  by_cases e : strip S d l r x = 0
  · rwa [crop, e, zero_mul]
  obtain ⟨h1,h2⟩ := strip_bound d l r x
  simpa only [crop, mul_zero, add_zero, smul_eq_mul] using
    convex_Icc l r (strip_support hd e) h h1 (sub_nonneg.mpr h2) (add_sub_cancel ..)

lemma crop_full (hx : x ∈ Icc (l + d/4) (r - d/4)) : crop S d l r x = x := by
  rw [crop, strip_full hd hx, one_mul]

lemma wash_lip (x y) : |wash S d x - wash S d y| ≤ 400*|x-y|/d :=
  (K.smoothTransition.lip ..).trans (by ksolve [hd])

end

section
omit [Request] [Design] [Block]
variable {p : ℝ}

lemma divide {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    {g : X → K} (h : UniformZ p g) (c : K) :
    UniformZ p (fun x => g x / c) := by
  simpa only [div_eq_mul_inv] using h.mul' (UniformZ.const (c⁻¹))

variable [ElemTheory] {d : K} (hd : Low p d)
include hd

lemma wash_width : UniformZ p (wash S d) := by
  refine UniformZ.smoothTransition.comp ((UniformZ.const 4).mul' (divide .id d)) ?_
  intro x y (hy : High p (y - x))
  change High 0 (4*(y/d) - 4*(x/d))
  rw [← mul_sub, ← sub_div, mul_comm]
  simpa using (hy.div hd).mul_price (Price.ofNat 4)

lemma wash_left (l : K) : UniformZ p (fun x => wash S d (x-l)) := by
  simpa only [sub_eq_add_neg] using (wash_width hd).translate (-l)

lemma wash_right (r : K) : UniformZ p (fun x => wash S d (r-x)) := by
  refine (wash_width hd).comp ((UniformZ.const r).sub' .id) ?_
  intro x y (hy : High p (y-x))
  change High p (r-y - (r-x))
  rw [sub_sub_sub_cancel_left, ← neg_sub y x]; exact hy.neg

lemma strip_width (l r : K) : UniformZ p (strip S d l r) :=
  (wash_left hd l).mul' (wash_right hd r)

lemma crop_width (l r : K) : UniformZ p (crop S d l r) :=
  (strip_width hd l r).mul' .id

end

/-! ## Shoulders -/

section
include H

lemma shoulder_eq : f.shoulder = fun t =>
    wash S f.toe (f.dial.1.1 - 1.5*f.toe - t) +
    wash S f.toe (t - (f.dial.1.2 + 1.5*f.toe)) := by
  funext t
  unfold shoulder wash
  congr 3 <;> ksolve [toe_pos H]

omit H in
lemma shoulder_nonneg (t : K) : 0 ≤ f.shoulder t :=
  add_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

lemma shoulder_zero {t : K}
    (ht : t ∈ Icc (f.dial.1.1 - 1.5*f.toe) (f.dial.1.2 + 1.5*f.toe)) :
    f.shoulder t = 0 := by
  simp only [shoulder_eq H, wash_zero (toe_pos H) (sub_nonpos.mpr ht.1),
    wash_zero (toe_pos H) (sub_nonpos.mpr ht.2), add_zero]

lemma shoulder_lt {t : K} (ht : f.shoulder t < 1) :
    t ∈ Icc (f.dial.1.1 - (5/2)*f.toe) (f.dial.1.2 + (5/2)*f.toe) := by
  simp only [shoulder_eq H] at ht
  constructor
  · by_contra! h
    rw [wash_full (toe_pos H) (by ksolve [toe_pos H, h])] at ht
    exact ht.not_ge (le_add_of_nonneg_right (wash_bound ..).1)
  · by_contra! h
    rw [wash_full (toe_pos H) (x := t - _) (by ksolve [toe_pos H, h])] at ht
    exact ht.not_ge (le_add_of_nonneg_left (wash_bound ..).1)

lemma shoulder_lip (t u) : |f.shoulder t - f.shoulder u| ≤ 800*|t-u| / f.toe := by
  simp only [shoulder_eq H]
  rw [add_sub_add_comm]
  apply (abs_add_le ..).trans
  refine (add_le_add (wash_lip (toe_pos H) ..) (wash_lip (toe_pos H) ..)).trans ?_
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_right, abs_sub_comm u t]
  exact le_of_eq (by ring)

lemma shoulder_width [ElemTheory] : UniformZ (fee dw 612) f.shoulder := by
  rw [shoulder_eq H]
  have h : Low (fee dw 612) f.toe := (charge H 612).low
  exact (wash_right h _).add' (wash_left h _)

end

/-! ## Aperture depth in the cylinder -/

section
include H

lemma bottom_abs (j) : |f.bottom j| ≤ 1.25*f.w := by
  cases j <;> simp only [bottom] <;> ksolve [w_pos H]

lemma range_unit : f.range ≤ 1 := by
  unfold Forge.range; ksolve (dial := dial H) []

lemma border_le (i : Beam) (x) : f.border i x / f.w ≤ 2 := by
  unfold border
  ksolve [bottom_abs H i.copy, w_pos H, sq_nonneg (2*x - f.w - f.bottom i.copy)]

lemma hue_le (i : Beam) (a) : f.hue i a ≤ 2 :=
  (sub_le_self _ (mul_nonneg (by norm_num) (shoulder_nonneg _))).trans (border_le H ..)

lemma active (h : -6 ≤ f.hue i a) : |a.1 2| ≤ 10*f.w ∧ f.apron a := by
  unfold hue at h
  have hx : |a.1 2| ≤ 10*f.w := by
    unfold border at h
    ksolve [h, shoulder_nonneg (f := f) a.2, bottom_abs H i.copy, w_pos H]
  refine ⟨hx, hx.trans ?_, shoulder_lt H ?_⟩
  · unfold w Forge.range; ksolve (dial := dial H) []
  · ksolve [h, border_le H i (a.1 2)]

lemma border_lip (i : Beam) {x y} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |f.border i x / f.w - f.border i y / f.w| ≤ 10*|x-y|/f.w^2 := by
  have e : f.border i x / f.w - f.border i y / f.w =
      (f.w + f.bottom i.copy - x - y)*(x-y)/f.w^2 := by unfold border; ring
  rw [e, abs_div, abs_of_nonneg (sq_nonneg f.w), abs_mul]
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (sq_nonneg _)
  have h : f.w ≤ 1 := by unfold w; ksolve (dial := dial H) []
  ksolve [h, bottom_abs H i.copy, hx, hy]

lemma hue_lip [GenericTheory] (i : Beam) (ha : |a.1 2| ≤ 2) (hb : |b.1 2| ≤ 2) :
    |f.hue i a - f.hue i b| ≤ size (a-b)/f.d ^ s 621 := by
  unfold hue
  rw [sub_sub_sub_comm, ← mul_sub]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 10)]
  apply (add_le_add (border_lip H i ha hb) (mul_le_mul_of_nonneg_left (shoulder_lip H ..)
    (by norm_num))).trans
  unfold w toe
  ksolve (dial := dial H) [launch_gap a b 2, time_gap a b]

omit H in
lemma hue_turn (i : Beam) (a z) : f.hue i (a + Forge.rot z) = f.hue i a := by
  simp only [hue, turn_width, turn_time]

end

section
omit [Request] [Design] [Block]
variable {x y : K}

lemma retire_zero (hx : x ≤ -5) : retire x = -5 := by
  rw [retire, K.smoothTransition.zero_of_nonpos (by ksolve [hx]), mul_zero, add_zero]

lemma retire_keeps (hx : -4 ≤ x) : retire x = x := by
  rw [retire, K.smoothTransition.one_of_one_le (by ksolve [hx])]
  ring

lemma retire_bound (hx : x ≤ 2) : retire x ∈ Icc (-5) 2 := by
  rcases le_total x (-5) with h|h
  · rw [retire_zero h]; exact left_mem_Icc.mpr (by norm_num)
  obtain ⟨hl,hr⟩ := transition_bound (5+x)
  unfold retire
  constructor <;> ksolve [hl,hr,h,hx]

lemma retire_three (hx : -3 ≤ retire x) : -3 ≤ x := by
  obtain ⟨hl,hr⟩ := transition_bound (5+x)
  unfold retire at hx
  ksolve [hl,hr,hx]

lemma retire_lip' (hx : x ≤ 2) (h : y ≤ x) :
    |retire x - retire y| ≤ 1000*|x-y| := by
  rcases le_total x (-5) with l|l
  · rw [retire_zero l, retire_zero (h.trans l)]
    ksolve []
  obtain ⟨hl,hr⟩ := transition_bound (5+y)
  unfold retire
  ksolve [l,hx,h,hl,hr,K.smoothTransition.lip (5+x) (5+y)]

lemma retire_lip (hx : x ≤ 2) (hy : y ≤ 2) : |retire x - retire y| ≤ 1000*|x-y| := by
  rcases le_total y x with l|l
  · exact retire_lip' hx l
  · rw [abs_sub_comm, abs_sub_comm x]
    exact retire_lip' hy l

lemma see_launch {p} {m : K → K} (hw : UniformZ p m) (j : Fin 3) :
    UniformZ p (fun a : Coord K => m (a.1 j)) :=
  hw.comp (.apply UniformZ.id.fst j) (fun _ _ h => (High.fst h).apply j)

end

/-! ## Width on the entire cylinder -/

section
variable [ElemTheory] (i : Beam)
include H

lemma hue_width : UniformZ (fee dw 627) (f.hue i) := by
  have h : UniformZ (fee dw 627) (fun a : Coord K => a.1 2) := .apply UniformZ.id.fst _
  exact (divide (divide ((h.sub' (.const (f.bottom i.copy))).mul'
      ((UniformZ.const f.w).sub' h)) f.w) f.w).sub'
    ((UniformZ.const 10).mul' ((shoulder_width H).mono'
      (by unfold fee; price [nonneg H])).pre_snd)

variable [GenericTheory]

/-- The hue argument can have large variation on a fee-disc if the
transverse label is completely unbounded. But then the cutoff
vanishes throughout that disc. -/
lemma tint_width (c : K) (hc : c ≤ 6) :
    UniformZ (fee dw 627) (fun a => S (c + f.hue i a)) := by
  have h := (UniformZ.const c).add' (hue_width H i)
  have u := UniformZ.smoothTransition
  refine ⟨u.lifts.comp h.lifts (mapsTo_univ ..), fun a => ?_⟩
  by_cases e : ∃ b ∈ disc (fee dw 627) a, -6 ≤ f.hue i b
  · obtain ⟨b, hb, hb'⟩ := e
    rw [← disc_eq hb]
    refine (u.hol (c + f.hue i b)).comp (h.hol b) ?_
    intro k hk
    change High 0 (c + f.hue i k - (c + f.hue i b))
    rw [add_sub_add_left_eq_sub]
    have bx : |b.1 2| ≤ 1 := (apron_runs H (active H hb').2).1.trans (range_unit H)
    have sk := high_size.mpr hk
    have kx : |k.1 2| ≤ 2 := by
      ksolve (dial := dial H) [bx, launch_gap k b 2, sk.abs_lt (charge H 627).low]
    apply ((sk.div (charge H 621).low).mono (by unfold fee; price [nonneg H])).of_abs_le
    exact (hue_lip H i kx (bx.trans (by norm_num))).trans (le_abs_self _)
  · refine (Hol.const 0).congr fun b hb => ?_
    have : f.hue i b < -6 := not_le.mp fun he => e ⟨b,hb,he⟩
    exact (K.smoothTransition.zero_of_nonpos (by ksolve [hc, this])).symm

lemma post_width {m} (hw : UniformZ (fee dw 627) m) :
    UniformZ (fee dw 627) (f.postAt i m) := by
  unfold postAt
  simpa only [add_comm] using
    (tint_width H i 2 (by norm_num)).mul' (see_launch hw 2)

lemma dust_width : UniformZ (fee dw 627) (fun a => retire (f.hue i a)) :=
  (UniformZ.const (-5)).add' (((hue_width H i).add' (.const 5)).mul'
    (tint_width H i 5 (by norm_num)))

end

/-! ## Clamping the cylinder

This clamp will let us globalize the position map for the gallery.
It doesn't affect the labels where there's anything to display. -/

section
variable {A : Type} [Field A] (s' : A → A)

def xcrop (d : A) := crop s' d (-d) d

def tcrop (d : A) (z : Dial A) := crop s' d (z.1.1 - 3*d) (z.1.2 + 3*d)

def trim (range toe : A) (z : Dial A) (a : Coord A) : Coord A :=
  (![a.1 0, a.1 1, xcrop s' range (a.1 2)], tcrop s' toe z a.2)

end

def xcut (f : Forge K) := xcrop S f.range
def tcut (f : Forge K) := tcrop S f.toe f.dial
def clip (f : Forge K) := trim S f.range f.toe f.dial

lemma clip_def (f : Forge K) : clip f = fun a =>
    (![a.1 0, a.1 1, xcut f (a.1 2)], tcut f a.2) := rfl

section
include H

lemma xcut_bound (x) : |xcut f x| ≤ f.range :=
  abs_le.mpr (crop_mem (range_pos H) (abs_le.mp (by simpa using (range_pos H).le)) x)

variable [GenericTheory]

lemma dial_ends : f.dial.1.1 ∈ Icc (-2) (-1) ∧ f.dial.1.2 ∈ Icc 1 2 := by
  have h : size (f.dial - Dial.center) ≤ 1e-9 := H.box
  simp only [size_prod, size_k, Prod.fst_sub, Prod.snd_sub, Dial.center, max_le_iff] at h
  obtain ⟨hx,hy⟩ := h.1
  exact ⟨⟨by ksolve [hx], by ksolve [hx]⟩, by constructor <;> ksolve [hy]⟩

lemma runway_zero : 0 ∈ f.runway := by
  obtain ⟨hx,hy⟩ := dial_ends H
  exact ⟨by ksolve [hx.2, toe_pos H], by ksolve [hy.1, toe_pos H]⟩

lemma runway_bound {x} (hx : x ∈ f.runway) : |x| ≤ 3 := by
  obtain ⟨h1,h2⟩ := dial_ends H
  have : f.toe ≤ 1/3 := by unfold toe; ksolve (dial := dial H) []
  ksolve [this,h1.1,h2.2,hx.1,hx.2]

lemma tcut_mem (x) : tcut f x ∈ f.runway :=
  crop_mem (toe_pos H) (runway_zero H) x

lemma clip_run (a) : f.runs (clip f a) := ⟨xcut_bound H _, tcut_mem H _⟩

lemma clip_event (ha : f.apron a) : clip f =ᶠ[nhdsZ a] id := by
  filter_upwards [ball_event H 618 a] with b hb
  have hx : xcut f (b.1 2) = b.1 2 := by
    have : |b.1 2 - a.1 2| ≤ f.range / 4 :=
      (launch_gap b a 2).trans (hb.trans (by unfold Forge.range; ksolve (dial := dial H) []))
    apply crop_full (range_pos H)
    constructor <;> ksolve [ha.1, this]
  have ht : tcut f b.2 = b.2 := by
    have : |b.2 - a.2| ≤ f.toe / 4 :=
      (time_gap b a).trans (hb.trans (by unfold toe; ksolve (dial := dial H) []))
    exact crop_full (toe_pos H) ⟨by ksolve [ha.2.1, this], by ksolve [ha.2.2, this]⟩
  simp only [clip_def, hx, ht, id_eq]
  refine Prod.ext (funext fun j => ?_) rfl
  fin_cases j <;> rfl

lemma clip_eq (ha : f.apron a) : clip f a = a :=
  let h := of_eventually_nhdsZ (clip_event H ha); h

end

section
variable [ElemTheory]
include H

lemma xcut_width : UniformZ (fee dw 627) (xcut f) :=
  crop_width ((charge H 617.5).low.mono (by unfold fee; price [nonneg H])) ..

lemma tcut_width : UniformZ (fee dw 627) (tcut f) :=
  crop_width ((charge H 612).low.mono (by unfold fee; price [nonneg H])) ..

lemma clip_width : UniformZ (fee dw 627) (clip f) := by
  rw [clip_def]
  refine UniformZ.pair (.pi fun j => ?_) (tcut_width H).pre_snd
  fin_cases j
  · exact UniformZ.id.fst.apply 0
  · exact UniformZ.id.fst.apply 1
  · exact see_launch (xcut_width H) 2

variable [GenericTheory] [ArcTheory]

lemma clip_disc {p q : ℝ} (hp : q + fee dw 627 ≤ p) (h : High p (a-b)) :
    High q (clip f a - clip f b) := by
  have hx : Price 0 (xcut f) := price_pi_iff.mpr fun x =>
    Price.one.of_abs_le (by simpa using (xcut_bound H x).trans (range_unit H))
  have ht : Price 0 (tcut f) := price_pi_iff.mpr fun x =>
    (Price.ofNat 3).of_abs_le (by simpa using runway_bound H (tcut_mem H x))
  have hs : q ≤ 0 + p - fee dw 627 := by rwa [zero_add, le_sub_iff_add_le]
  have hz : q ≤ p := (le_add_of_nonneg_right (fee_nonneg H _)).trans hp
  refine high_prod_iff.mpr ⟨high_pi_iff.mpr (fun j => ?_),
    ((tcut_width H).high_sub ht h.snd).mono hs⟩
  fin_cases j
  · exact (h.fst.apply 0).mono hz
  · exact (h.fst.apply 1).mono hz
  · exact ((xcut_width H).high_sub hx (h.fst.apply 2)).mono hs

end

/-! ## Tags -/

/-- Plus or minus longitude slot. Together these cover simultaneous
deck ambiguity at a point. -/
def center {A : Type} [Field A] (j : Branch) : A :=
  if j = 0 then -(8/5) else 8/5

def slot {A : Type} [Field A] (s' : A → A) (j : Branch) :=
  strip s' 1 (center j - 2) (center j + 2)

def tag (f : Forge K) (i : Beam) (j : Branch) (a : Coord K) :=
  S (6 + f.hue i a) * slot S j (a.1 1)

lemma tag_bound (f : Forge K) (i j a) : tag f i j a ∈ Icc 0 1 :=
  unit_mul (transition_bound _) (strip_bound ..)

section
omit [Request] [Design] [Block]

lemma center_bound (j : Branch) : |(center j : K)| ≤ 2 := by
  unfold center; split <;> norm_num

lemma slot_cover {x : K} (hx : |x| ≤ K.pi) : ∃ j, slot S j x = 1 := by
  rcases le_total x 0 with n|p
  · refine ⟨0, strip_full zero_lt_one ?_⟩
    rw [center, ite_eq_left rfl]
    constructor <;> ksolve [hx,n,pi_hi]
  · refine ⟨1, strip_full zero_lt_one ?_⟩
    rw [center, ite_eq_right (by decide)]
    constructor <;> ksolve [hx,p,pi_hi]

end

variable {j : Branch}

include H in
lemma tag_apron (h : 1/10 < tag f i j a) : f.apron a := by
  refine (active H (i := i) ?_).2
  by_contra! e
  rw [tag, K.smoothTransition.zero_of_nonpos (by ksolve [e]), zero_mul] at h
  ksolve [h]

lemma tag_angle (h : 1/10 < tag f i j a) : |a.1 1 - center j| ≤ 2 := by
  have ht : tag f i j a ≠ 0 := (lt_trans (by norm_num) h).ne'
  obtain ⟨hl,hr⟩ := strip_support zero_lt_one (right_ne_zero_of_mul ht)
  ksolve [hl,hr]

lemma tag_cover (ha : -5 ≤ f.hue i a) :
    ∃ z j, loop z ∧ tag f i j (a + Forge.rot z) = 1 := by
  obtain ⟨z,hz,h⟩ := reduce (a.1 1) 0
  rw [sub_zero] at h
  obtain ⟨k,hk⟩ := slot_cover h
  exact ⟨z,k,hz, by
    rw [tag, turn_angle, hue_turn, hk, mul_one]
    exact K.smoothTransition.one_of_one_le (by ksolve [ha])⟩

include H in
lemma tag_width [ElemTheory] [GenericTheory] (i j) :
    UniformZ (fee dw 627) (tag f i j) :=
  (tint_width H i 6 le_rfl).mul' (see_launch
    (strip_width (ExactPrice.one.low.mono (fee_nonneg H _)) _ _) 1)

/-! ## Ground coat -/

/-- Dust in the cylinder, shifted and normalized for use as paint. -/
def ground (f : Forge K) (i : Beam) (a : Coord K) :=
  (retire (f.hue i a) + 5) / 10

section
include H

lemma ground_bound (i : Beam) (a) : ground f i a ∈ Icc 0 1 := by
  obtain ⟨hl,hr⟩ := retire_bound (hue_le H i a)
  unfold ground
  constructor <;> ksolve [hl,hr]

lemma ground_width [ElemTheory] [GenericTheory] (i) :
    UniformZ (fee dw 627) (ground f i) :=
  divide ((dust_width H i).add' (.const 5)) 10

end

lemma ground_zero (h : f.hue i a ≤ -5) : ground f i a = 0 := by
  rw [ground, retire_zero h]; norm_num

lemma post_zero (m) (h : f.hue i a ≤ -5) : f.postAt i m a = 0 := by
  rw [postAt, K.smoothTransition.zero_of_nonpos (by ksolve [h]), zero_mul]

/-! ## Rendering -/

namespace Print
local notation "R" => Real.smoothTransition

def snip (e : Easel ℝ) := trim R e.range e.toe e.dial

def color (e : Easel ℝ) (a : Coord ℝ) :=
  let x := a.1 2
  let t := a.2
  (x-e.bottom) * (e.w-x) / e.w / e.w - 10 * (
    R (4*((e.dial.1.1 - t) / e.toe - 1.5)) + R (4*((t - e.dial.1.2) / e.toe - 1.5)))

def dye (e : Easel ℝ) (j) (a : Coord ℝ) :=
  R (6 + color e a) * slot R j (a.1 1)

def primer (e : Easel ℝ) (a : Coord ℝ) :=
  (-5 + (color e a + 5)* R (5 + color e a) + 5) / 10

section
omit [Request] [Design] [Block]

lemma reads_strip {d l r x} {d' l' r' x' : Hy ℝ} (hd : Reads d d')
    (hne : d ≠ 0) (hl : Reads l l') (hr : Reads r r') (hx : Reads x x') :
    Reads (strip S d l r x) (strip R d' l' r' x') :=
  ((Reads.ofNat 4).mul ((hx.sub hl).div hd hne)).smoothTransition.mul
    ((Reads.ofNat 4).mul ((hr.sub hx).div hd hne)).smoothTransition

lemma reads_center : Reads (center j : K) (center j) := by
  have h : Reads (8/5 : K) (8/5) := (Reads.ofNat 8).div (.ofNat 5) (by norm_num)
  by_cases e : j = 0
  · simpa only [center, ite_eq_left e] using h.neg
  · simpa only [center, ite_eq_right e] using h

lemma reads_fifteen : Reads (1.5 : K) (1.5) := by
  simp only [show (1.5 : K) = 3/2 by norm_num, show (1.5 : ℝ) = 3/2 by norm_num]
  exact (Reads.ofNat 3).div (.ofNat 2) (by norm_num)

end

variable {e : Hy (Easel ℝ)} (he : f.Clipboard i e)
include H he

lemma snip_model : Models (clip f) (snip e) := by
  intro a _ a' ha
  rw [reads_prod_iff, reads_pi_iff]
  constructor
  · intro k
    fin_cases k
    · exact ha.fst.apply 0
    · exact ha.fst.apply 1
    · have hx := ha.fst.apply 2
      exact (reads_strip he.range (range_pos H).ne' he.range.neg he.range hx).mul hx
  · have h3 := (Reads.ofNat 3).mul he.toe
    exact (reads_strip he.toe (toe_pos H).ne' (he.dial.fst.fst.sub h3)
      (he.dial.fst.snd.add h3) ha.snd).mul ha.snd

lemma color_model : Models (f.hue i) (color e) := by
  intro a _ a' ha
  have hx := ha.fst.apply 2
  have hw := (w_pos H).ne'
  have ht := (toe_pos H).ne'
  have l := (he.dial.fst.fst.sub ha.snd).div he.toe ht
  have r := (ha.snd.sub he.dial.fst.snd).div he.toe ht
  exact ((((hx.sub he.bottom).mul (he.w.sub hx)).div he.w hw).div he.w hw).sub
    ((Reads.ofNat 10).mul (((Reads.ofNat 4).mul (l.sub reads_fifteen)).smoothTransition.add
      ((Reads.ofNat 4).mul (r.sub reads_fifteen)).smoothTransition))

lemma dye_model (j) : Models (tag f i j) (dye e j) := by
  intro a _ a' ha
  exact ((Reads.ofNat 6).add (color_model H he (mem_univ a) ha)).smoothTransition.mul
    (reads_strip Reads.one one_ne_zero (reads_center.sub (.ofNat 2))
      (reads_center.add (.ofNat 2)) (ha.fst.apply 1))

lemma primer_model : Models (ground f i) (primer e) := by
  intro a _ a' ha
  have h := color_model H he (mem_univ a) ha
  exact (((Reads.ofNat 5).neg.add ((h.add (.ofNat 5)).mul
    ((Reads.ofNat 5).add h).smoothTransition)).add (.ofNat 5)).div (.ofNat 10) (by norm_num)

end Print

end

section

variable (P : Grain f C E)

open Hammock

/-! ## Quality window -/

def frame (f : Forge K) (i : Beam) (g : Background K) (t : K) : Window K :=
  ⟨f.lineAt i g ∘ clip f, tag f i, 0, t⟩

/-- Spectator coordinate. -/
abbrev V := Unit → K

def showings (f : Forge K) (i : Beam) (G : K → Background K) (t : K) :=
  fun v : V => frame f i (G (v ())) t

/-- Fee at window construction. -/
def stall (dw u : ℝ) := entry dw u + fee dw 627

variable {G : K → Background K} {u : ℝ} {t : K}

section
include H

lemma entry_le : entry dw u ≤ stall dw u :=
  le_add_of_nonneg_right (fee_nonneg H _)

lemma mask_le : fee dw 627 ≤ stall dw u :=
  (le_max_left ..).trans (entry_le H)

lemma stall_nonneg : 0 ≤ stall dw u :=
  (fee_nonneg H _).trans (mask_le H)

lemma stall_margin : 10^4 * stall dw u ≤ boothCost dw u := by
  unfold stall entry boothCost fee
  price [nonneg H]

lemma framed [GenericTheory] (ha : f.apron a) :
    f.reads i g ((frame f i g t).pos a) a :=
  ⟨apron_runs H ha, congrArg (f.lineAt i g) (clip_eq H ha).symm⟩

end

section
variable [GenericTheory] [ArcTheory] [SpoolTheory]
  (F : Family f C E u G) (i : Beam)
include H F

lemma position_width [ElemTheory] (t) : UniformZ (stall dw u)
    (fun p : V × Coord K => (showings f i G t p.1).pos p.2) := by
  let key := fun p : V × Coord K => (p.1 (), clip f p.2)
  have k : UniformZ (stall dw u) key :=
    (UniformZ.id.fst.apply ()).pair (((clip_width H).mono' (mask_le H)).pre_snd)
  refine ⟨(joint_lifts H F i).comp k.lifts (fun _ _ => clip_run H _), fun p => ?_⟩
  refine (joint_hol H F i (clip_run H p.2) (p.1 ())).comp (k.hol p) ?_
  intro q (hq : High (stall dw u) (q-p))
  exact high_prod_iff.mpr ⟨(hq.fst.apply ()).mono (entry_le H), clip_disc H le_rfl hq.snd⟩

lemma clear {v : V} (ha : f.apron a) :
    Window.Clear (stall dw u) (showings f i G t) v a := by
  have hr := apron_runs H ha
  constructor
  · intro w hw
    let z := (v (), a)
    let d := (w.1 (), w.2)
    have hh : HolAt (joint f i G) z := ⟨_, joint_hol H F i hr _⟩
    rw [show difZ _ (v,a) w = difZ (joint f i G) z d from HasDifZ.difZ
      ((hh.hasDifZ d).congr_line (by
        filter_upwards [(limZ_line a w.2).tendsto.eventually (clip_event H ha)] with r h
        exact congrArg (f.lineAt i (G (v () + r*w.1 ()))) h.symm))]
    have hd : Price 0 (size d) := price_size.mpr ((hw.fst.apply ()).pair hw.snd)
    have b := stretch_dif hh (fun _ => sharp H F i hr) d
    apply price_size.mp
    refine ((hd.mul (charge H 612.1).inv.price).of_le (size_nonneg _) b).mono ?_
    rw [zero_add, neg_le_neg_iff]
    exact le_trans (by unfold fee; price [nonneg H]) (mask_le H)
  · let g := G (v ())
    have hg := F.season (v ())
    have he : (showings f i G t v).pos =ᶠ[nhdsZ a] f.lineAt i g :=
      (clip_event H ha).mono fun _ => congrArg (f.lineAt i g)
    have eq : (showings f i G t v).jac a = jac f i g a := by
      ext j k
      rw [jac_entry H hg i hr]
      exact congrFun (difZ_congr he _) j
    rw [eq]
    apply ((charge H 611.5).low.mono
      (le_trans (by unfold fee; price [nonneg H]) (mask_le H))).of_abs_le
    rw [abs_of_pos (pos H _)]
    exact (flight H hg i hr).det

end

section
variable [GenericTheory]
include H

include P in
lemma tag_unique (hg : f.Season C E g) {j}
    (ha : 1/10 < tag f i j a) (hb : 1/10 < tag f i j b)
    (eq : (frame f i g t).pos a = (frame f i g t).pos b) : a = b := by
  have hb' : f.reads i g ((frame f i g t).pos a) b := eq ▸ framed H (tag_apron H hb)
  have h := P.close hg (framed H (t := t) (tag_apron H ha)) hb'
    (by ksolve [tag_angle ha, tag_angle hb])
  rw [sub_self, size_zero, zero_div] at h
  exact sub_eq_zero.mp (size_eq_zero.mp (le_antisymm h (size_nonneg _)))

variable [AxK.Theory] [SpoolTheory]

lemma growth (hg : f.Season C E g) (ht : 0 < t) (ht0 : High 0 t)
    (ha : (frame f i g t).Tagged a) :
    size a ≤ (1 + size ((frame f i g t).pos a - 0) + t⁻¹)^2 := by
  obtain ⟨j,hj⟩ := ha
  change 1/10 < tag f i j a at hj
  have hr := framed H (i := i) (g := g) (t := t) (tag_apron H hj)
  rw [sub_zero, ← hr.2]
  let x := f.lineAt i g a
  have h : 11 ≤ 11 + size x := le_add_of_nonneg_right (size_nonneg _)
  have htiny : 4 ≤ t⁻¹ := by
    have ht4 : High 0 (t*4) := by simpa using ht0.mul_price (Price.ofNat 4)
    ksolve [ht4.abs_lt ExactPrice.one.low, ht]
  refine le_trans ?_ (show 11 + size x ≤ (1 + size x + t⁻¹)^2 by ksolve [h, htiny])
  refine size_prod_le (size_vector_le_iff.mpr (fun k => ?_)) ?_
  · fin_cases k
    · have he : |sided i.south x 0| ≤ size x := (side_abs ..).trans_le (abs_apply_le_size ..)
      change |a.1 0| ≤ _
      ksolve [time H hg i hr.1, he]
    · change |a.1 1| ≤ _
      ksolve [tag_angle hj, center_bound j, h]
    · exact hr.1.1.trans ((range_unit H).trans (by ksolve [h]))
  · rw [size_k]; exact (runway_bound H hr.1.2).trans (by ksolve [h])

variable [ArcTheory] [ElemTheory]
include P

lemma quality (F : Family f C E u G) (i : Beam)
    (ht : 0 < t) (hu : High (boothCost dw u) t) :
    Window.Quality (stall dw u) (showings f i G t) where
  nonneg := stall_nonneg H
  pos := position_width H F i t
  tag j := ((tag_width H i j).mono' (mask_le H)).pre_snd
  origin := LiftsOn.const 0
  tau := LiftsOn.const t
  tau_pos _ := ht
  tau_high _ := hu.mono (stall_margin H)
  dye _ := tag_bound f i
  unique _ _ := tag_unique H P (F.season _)
  clear | ⟨_,h⟩ => clear H F i (tag_apron H h)
  growth := growth H (F.season _) ht (hu.mono ((fee_nonneg H _).trans (le_max_left ..)))

end

/-! ## Pushing paint

`hang` is the target formula: exact value on any reading through
the arch, zero if there's none. We compare to the window push at
one snapshot, then run that formula across the whole spectator
family to get the width.
-/

open Classical in
def hang (f : Forge K) (i : Beam) (g : Background K) (L : Paint K) (x : K4) :=
  if h : ∃ a, f.reads i g x a then L h.choose else 0

/-- Paint with support inside the window and invariant under the longitude deck. -/
structure Swatch (f : Forge K) (i : Beam) (L : Paint K) : Prop where
  bound (a : Coord K) : L a ∈ Icc 0 1
  zero {a : Coord K} : f.hue i a ≤ -5 → L a = 0
  cycle (a : Coord K) (z : K) : L (a + Forge.rot z) = L a

include H in
lemma ground_swatch (i) : Swatch f i (ground f i) where
  bound := ground_bound H i
  zero := ground_zero
  cycle a z := by simp only [ground, hue_turn]

lemma post_swatch {m} (hb : ∀ x, m x ∈ Icc (0 : K) 1) : Swatch f i (f.postAt i m) where
  bound _ := unit_mul (transition_bound _) (hb _)
  zero := post_zero m
  cycle a z := by simp only [postAt, hue_turn, turn_width]

lemma dust_hang (f : Forge K) (i g x) :
    f.dust i g x = f.w * (10 * hang f i g (ground f i) x - 5) := by
  classical
  rw [dust_def, hang]
  split
  · unfold ground
    ring
  · ring

variable {L : Paint K}

section
variable (hL : Swatch f i L)
include hL

lemma hue_on (ha : 0 < L a) : -5 ≤ f.hue i a :=
  le_of_not_gt fun hn => ha.ne' (hL.zero hn.le)

include H in
lemma apron_on (ha : 0 < L a) : f.apron a :=
  (active H ((show (-6 : K) ≤ -5 by norm_num).trans (hue_on hL ha))).2

variable (hg : f.Season C E g)
include hg P

lemma agree {x} (ha : f.reads i g x a) (hb : f.reads i g x b) : L a = L b := by
  obtain ⟨z, _, rfl⟩ := P.unique hg ha hb
  exact (hL.cycle ..).symm

variable [GenericTheory] [AxK.Theory] [SpoolTheory]
include H

lemma coats (t) : Coats (frame f i g t) L where
  bound := hL.bound
  cover {a} ha := by
    obtain ⟨z,j,hz,ht⟩ := tag_cover (hue_on hL ha)
    have ar := framed H (i := i) (g := g) (t := t) (apron_on H hL ha)
    have br := framed H (i := i) (g := g) (t := t)
      (tag_apron H (lt_of_lt_of_le (by norm_num) ht.ge))
    exact ⟨_, j, (shift H hg ar hz).2.symm.trans br.2, le_trans (by norm_num) ht.ge⟩
  agree he ha hb := agree P hL hg (framed H (apron_on H hL ha)) (he ▸ framed H
    (hb.elim (apron_on H hL) (fun ⟨_,h⟩ => tag_apron H h)))

lemma hang_push (hw : WindowOK hammock.toMechanism renderer (frame f i g t)) (x) :
    hang f i g L x = hammock.push (frame f i g t) L x := by
  classical
  let hp := hw.push (coats H P hL hg t)
  unfold hang
  rcases (hp.bound x).1.eq_or_lt with hz | hon
  · split
    next h =>
      rcases (hL.bound h.choose).1.eq_or_lt with hz' | ha
      · exact hz'.symm.trans hz
      · have hr := framed H (i := i) (g := g) (t := t) (apron_on H hL ha)
        have he := hp.lit ha
        rw [← hr.2, h.choose_spec.2] at he
        exact he.symm
    next => exact hz
  · obtain ⟨a,rfl,⟨_,ht⟩,he⟩ := hp.witness hon
    have hr := framed H (i := i) (g := g) (t := t) (tag_apron H ht)
    have hex : ∃ b, f.reads i g ((frame f i g t).pos a) b := ⟨a,hr⟩
    rw [dite_eq_left hex]
    exact (agree P hL hg hex.choose_spec hr).trans he.symm

end

section
omit [Request] [Design] [Block] in
lemma uncurry_width {h : ℝ} {R : K → K4 → K}
    (hw : UniformZ h (fun p : V × K4 => R (p.1 ()) p.2)) :
    UniformZ h (fun p : K × K4 => R p.1 p.2) := by
  let k := fun p : K × K4 => ((fun _ : Unit => p.1), p.2)
  have hk : UniformZ h k :=
    (.pair (.pi fun _ => UniformZ.id.fst) UniformZ.id.snd)
  refine hw.comp hk ?_
  intro p q (hq : High h (q-p))
  exact high_prod_iff.mpr ⟨high_pi_iff.mpr (fun _ => hq.fst), hq.snd⟩

variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [SpoolTheory] [Hammock.Theory]
  (F : Family f C E u G)
include H P F

lemma hang_width (hL : Swatch f i L) (hw : UniformZ (fee dw 627) L) :
    UniformZ (boothCost dw u) (fun p : K × K4 => hang f i (G p.1) L p.2) := by
  apply uncurry_width (R := fun v => hang f i (G v) L)
  let t := mon (boothCost dw u + 1)
  have q := valid.window (quality H P F i (t := t) (mon_pos _) ((Price.mon _).high
    (lt_add_one _)))
  have h : stall dw u ≤ boothCost dw u - 100 * stall dw u := by
    price [stall_margin H (u := u), stall_nonneg H (u := u)]
  have w := q.push (L := fun _ => L) ⟨stall_margin H, (hw.mono' ((mask_le H).trans h)).pre_snd⟩
  have eqv (v : V) (x) : hang f i (G (v ())) L x =
      hammock.push (showings f i G t v) L x :=
    hang_push H P hL (F.season _) (q.snap v) x
  simpa only [eqv] using w

lemma booth_post (i) {m} (hb : ∀ x, m x ∈ Icc (0 : K) 1) (hw : UniformZ (fee dw 627) m) :
    UniformZ (boothCost dw u) (fun p : K × K4 => f.post i (G p.1) m p.2) :=
  hang_width H P F (post_swatch hb) (post_width H i hw)

lemma booth_dust (i) : UniformZ (boothCost dw u) (f.seat i G) := by
  unfold seat
  simp only [dust_hang]
  exact (UniformZ.const f.w).mul' (((UniformZ.const 10).mul'
    (hang_width H P F (ground_swatch H i) (ground_width H i))).sub' (.const 5))

end

/-! ## Writer -/

def printWindow (t : ℝ) (i : Beam) (e : Easel ℝ) (p : Pendant ℝ) (g : Background ℝ) :
    Window ℝ where
  pos a := ((p.side i.south).lineRaw t i.copy g (Print.snip e a)).1
  tag := Print.dye e
  origin := 0
  tau := t

def write : EaselMaker := fun t i e p g x =>
  e.w * (10 * renderer.push (printWindow t i e p g) (Print.primer e) x - 5)

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [SpoolTheory] [Hammock.Theory]
include H P

lemma write_models (hg : f.Season C E g) (hu : 0 ≤ u) (hw : UniformZ u g)
    {τ : Hy ℝ} {e : Hy (Easel ℝ)} {p : Hy (Pendant ℝ)} {g₁ : Hy (Background ℝ)}
    (ht : 0 < t) (ht' : High (boothCost dw u) t) (rt : Reads t τ) (re : f.Clipboard i e)
    (rp : f.ReadsPendant i.copy p) (rg : Models g g₁) :
    Models (f.dust i g) (write τ i e p g₁) := by
  have fq : Fine (entry dw u) τ := by
    obtain ⟨q,hq⟩ := exists_exact ht.ne'
    have l := ht'.lt hq.low
    have m : stall dw u < q := by price [stall_margin H (u := u), stall_nonneg H (u := u), l]
    exact ⟨q,t,rt,hq,(stall_nonneg H).trans_lt m, (entry_le H).trans m.le⟩
  have raw := (H.usable i.copy i.south).renders hg hw
    ⟨hu, le_max_left .., le_max_right ..⟩ fq rp rg
  have renders : (frame f i g t).Renders (printWindow τ i e p g₁) := by
    refine ⟨?_, Print.dye_model H re, .zero, rt⟩
    intro a _ a' ha
    exact (raw (clip_run H _) (Print.snip_model H re (mem_univ _) ha)).fst
  have snap : WindowOK hammock.toMechanism renderer (frame f i g t) :=
    (valid.window (quality H P (single_family hg hu hw) i ht ht')).snap 0
  intro x hx x' rx
  have hm := (snap.renders renders (Print.primer_model H re)).pad hx rx
  rw [dust_hang, hang_push H P (ground_swatch H i) hg snap]
  exact re.w.mul (((Reads.ofNat 10).mul hm).sub (.ofNat 5))

end

end

section
variable (P : Grain f C E) {x y : K4}

/-! ## Reading dust -/

section
variable (hg : f.Season C E g)
include P hg

lemma read_dust (ha : f.reads i g x a) :
    f.dust i g x = f.w * retire (f.hue i a) := by
  classical
  have h : ∃ c, f.reads i g x c := ⟨a,ha⟩
  obtain ⟨z,_,he⟩ := P.unique hg ha h.choose_spec
  rw [dust_def, dite_eq_left h, he, hue_turn]

lemma read_post (ha : f.reads i g x a) (m) :
    f.post i g m x = f.postAt i m a := by
  classical
  have h : ∃ c, f.reads i g x c := ⟨a,ha⟩
  obtain ⟨z,_,he⟩ := P.unique hg ha h.choose_spec
  rw [post, dite_eq_left h, he]
  simp only [postAt, hue_turn, turn_width]

include H

lemma hue_inner (ha : f.reads i g x a) (hd : -3*f.w ≤ f.dust i g x) :
    -3 ≤ f.hue i a := by
  rw [read_dust P hg ha, mul_comm (-3)] at hd
  exact retire_three (le_of_mul_le_mul_left hd (w_pos H))

lemma apron_inner (ha : f.reads i g x a) (hd : -3*f.w ≤ f.dust i g x) :
    f.apron a :=
  (active H (le_trans (by norm_num) (hue_inner H P hg ha hd))).2

end

include H

lemma dust_bound (i g x) : f.dust i g x ∈ Icc (f.w*(-5)) (2*f.w) := by
  classical
  rw [dust_def, mul_comm 2]
  apply And.imp (mul_le_mul_of_nonneg_left · (w_pos H).le) (mul_le_mul_of_nonneg_left · (w_pos H).le)
  split
  · exact retire_bound (hue_le H ..)
  · exact ⟨le_rfl, by norm_num⟩

lemma dust_low (h : f.dust i g x ≠ f.w * (-5)) :
    ∃ a, f.reads i g x a ∧ |a.1 2| ≤ 10*f.w ∧ f.apron a := by
  classical
  rw [dust_def] at h
  split at h
  next hex =>
    refine ⟨_, hex.choose_spec, active H (i := i) ?_⟩
    by_contra! hh
    exact h (by rw [retire_zero (hh.le.trans (by norm_num))])
  next => exact (h rfl).elim

/-! ## Stability, even where there is no beam representative -/

lemma run_small (ha : f.runs a) : |a.1 2| ≤ 2 :=
  ha.1.trans ((range_unit H).trans (by norm_num))

variable [GenericTheory]

include P in
lemma board_event (hg : f.Season C E g) (ha : f.reads i g x a)
    (hd : -3*f.w ≤ f.dust i g x) (ht : a.2 ∈ f.board) :
    ∀ᶠ b in nhdsZ a, f.dust i g (f.lineAt i g b) = f.border i (b.1 2) := by
  filter_upwards [run_event H (apron_inner H P hg ha hd), ball_event H 622 a] with b hr hb
  have hy : -4 ≤ f.hue i b := by
    have h := hue_lip H i (run_small H hr) (run_small H ha.1)
    ksolve (dial := dial H) [h, hb, hue_inner H P hg ha hd]
  have hs : f.shoulder b.2 = 0 := by
    have : |b.2 - a.2| ≤ 0.1*f.toe := (time_gap b a).trans (hb.trans
      (by unfold toe; ksolve (dial := dial H) []))
    exact shoulder_zero H ⟨by ksolve [this, ht.1], by ksolve [this, ht.2]⟩
  rw [read_dust P hg (a := b) ⟨hr,rfl⟩, retire_keeps hy, hue, hs, mul_zero,
    sub_zero, mul_div_cancel₀ _ (w_pos H).ne']

section
variable (hg : f.Season C E g) (hg' : f.Season C E g') {e : K}
include P hg hg'

lemma change_reading (ha : f.reads i g x a) (hb : f.reads i g' y b) :
    |f.dust i g x - f.dust i g' y| ≤ size (a-b) / f.d^s 621.5 := by
  rw [read_dust P hg ha, read_dust P hg' hb, ← mul_sub, abs_mul, abs_of_pos (w_pos H)]
  have hr := retire_lip (hue_le H i a) (hue_le H i b)
  have hl := hue_lip H i (run_small H ha.1) (run_small H hb.1)
  refine (mul_le_mul_of_nonneg_left
    (hr.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) (w_pos H).le).trans ?_
  unfold w
  ksolve (dial := dial H) [size_nonneg (a-b)]

/-- One-sided stability. To bound a drop in depth we may assume
we start at a slot (else we already have the minimum). If the whole
change is small we get another slot, with a controlled change in
reading. -/
lemma drop
    (move : ∀ a, f.runs a → size (f.lineAt i g a - f.lineAt i g' a) ≤ e / f.d^s 612)
    (hxy : size (x-y) ≤ e) :
    f.dust i g x - f.dust i g' y ≤ e / f.d^s 623 := by
  have he := (size_nonneg _).trans hxy
  by_cases h : f.dust i g x = f.w*(-5)
  · rw [h]
    exact le_trans (sub_nonpos.mpr (dust_bound H i g' y).1) (div_nonneg he (pos H _).le)
  obtain ⟨a, ha, _, ha'⟩ := dust_low H h
  have bnd : size (y - f.lineAt i g' a) ≤ e + e / f.d^s 612 := by
    have ht := move a ha.1
    rw [ha.2] at ht
    exact (size_sub_le_size_sub_add_size_sub y x _).trans (add_le_add (by rwa [size_sub_rev]) ht)
  rcases le_total (size (y - f.lineAt i g' a)) (f.d^s 618) with hnear|hfar
  · obtain ⟨b,hb,bxy⟩ := P.onto hg' ha' hnear
    apply (le_abs_self _).trans
    apply (change_reading H P hg hg' ha hb).trans
    ksolve (dial := dial H) [bxy, bnd, he]
  · apply (sub_le_sub (dust_bound H i g x).2 (dust_bound H i g' y).1).trans
    unfold w
    ksolve (dial := dial H) [hfar.trans bnd]

lemma stable
    (move : ∀ a, f.runs a → size (f.lineAt i g a - f.lineAt i g' a) ≤ e / f.d^s 612)
    (hxy : size (x-y) ≤ e) :
    |f.dust i g x - f.dust i g' y| ≤ e / f.d^s 623 :=
  abs_sub_le_iff.mpr ⟨drop H P hg hg' move hxy,
    drop H P hg' hg (by simpa only [size_sub_rev (f.lineAt i g' _) _]) (by rwa [size_sub_rev])⟩

variable [SpoolTheory]

lemma stable_jump (i : Beam) (hj : jump g g' e) (x) :
    |f.dust i g x - f.dust i g' x| ≤ e / f.d^s 623 := by
  apply stable H P hg hg' (fun _ => move H hg hg' hj i)
  rw [sub_self, size_zero]
  exact (size_nonneg _).trans (hj 0 0 (by decide) 0 (by rw [size_zero]; norm_num))

omit P in
lemma position_stable (i : Beam) (ha : f.runs a) :
    size (f.lineAt i g a - f.lineAt i g' a) ≤ 2*f.d ^ s 648 := by
  rw [two_mul]
  exact (size_sub_le_size_sub_add_size_sub _ _ _).trans
    (add_le_add (by_base H hg i ha) ((size_sub_rev ..).trans_le (by_base H hg' i ha)))

lemma stable_near (i : Beam) (hxy : size (x-y) ≤ f.d^s 650) :
    |f.dust i g x - f.dust i g' y| ≤ f.d^s 646 := by
  refine le_trans (stable H P hg hg' (e := f.d^s 647) ?_ ?_) ?_
  · exact fun _ ha => (position_stable H hg hg' i ha).trans (by ksolve (dial := dial H) [])
  · exact hxy.trans (by ksolve (dial := dial H) [])
  · ksolve (dial := dial H) []

end

variable [SpoolTheory]
include P

lemma booth_lip {G u} (F : Family f C E u G) (i : Beam) (x y) :
    |f.seat i G x - f.seat i G y| ≤ size (x-y) / f.d^s 623 := by
  have hj : jump (G x.1) (G y.1) (size (x-y)) := by
    intro z k hk a ha
    exact (F.drifts x.1 y.1 z k hk a ha).trans
      ((size_k _).symm.trans_le (size_fst_le (x-y)))
  exact stable H P (F.season _) (F.season _)
    (fun _ => move H (F.season _) (F.season _) hj i) (size_snd_le (x-y))

variable [AxK.Theory] [ArcTheory] [ElemTheory] [Hammock.Theory]

lemma booth {G u} (F : Family f C E u G) (i : Beam) : f.Booth i G dw u where
  sharp := sharp H F i
  dust := booth_dust H P F i
  lip := booth_lip H P F i
  post := booth_post H P F i

/-! ## Inner gradient -/

lemma gradient (hg : f.Season C E g) (ha : f.reads i g x a)
    (hd : -3*f.w ≤ f.dust i g x) (ht : a.2 ∈ f.board) (v) :
    difZ (f.dust i g) x v =
      ((f.w + f.bottom i.copy - 2*(a.1 2)) / f.w) * (f.latch i g a ⬝ᵥ v) := by
  obtain ⟨_,F⟩ := some_family hg
  have hs : HolAt (f.dust i g) (f.lineAt i g a) :=
    ((booth_dust H P F i).fix_fst 0).holAt _
  let u := unpack ((jac f i g a)⁻¹ *ᵥ v)
  have hu : difZ (f.lineAt i g) a u = v := jac_back H hg i ha.1 v
  rw [← hu, latch H hg i ha.1, ← ha.2, ← hs.difZ_comp (hol_line H hg i ha.1)]
  have he : (fun b => f.dust i g (f.lineAt i g b)) =ᶠ[nhdsZ a]
      fun b => f.border i (b.1 2) :=
    board_event H P hg ha hd ht
  rw [difZ_congr he]
  simp only [border, div_eq_mul_inv]
  have h := (HasDifZ.id (x := a) (v := u)).fst.apply 2
  have hp := (h.sub (.const (f.bottom i.copy))).mul ((HasDifZ.const f.w).sub h)
  rw [(hp.mul (.const f.w⁻¹)).difZ]
  ring

end

section

/-! ## Changing rate

On the depth band, the conormal description also gives quantitative
change of the gradient. For this we need just second order control
on the position map. We lift its derivatives uniformly over the
apron via the clamped map.
-/

variable [GenericTheory] [ArcTheory] [SpoolTheory]

include H
section
variable (hg : f.Season C E g) (i : Beam)
include hg

lemma second_bound (ha : f.runs a) {u v} (hu : size u ≤ 1) (hv : size v ≤ 1) :
    size (difZ (fun b => difZ (f.lineAt i g) b v) a u) ≤ (f.d^s 612)⁻¹ := by
  have h := flight H hg i ha
  have hm : size ![u,v] ≤ 1 := by
    refine size_pi_le_iff.mpr fun j => ?_
    fin_cases j
    · exact hu
    · exact hv
  let r := iterZ 2 (f.pass i.copy i.south g) a ![u,v]
  have eqn : iterZ 2 (f.lineAt i g) a ![u,v] = r.1.1 :=
    (h.hol.fst.iterZ_fst ..).trans (congrArg Prod.fst (h.hol.iterZ_fst ..))
  rw [iterZ_succ] at eqn
  simp only [iterZ_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one] at eqn
  rw [eqn]
  exact (size_fst_le r.1).trans ((size_fst_le r).trans (h.second _ hm))

variable [ElemTheory] [TransferTheory] [FilterTheory]

lemma lifts_dif (v : Coord K) :
    LiftsOn (fun b => difZ (f.lineAt i g) b v) {b | f.apron b} := by
  obtain ⟨u,F⟩ := some_family hg
  let G := (frame f i g 0).pos
  have hw : UniformZ (stall dw u) G := (position_width H F i 0).fix_fst 0
  have h := hw.lifts.difZ_local (fun b _ => ⟨subset_univ _, hw.hol b⟩)
  refine (h.comp (.pair .id (.const v)) (fun _ _ => ⟨trivial,trivial⟩)).congr ?_
  intro b hb
  have he : G =ᶠ[nhdsZ b] f.lineAt i g :=
    (clip_event H hb).mono fun _ => congrArg (f.lineAt i g)
  exact difZ_congr he v

variable [IntegrationTheory]

lemma dif_segment (ha : f.apron a) (hb : f.apron b) {v} (hv : size v ≤ 1) :
    size (difZ (f.lineAt i g) a v - difZ (f.lineAt i g) b v) ≤
      size (a-b) * (f.d^s 612)⁻¹ := by
  apply Opens.segment (lifts_dif H hg i v) (apron_chord hb ha)
    (mul_nonneg (size_nonneg _) (inv_nonneg.mpr (pos H _).le))
  intro c hc
  have hh := (hol_line H hg i (apron_runs H hc)).holAt_difZ_const v
  exact ⟨_, hh.hasDifZ _, stretch_dif hh
    (fun _ hu => second_bound H hg i (apron_runs H hc) hu hv) _⟩

end

variable [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable {x y : K4}

section
open scoped Probe
variable (hg : f.Season C E g) (hg' : f.Season C E g') (i : Beam)
  (ha : f.apron a) (hb : f.apron b) (h : size (a-b) ≤ f.d^s 647.5)
include hg hg' ha hb h

lemma jac_change : size (jac f i g a - jac f i g' b) ≤ f.d^s 647.4 := by
  have ar := apron_runs H ha
  have br := apron_runs H hb
  refine size_matrix_le_iff.mpr fun j k => ?_
  rw [Matrix.sub_apply, jac_entry H hg i ar, jac_entry H hg' i br]
  have hv := unit_size k
  rw [← Pi.sub_apply]
  apply (size_apply_le ..).trans
  apply (size_sub_le_size_sub_add_size_sub _ (difZ (f.lineAt i f.g) a (Wing.unit k)) _).trans
  have seg := dif_segment H (base H) i ha hb hv
  refine (add_le_add (dif_near H hg i ar hv)
    ((size_sub_le_size_sub_add_size_sub ..).trans
      (add_le_add seg ((size_sub_rev ..).trans_le (dif_near H hg' i br hv))))).trans ?_
  ksolve (dial := dial H) [h]

lemma inverse_change :
    size ((jac f i g a)⁻¹ - (jac f i g' b)⁻¹) ≤ f.d^s 647.3 := by
  have ar := apron_runs H ha
  have br := apron_runs H hb
  rw [Matrix.inv_sub_inv ((Matrix.isUnit_iff_isUnit_det _).trans
    ((iff_of_true (jac_unit H hg i ar) (jac_unit H hg' i br)).trans
      (Matrix.isUnit_iff_isUnit_det _).symm))]
  let A := jac f i g a
  let B := jac f i g' b
  have bd {M N : Mat4 K} {x y} (hx : size M ≤ x) (hy : size N ≤ y) :
      size (M*N) ≤ 4*(x*y) := by
    apply (size_matMul_le ..).trans
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hx hy (size_nonneg _) ((size_nonneg _).trans hx))
      (by norm_num)
  have jc : size (B-A) ≤ _ := (size_sub_rev ..).trans_le (jac_change H hg hg' i ha hb h)
  apply (bd (bd (jac_inv H hg i ar) jc) (jac_inv H hg' i br)).trans
  ksolve (dial := dial H) []

lemma latch_pair {v : K4} (hv : size v ≤ 100) :
    |f.latch i g a ⬝ᵥ v| ≤ (f.d ^ s 614)⁻¹ ∧
    |f.latch i g a ⬝ᵥ v - f.latch i g' b ⬝ᵥ v| ≤ f.d ^ s 647 := by
  have bd {M : Mat4 K} {L} (hm : size M ≤ L) : |(M *ᵥ v) 2| ≤ 4*(L*100) := by
    apply (abs_apply_le_size ..).trans
    apply (size_mulVec_le ..).trans
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm hv (size_nonneg _) ((size_nonneg _).trans hm))
      (by norm_num)
  have h1 := bd (jac_inv H hg i (apron_runs H ha))
  have h2 := bd (inverse_change H hg hg' i ha hb h)
  rw [Matrix.sub_mulVec] at h2
  exact ⟨h1.trans (by ksolve (dial := dial H) []), h2.trans (by ksolve (dial := dial H) [])⟩

lemma gradient_change {v : K4} (hv : size v ≤ 100) :
    |((f.w + f.bottom i.copy - 2*(a.1 2)) / f.w) * (f.latch i g a ⬝ᵥ v) -
     ((f.w + f.bottom i.copy - 2*(b.1 2)) / f.w) * (f.latch i g' b ⬝ᵥ v)| ≤ f.d^s 646 := by
  have hbnd : |f.bottom i.copy| ≤ 1 := (bottom_abs H _).trans (by
    unfold w; ksolve (dial := dial H) [])
  obtain ⟨h1,h2⟩ := latch_pair H hg hg' i ha hb h hv
  unfold w
  rodprobe +scalar (dial H) [hbnd, run_small H (apron_runs H ha),
    run_small H (apron_runs H hb), (launch_gap a b 2).trans h, h1, h2]

end

variable [AxK.Theory] [Hammock.Theory]

lemma shift_ticket (P : Grain f C E)
    (hg : f.Season C E g) (hg' : f.Season C E g') (i : Beam) :
    f.Shift i g g' where
  dust := stable_jump H P hg hg' i
  near := stable_near H P hg hg' i
  rate {x y a b v} ha hd ht hb hd' ht' hxy hv := by
    -- Reduce longitude for the second gradient before comparing.
    obtain ⟨z,hz,h⟩ := reduce (b.1 1) (a.1 1)
    let c := b + Forge.rot z
    have hc : f.reads i g' y c := shift H hg' hb hz
    have hc' : f.reads i g (f.lineAt i g c) c := ⟨hc.1,rfl⟩
    have hct : c.2 ∈ f.board := by unfold c; rwa [turn_time]
    rw [gradient H P hg ha hd ht, gradient H P hg' hc hd' hct]
    apply gradient_change H hg hg' i
      (apron_inner H P hg ha hd) (apron_inner H P hg' hc hd') _ hv
    apply (P.close hg ha hc'
      ((abs_sub_comm ..).trans_le (h.trans (by ksolve [pi_hi])))).trans
    have hm := position_stable H hg' hg i hc.1
    rw [hc.2] at hm
    have he := (size_sub_le_size_sub_add_size_sub ..).trans (add_le_add hxy hm)
    ksolve (dial := dial H) [he]

end

/-! ## The canvas theorem -/

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [AxK.Theory] [SpoolTheory] [Hammock.Theory]
include H

lemma plain (hg : f.Season C E g) (i : Beam) : f.Plain i g where
  reduce := reduce _ _
  wind := wind
  shift ha := shift H hg ha
  cycle ha := cycle H hg ha
  close := (grain H).close hg
  unique := (grain H).unique hg
  onto := (grain H).onto hg
  time := time H hg i
  side := side H hg i
  merid := merid H hg i
  orient ha := orient H hg ha
  latch ha := latch H hg i ha _
  dust := read_dust (grain H) hg
  low := dust_low H
  gradient ha hd ht := gradient H (grain H) hg ha hd ht _
  post ha := read_post (grain H) hg ha _

lemma tickets [TransferTheory] [FilterTheory] : f.Tickets dw C E where
  plain hg := plain H hg _
  booth h hd hu hw := booth H (grain H) ⟨h.1, hd, hu, hw⟩ _
  shift hg hg' := shift_ticket H (grain H) hg hg' _
  enter hg := enter H hg (plain H hg _)
  compare := compare H

end Canvas
end

public section
section
open ZoomCalc

theorem canvas [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [FilterTheory] [TransferTheory] [AxK.Theory] [SpoolTheory] [Hammock.Theory] :
    CanvasTheory where
  tickets H := Canvas.tickets H
  supply := ⟨Canvas.write, fun H hg hu hw => Canvas.write_models H (Canvas.grain H) hg hu hw⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
