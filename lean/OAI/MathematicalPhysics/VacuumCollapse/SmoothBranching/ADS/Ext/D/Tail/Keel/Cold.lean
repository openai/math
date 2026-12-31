module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import Mathlib.Analysis.Matrix.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Arctic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloPlateMoire

/-!
# Cold storage for an annular sleeve

For the checkpoint after a step of the compact iteration, part of
the outgoing metric needs special treatment. We need widths adapted
to the pocket geometry at low depths. We use a separate sleeve of
the (Cartesian) metric; a real payload and decoder in the pocket
coordinates can handle these varying widths, and the symmetries
(including *full* axial symmetry in the sleeve).

* `Grid` through `rime`: width reconstruction
* `twill`: enforcing symmetries
* `sash`: descending from pocket coordinates
* `cold`: real decoder
* `Facility.encode`, `decode`: round trip in K

This sleeve will later be used during reconstruction of the
whole metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-!
## A fine mesh on the price scale

For checkpointing the tail with its varying widths we filter a piece
of the metric several times independently. Each filter strength works
against a particular range of depths in the annulus. This file combines
the results with a simple partition in the depth coordinate.

We may use a fixed step on the **valuation** scale, in units corresponding
to the generation (`x` the scale factor). Thus though in real coordinates
the mesh can cover many orders of magnitude, we only need a bounded number
of bins. In particular:

* We won't have to descend unlimited sums or worry about loss of
  negligible accuracy.
* We can taper each bin between scales still adapted for **both**
  its own and the neighboring filter strengths.
-/

section
namespace Grid

abbrev Q (R : Type) := Fin 4 → R
abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R

/-- Price grid in annual units. -/
def key (i : ℕ) : ℝ := 9 + i / 100

def tick (x : ℝ) (i : ℕ) : ℝ := x * key i

/-- Weight step on the real side, frequency X. -/
def stepWeightR (X : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition (X ^ key i * y)

def glueR (X : ℝ) (n : ℕ) (f : ℕ → Q ℝ → M ℝ) (q : Q ℝ) : M ℝ :=
  ∑ i ∈ Finset.range n, (stepWeightR X (i+1) (q 2) - stepWeightR X i (q 2)) • f i q

theorem key_lower (i : ℕ) : 9 ≤ key i :=
  le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by norm_num))

theorem tick_mono {x : ℝ} (hx : 0 < x) : Monotone (tick x) := by
  intro i j hij
  unfold tick key
  gcongr

theorem tick_pos {x : ℝ} (hx : 0 < x) (i : ℕ) : 0 < tick x i :=
  mul_pos hx ((by norm_num : (0:ℝ) < 9).trans_le (key_lower i))

theorem tick_step {x : ℝ} (hx : 0 < x) (i : ℕ) : tick x (i+1) ≤ 1.002 * tick x i := by
  unfold tick key
  rw [mul_left_comm, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ hx.le
  linarith [show (0:ℝ) ≤ i from Nat.cast_nonneg _]

variable [Zoom]

def stepWeight (x : ℝ) (i : ℕ) (y : K) : K :=
  K.smoothTransition (mon (-tick x i) * y)

def weight (x : ℝ) (i : ℕ) (y : K) : K :=
  stepWeight x (i+1) y - stepWeight x i y

def glue (x : ℝ) (n : ℕ) (f : ℕ → Q K → M K) (q : Q K) : M K :=
  ∑ i ∈ Finset.range n, weight x i (q 2) • f i q

variable {x d : ℝ} {n : ℕ} {f : ℕ → Q K → M K}
  {F : Hy (ℕ → Q ℝ → M ℝ)} {X : Hy ℝ}

theorem eff (h : Ev (X = stepR (-x))) (d : ℝ) :
    Ev (X ^ d = stepR (-(x*d))) := by
  filter_upwards [h] with _ e
  rw [e, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul]

theorem step_reads (h : Ev (X = stepR (-x))) {y : K} {z : Hy ℝ} (hy : Reads y z)
    (i : ℕ) :
    Reads (stepWeight x i y) (stepWeightR X i z) := by
  have e := eff h (key i)
  exact (((Reads.mon _).congr (e.mono fun e => e.symm)).mul hy).smoothTransition

theorem models (h : Ev (X = stepR (-x)))
    (hf : ∀ i < n, ModelsOn (f i) (F i) Set.univ) :
    ModelsOn (glue x n f) (glueR X n F) Set.univ := by
  intro q hq r hr
  unfold glue glueR
  refine Reads.sum fun i hi => ?_
  have l := step_reads h (hr.apply 2)
  exact ((l _).sub (l _)).smul (hf i (Finset.mem_range.mp hi) hq hr)

/-! ### Supports and identity on depth bands -/

theorem step_high {i : ℕ} {y : K} (h : High (tick x i) y) :
    stepWeight x i y = 0 :=
  K.smoothTransition.zero_of_small
    (by simpa using (ExactPrice.mon (-(tick x i))).price.mul_high h)

theorem step_low {i : ℕ} {y : K} (hy : 0 ≤ y) (h : ¬ Price (tick x i) y) :
    stepWeight x i y = 1 := by
  apply K.smoothTransition.one_of_one_le
  have e : mon (tick x i) ≤ y :=
    le_of_not_gt fun g => h (Price.of_mon ((abs_of_nonneg hy).le.trans g.le))
  simpa only [← mon_add, neg_add_cancel, mon_zero] using
    mul_le_mul_of_nonneg_left e (mon_pos (-tick x i)).le

theorem weight_support (hx : 0 < x) {i : ℕ} {y : K} (h : weight x i y ≠ 0) :
    0 < y ∧ Price (tick x i) y ∧ Low (tick x (i+1)) y := by
  have e := tick_mono hx (Nat.le_succ i)
  have n := mt sub_eq_zero.mpr h
  have hy : 0 < y := by
    by_contra! r
    have k (j : ℕ) : stepWeight x j y = 0 :=
      K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mon_pos _).le r)
    exact n ((k _).trans (k _).symm)
  refine ⟨hy, ?_, ?_⟩
  · by_contra p
    have q : ¬ Price (tick x (i+1)) y := fun q => p (q.mono e)
    exact n ((step_low hy.le q).trans (step_low hy.le p).symm)
  · intro p
    exact n ((step_high p).trans (step_high (p.mono e)).symm)

theorem support (hx : 0 < x) {q : Q K} (h : glue x n f q ≠ 0) :
    Price (tick x 0) (q 2) := by
  by_contra b
  apply h
  exact Finset.sum_eq_zero fun i _ => by
    have e : weight x i (q 2) = 0 :=
      by_contra fun e => b ((weight_support hx e).2.1.mono (tick_mono hx (i.zero_le)))
    exact (congrArg (· • f i q) e).trans (zero_smul K _)

theorem span (hx : 0 < x) {y : K} (hd : ExactPrice d y) {i : ℕ} (h : weight x i y ≠ 0) :
    tick x i ≤ d ∧ d ≤ tick x (i+1) :=
  let ⟨_,p,l⟩ := weight_support hx h
  ⟨le_of_not_gt fun t => hd.low (p.high t),
   le_of_not_gt fun t => l (hd.price.high t)⟩

theorem eq (hx : 0 < x) {q : Q K} (hq : 0 ≤ q 2) (hd : ExactPrice d (q 2))
    (lo : tick x 0 < d) (hi : d < tick x n)
    {b : M K} (h : ∀ i < n, tick x i ≤ d → d ≤ tick x (i+1) → f i q = b) :
    glue x n f q = b := by
  have w : ∑ i ∈ Finset.range n, weight x i (q 2) = 1 := by
    have hi' : ¬ Price (tick x n) (q 2) := fun p => hd.low (p.high hi)
    rw [show (fun i => weight x i (q 2)) =
      (fun i => stepWeight x (i+1) (q 2) - stepWeight x i (q 2)) from rfl]
    rw [Finset.sum_range_sub (fun i => stepWeight x i (q 2)),
      step_low hq hi', step_high (hd.price.high lo), sub_zero]
  calc
    _ = ∑ i ∈ Finset.range n, weight x i (q 2) • b := by
      apply Finset.sum_congr rfl
      intro i i'
      rcases eq_or_ne (weight x i (q 2)) 0 with e | e
      · rw [e, zero_smul, zero_smul]
      obtain ⟨l,u⟩ := span hx hd e
      rw [h i (Finset.mem_range.mp i') l u]
    _ = b := by rw [← Finset.sum_smul, w, one_smul]

/-! ### Rates for bins -/

section
omit [Zoom]

def slope (j : Fin 4) : ℝ := if j = 2 then 1.095 else 0.687

/-- Rate to use at a grid point of depth price d. -/
def rate (d : ℝ) (j : Fin 4) : ℝ := slope j * d

theorem slope_range (j : Fin 4) : 0.687 ≤ slope j ∧ slope j ≤ 1.095 := by
  unfold slope; split <;> norm_num

theorem slope_pos (j : Fin 4) : 0 < slope j :=
  (by norm_num : (0:ℝ) < 0.687).trans_le (slope_range j).1

theorem rate_mono {d d' : ℝ} (h : d ≤ d') : rate d ≤ rate d' :=
  fun j => mul_le_mul_of_nonneg_left h (slope_pos j).le

theorem rate_two (hx : 0 < x) (i : ℕ) :
    tick x (i+1) ≤ rate (tick x i) 2 :=
  (tick_step hx i).trans (mul_le_mul_of_nonneg_right
    (by change (1.002:ℝ) ≤ 1.095; norm_num) (tick_pos hx i).le)

end

variable [ElemTheory]

theorem hol_step {q : Q K} {r : Q ℝ} {i : ℕ} (h : tick x i ≤ r 2) :
    Hol (fun p : Q K => stepWeight x i (p 2)) (box r q) := by
  apply (hol_smoothTransition (mon (-tick x i) * q 2)).comp
    ((Hol.const _).mul (Hol.id.apply 2))
  intro p hp
  apply mem_disc.mpr
  rw [← mul_sub]
  simpa only [neg_add_cancel] using
    (ExactPrice.mon (-tick x i)).price.mul_high ((mem_box.mp hp 2).mono h)

/-- It suffices to consider bins which are hit by the box. -/
theorem hol (hx : 0 < x)
    (hf : ∀ i < n, ∀ q, Hol (f i) (box (rate (tick x i)) q))
    {q : Q K} {r : Q ℝ}
    (h : ∀ i < n, ∀ p ∈ box r q, weight x i (p 2) ≠ 0 → rate (tick x i) ≤ r) :
    Hol (glue x n f) (box r q) := by
  unfold glue
  refine Hol.sum fun i hi => ?_
  replace hi := Finset.mem_range.mp hi
  by_cases e : ∀ p ∈ box r q, weight x i (p 2) = 0
  · exact (Hol.const 0).congr fun p hp => by rw [e _ hp, zero_smul]
  obtain ⟨p,hp,w⟩ := not_forall₂.mp e
  have a := h i hi p hp w
  have l := (rate_two hx i).trans (a 2)
  refine ((hol_step l).sub (hol_step ((tick_mono hx (Nat.le_succ i)).trans l))).smul ?_
  exact (hf i hi _).mono fun _ ht =>
    mem_box.mpr fun j => (mem_box.mp ht j).mono (a j)

theorem hol_all (hx : 0 < x)
    (hf : ∀ i < n, ∀ q, Hol (f i) (box (rate (tick x i)) q))
    (q : Q K) :
    Hol (glue x n f) (box (rate (tick x n)) q) :=
  hol hx hf fun _ hi _ _ _ => rate_mono (tick_mono hx hi.le)

theorem hol_depth (hx : 0 < x)
    (hf : ∀ i < n, ∀ q, Hol (f i) (box (rate (tick x i)) q))
    {q : Q K} (d0 : 0 ≤ d) (hd : ExactPrice d (q 2)) :
    Hol (glue x n f) (box (rate d) q) := by
  refine hol hx hf ?_
  intro i _ p hp w
  have l : d ≤ rate d 2 :=
    le_mul_of_one_le_left d0 (by change (1:ℝ) ≤ 1.095; norm_num)
  have t := hd.add ((mem_box.mp hp 2).mono l)
  rw [add_sub_cancel] at t
  exact rate_mono (span hx t w).1

end Grid
end

/-!
## Sleeve reconstruction in pocket coordinates

Prepare a mesh of filters (`bin`) on real-space data, and glue using
the weights. We obtain:

* Decoding at the zoom, with holomorphy widths matching those of the
  individual filters where their weights are nonzero. This works for
  every input, assuming just that the frequency X reads as expected.
* If the data encode a metric with slightly better width, decoding
  returns exactly that metric pointwise in the depth range.

Here we work with arbitrary matrix fields in these coordinates; no
periodizations yet.
-/

section
namespace Grid
open scoped Matrix.Norms.Elementwise

abbrev FieldData (R : Type) := Q R → M R

def scale (X : ℝ) := max 1 X

/-- Truncate to norm at most X (for X ≥ 1). -/
def clip (X : ℝ) (v : M ℝ) : M ℝ :=
  (scale X / max (scale X) ‖v‖) • v

open Classical in
def data (X : ℝ) (g : FieldData ℝ) : FieldData ℝ :=
  if Continuous g then clip X ∘ g else fun _ => 0

def scaleVec (X : ℝ) (i : ℕ) (j : Fin 4) : ℝ :=
  X ^ (-rate (key i) j)

def bin (X : ℝ) (g : FieldData ℝ) (i : ℕ) : FieldData ℝ :=
  filterRaw X (scaleVec X i) (data X g)

/-- Reconstruction before imposing symmetries. -/
def rime (X : ℝ) (n : ℕ) (g : FieldData ℝ) : FieldData ℝ :=
  glueR X n (bin X g)

theorem scale_pos (X : ℝ) : 0 < scale X :=
  zero_lt_one.trans_le (le_max_left ..)

theorem clip_of_le {X : ℝ} {v : M ℝ} (h : ‖v‖ ≤ X) : clip X v = v := by
  rw [clip, max_eq_left (show ‖v‖ ≤ scale X from h.trans (le_max_right ..)),
    div_self (scale_pos X).ne', one_smul]

theorem norm_clip (X : ℝ) (v : M ℝ) : ‖clip X v‖ ≤ scale X := by
  have m : 0 < max (scale X) ‖v‖ := (scale_pos X).trans_le (le_max_left ..)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (scale_pos X) m), div_mul_eq_mul_div]
  exact (div_le_iff₀ m).mpr (mul_le_mul_of_nonneg_left (le_max_right ..) (scale_pos X).le)

theorem continuous_clip (X : ℝ) : Continuous (clip X) :=
  (continuous_const.div (continuous_const.max continuous_id'.norm) (fun _ =>
    ((scale_pos X).trans_le (le_max_left ..)).ne')).smul continuous_id'

theorem continuous_data (X : ℝ) (g : FieldData ℝ) : Continuous (data X g) := by
  unfold data
  split
  · exact (continuous_clip _).comp ‹_›
  · exact continuous_const

theorem norm_data (X : ℝ) (g : FieldData ℝ) (q) : ‖data X g q‖ ≤ scale X := by
  unfold data
  split
  · exact norm_clip _ _
  · rw [norm_zero]; exact (scale_pos _).le

variable [Zoom]

structure Band (x : ℝ) (X : Hy ℝ) : Prop where
  pos : 0 < x
  freq : Ev (X = stepR (-x))

namespace Band

variable {x : ℝ} {X : Hy ℝ} {g : Hy (FieldData ℝ)} {n : ℕ} (b : Band x X)
include b

theorem large (c : ℝ) : Ev (c < X) := by
  have v := (Price.real c).high (neg_neg_of_pos b.pos)
  exact (Reads.real c).ev_lt ((Reads.mon (-x)).congr (b.freq.mono fun h => h.symm))
    ((le_abs_self _).trans_lt v.abs_lt_mon)

theorem moderate : Moderate X :=
  ((Reads.mon (-x)).congr (b.freq.mono fun h => h.symm)).moderate

theorem reads_vec (i j) :
    Reads (mon (rate (tick x i) j)) (scaleVec X i j) := by
  have e := eff b.freq (-rate (key i) j)
  have k : -(x * -rate (key i) j) = rate (tick x i) j := by
    unfold rate tick; ring
  rw [k] at e
  exact (Reads.mon _).congr (e.mono fun h => h.symm)

theorem data_bound (Q : Hy (Grid.Q ℝ)) :
    ‖data X g Q‖ ≲[thin] stepR (-x) := by
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [b.large 1, b.freq] with _ hx e
  have r : scale X = X := max_eq_right hx.le
  rw [← e]
  exact (norm_data _ _ _).trans_eq r

theorem bin_rate [FilterTheory] (g : Hy (FieldData ℝ)) (i : ℕ) :
    BoxRateZ (bin X g i) Set.univ (-x) (rate (tick x i)) := by
  apply filterRaw_boxRate b.moderate _ (.of_forall (continuous_data _ _))
  · exact fun j => (b.reads_vec i j).low_iff.mp (ExactPrice.mon _).low
  · exact fun _ _ _ _ _ _ => b.data_bound _
  · filter_upwards [b.large 0] with _ hx j
    exact Real.rpow_pos_of_pos hx _

end Band

def profile (X : Hy ℝ) (g : Hy (FieldData ℝ)) (i : ℕ) : FieldData K :=
  shadowZ (Q K) (M K) (bin X g i)

def image (x : ℝ) (X : Hy ℝ) (n : ℕ) (g : Hy (FieldData ℝ)) : FieldData K :=
  glue x n (profile X g)

/-- Properties of decoding we will take forward. -/
structure Sheet (x : ℝ) (n : ℕ) (f : FieldData K) (F : Hy (FieldData ℝ)) : Prop where
  reads : ModelsOn f F Set.univ
  hol (q) : Hol f (box (rate (tick x n)) q)
  sharp {q d} : 8 * x ≤ d → ExactPrice d (q 2) → Hol f (box (rate d) q)
  support {q} : f q ≠ 0 → Price (tick x 0) (q 2)

namespace Band

variable {x : ℝ} {X : Hy ℝ} {n : ℕ} (b : Band x X)
include b
variable [FilterTheory] [TransferTheory]

theorem profile_models (g : Hy (FieldData ℝ)) (i : ℕ) :
    ModelsOn (profile X g i) (bin X g i) Set.univ :=
  (b.bin_rate g i).tame.models_shadowZ

theorem sheet [ElemTheory] (n : ℕ) (g : Hy (FieldData ℝ)) :
    Sheet x n (image x X n g) (rime X n g) := by
  have h (i : ℕ) (_ : i < n) (q) :
      Hol (profile X g i) (box (rate (tick x i)) q) :=
    ((b.bin_rate g i).mono (Set.subset_univ _)).hol_shadowZ
  exact {
    reads := models b.freq (fun i _ => b.profile_models g i)
    hol := hol_all b.pos h
    sharp := fun hd => hol_depth b.pos h
      ((mul_nonneg (by norm_num) b.pos.le).trans hd)
    support := support b.pos }

variable {f : FieldData K} {U : Set (Q K)}

omit [TransferTheory] in
theorem encode (h : LiftsOn f U) (p : ∀ q ∈ U, High (-x) (f q)) :
    ∃ g : Hy (FieldData ℝ), ModelsOn f (data X g) U := by
  obtain ⟨g, fg, c⟩ := h.exists_continuous
  refine ⟨g, ?_⟩
  intro q hq y hy
  have v := fg hq hy
  refine v.congr ?_
  obtain ⟨d,dx,fn⟩ := p q hq
  filter_upwards [c, v.price_norm_raw_iff.mp fn _ dx, b.freq] with _ hc t e
  rw [data, ite_eq_left (by exact hc.1), Function.comp_apply, e, clip_of_le t.le]

theorem decode {g : Hy (FieldData ℝ)} {q : Q K} {d : ℝ}
    (hq : 0 ≤ q 2) (hd : ExactPrice d (q 2))
    (lo : tick x 0 < d) (hi : d < tick x n)
    (m : ModelsOn f (data X g) (box (rate (0.99*d)) q))
    (h : Hol f (box (rate (0.99*d)) q)) :
    image x X n g q = f q := by
  refine eq b.pos hq hd lo hi (fun i _ _ hi => ?_)
  have less : 0.99*d < tick x i := by linarith only [hi, tick_step b.pos i, tick_pos b.pos i]
  have mm : ModelsOn f (bin X g i) (box (rate (0.99*d)) q) := by
    refine m.filtered h (.of_forall (continuous_data _ _)) b.large (fun j => ?_)
    exact (b.reads_vec i j).high_iff.mp
      ((ExactPrice.mon _).price.high (mul_lt_mul_of_pos_left less (slope_pos j)))
  exact ((b.profile_models g i).mono (Set.subset_univ _)).uniq mm mem_box_self

end Band
end Grid
end

/-!
## Symmetries on a decoded sheet

To build in the periods even for data which are not periodic, we
wind around twice (time and last coordinate), then impose axial
symmetry by sampling and rotating. The rates here are normalized
reciprocal periods for the two windings, and radians per unit in the
axial coordinate.

These operations act independently on depth slices. They fix a sheet
on any slice where it is already correct, and preserve the desired
widths.
-/

section
namespace Grid

open scoped Matrix

def windR (i : Fin 4) (b : ℝ) : FieldData ℝ → FieldData ℝ :=
  Moire.raw (fun q => q i * b) (Pi.single i b⁻¹)

def turnR (θ : ℝ) (m : M ℝ) : M ℝ :=
  Ax.rotM θ * ((2 : ℝ)⁻¹ • (m + mᵀ)) * (Ax.rotM θ)ᵀ

def twillR (t y z : ℝ) (g : FieldData ℝ) (q : Q ℝ) : M ℝ :=
  turnR (q 1 * z) (windR 0 t (windR 3 y g) (Function.update q 1 0))

variable [Zoom]

def wind (i : Fin 4) (b : K) : FieldData K → FieldData K :=
  Moire.wrap (fun q => q i * b) (Pi.single i b⁻¹)

def spin (θ : K) (m : M K) : M K :=
  AxK.rotM θ * m * (AxK.rotM θ)ᵀ

def turn (θ : K) (m : M K) : M K :=
  spin θ ((2 : K)⁻¹ • (m + mᵀ))

def twill (t y z : K) (g : FieldData K) (q : Q K) : M K :=
  turn (q 1 * z) (wind 0 t (wind 3 y g) (Function.update q 1 0))

/-- Symmetry law on one depth slice. -/
structure Pose (t y z d : K) (f : FieldData K) : Prop where
  symm (p) : p 2 = d → (f p).IsSymm
  moves (p q) : p 2 = d → q 2 = d →
    IntK ((p 0 - q 0) * t) →
    IntK ((p 3 - q 3) * y) →
    f p = spin ((p 1 - q 1) * z) (f q)

variable {t y z d : K} {f : FieldData K}

theorem spin_zero [AxK.Theory] (m : M K) : spin 0 m = m := by
  rw [spin, AxK.rotM_zero, Matrix.transpose_one, one_mul, mul_one]

theorem turn_symm (θ : K) (m : M K) : (turn θ m).IsSymm := by
  rw [turn, spin, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm mᵀ m, mul_assoc]

theorem turn_of_symm (θ : K) {m : M K} (h : m.IsSymm) :
    turn θ m = spin θ m := by
  rw [turn, h.eq, ← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

theorem turn_add [AxK.Theory] (θ φ : K) (m : M K) :
    turn (θ + φ) m = spin θ (turn φ m) := by
  rw [turn, turn]
  simp only [spin, AxK.rotM_add, Matrix.transpose_mul, mul_assoc]

/-- For two inputs differing in this coordinate by an integer number
of turns, one can compare wound values by comparing the inputs with
this coordinate made equal. -/
private theorem wind_congr {i : Fin 4} {b : K} {p q : Q K}
    (hb : b ≠ 0) (n : IntK ((p i - q i) * b))
    (h : ∀ p' q' : Q K, p' i = q' i →
      (∀ j, j ≠ i → p' j = p j ∧ q' j = q j) → f p' = f q') :
    wind i b f p = wind i b f q := by
  let k := (p i - q i) * b
  let a := p - k • Pi.single i b⁻¹
  have e : a i = q i := by
    simp only [a, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      k, mul_assoc, mul_inv_cancel₀ hb, mul_one, sub_sub_cancel]
  have u : a + k • Pi.single i b⁻¹ = p := sub_add_cancel ..
  have c : wind i b f (a + k • Pi.single i b⁻¹) = wind i b f a :=
    Moire.moves _ _ _ n (by rw [u, e]; simp only [k, sub_mul, add_sub_cancel])
  rw [← u, c]
  apply Moire.congr
  · rw [e]
  · intro l _
    apply h
    · simp only [Pi.sub_apply, e]
    · intro j hj
      simp [a, Pi.single_eq_of_ne hj]

theorem pose_twill [AxK.Theory] (ht : t ≠ 0) (hy : y ≠ 0) (z d)
    (g : FieldData K) : Pose t y z d (twill t y z g) := by
  refine ⟨fun _ _ => turn_symm .., ?_⟩
  intro p q pd qd nt ny
  rw [twill, twill, ← turn_add, sub_mul, sub_add_cancel]
  apply congrArg
  refine wind_congr ht ?_ ?_
  · exact nt
  intro a b e h
  have h₁ : a 1 = b 1 := by
    rw [(h _ (by decide)).1, (h _ (by decide)).2,
      Function.update_self, Function.update_self]
  have h₂ : a 2 = b 2 := by
    rw [(h _ (by decide)).1, (h _ (by decide)).2]; exact pd.trans qd.symm
  have k := h 3 (by decide)
  apply wind_congr hy
  · rw [k.1, k.2]; exact ny
  · intro a' b' e' h'
    apply congrArg
    funext j
    fin_cases j
    · exact (h' _ (by decide)).1.trans (e.trans (h' _ (by decide)).2.symm)
    · exact (h' _ (by decide)).1.trans (h₁.trans (h' _ (by decide)).2.symm)
    · exact (h' _ (by decide)).1.trans (h₂.trans (h' _ (by decide)).2.symm)
    · exact e'

/-- Passing a slice which is already correct through both windings. -/
private theorem Pose.wind_pair [AxK.Theory] (ht : t ≠ 0) (hy : y ≠ 0)
    (P : Pose t y z d f) {g : FieldData K} (h : ∀ q, q 2 = d → g q = f q)
    (q) (hq : q 2 = d) :
    wind 0 t (wind 3 y g) q = f q := by
  apply Moire.same
  intro j hj
  apply Moire.same
  intro k hk
  let b := q - j • Pi.single 0 t⁻¹ - k • Pi.single 3 y⁻¹
  have hz : b 1 = q 1 := by simp [b]
  have hd : b 2 = d := by simp [b, hq]
  have e : f q = spin ((q 1 - b 1) * z) (f b) := by
    apply P.moves q b hq hd
    · simpa [b, mul_assoc, ht] using hj
    · simpa [b, mul_assoc, hy] using hk
  rw [h b hd, e, hz, sub_self, zero_mul, spin_zero]

theorem Pose.twill [AxK.Theory] (ht : t ≠ 0) (hy : y ≠ 0)
    (P : Pose t y z d f) {g : FieldData K} (h : ∀ q, q 2 = d → g q = f q)
    (q) (hq : q 2 = d) :
    Grid.twill t y z g q = f q := by
  have e := P.moves q (Function.update q 1 0) hq hq
    (by simp) (by simp)
  rw [Function.update_self, sub_zero] at e
  have hd : Function.update q 1 0 2 = d := hq
  rw [Grid.twill, P.wind_pair ht hy h _ hd, turn_of_symm _ (P.symm _ hd)]
  exact e.symm

/-! ### Preservation of a sheet -/

private theorem reads_wind {b : K} {a : Hy ℝ} (i) (rb : Reads b a)
    (hb : b ≠ 0) {F : Hy (FieldData ℝ)} (m : ModelsOn f F Set.univ) :
    ModelsOn (wind i b f) (windR i a F) Set.univ := by
  apply m.moire
  · exact fun _ _ _ r => (r.apply i).mul rb
  · apply reads_pi_iff.mpr
    intro j
    rcases eq_or_ne j i with rfl | n
    · simpa only [Pi.single_eq_same] using rb.inv hb
    · simpa only [Pi.single_eq_of_ne n] using (Reads.zero (A:=K) (R:=ℝ))
  · exact fun _ _ _ _ => Set.mem_univ _

private theorem reads_turn [AxK.Theory] {m : M K} {g : Hy (M ℝ)} {θ : K} {t : Hy ℝ}
    (a : Reads θ t) (b : Reads m g) : Reads (turn θ m) (turnR t g) := by
  have c := AxK.model_rotM (Set.mem_univ _) a
  have d : Reads (2:K)⁻¹ (2:ℝ)⁻¹ := (Reads.ofNat 2).inv (by norm_num)
  have e : Reads mᵀ gᵀ := reads_matrix_iff.mpr fun i j => reads_matrix_iff.mp b j i
  exact (c.mul (d.smul (b.add e))).mul
    (reads_matrix_iff.mpr fun i j => reads_matrix_iff.mp c j i)

private def Thin (d : K) (r : Q ℝ) (f : FieldData K) : Prop :=
  ∀ p : Q K, p 2 = d → Hol f (box r p)

private theorem arg_small {i} {p q : Q K} {r : Q ℝ} {a : K}
    (hb : Price (-(r i)) a) (hq : q ∈ box r p) :
    q i * a ∈ disc 0 (p i * a) := by
  apply mem_disc.mpr
  rw [← sub_mul]
  simpa only [add_neg_cancel] using (mem_box.mp hq i).mul_price hb

private theorem Thin.wind [ElemTheory] {r : Q ℝ} {i : Fin 4} {a : K}
    (h : Thin d r f) (hi : 2 ≠ i) (ha : Price (-(r i)) a) :
    Thin d r (wind i a f) := by
  intro p hp
  refine Moire.hol_comp (fun q : Q K => q i * a) _ _ (g:=id) (p i * a)
    ((Hol.id.apply i).mul (.const a)) (fun _ hq => arg_small ha hq) ?_
  intro j _
  let v := j • Pi.single i a⁻¹
  refine (h (p - v) ?_).comp (Hol.id.sub (Hol.const v)) ?_
  · simp [v, hp, Pi.single_eq_of_ne hi]
  · intro q hq
    apply mem_box.mpr
    intro k
    simpa only [Pi.sub_apply, v, id, sub_sub_sub_cancel_right] using mem_box.mp hq k

private theorem Thin.twill [ElemTheory] [AxK.Theory] {r : Q ℝ}
    (h : Thin d r f)
    (ht : Price (-(r 0)) t) (hy : Price (-(r 3)) y) (hz : Price (-(r 1)) z) :
    Thin d r (twill t y z f) := by
  intro p hp
  have pair := (h.wind (by decide) hy).wind (by decide) ht
  let u (q : Q K) := Function.update q 1 0
  have a : Hol u (box r p) := by
    apply hol_pi_iff.mpr
    intro i
    rcases eq_or_ne i 1 with rfl | n
    · exact (Hol.const 0).congr fun q _ => rfl
    · exact (Hol.id.apply i).congr fun q _ => (Function.update_of_ne n ..).symm
  have m : Set.MapsTo u (box r p) (box r (u p)) := by
    intro q hq
    apply mem_box.mpr; intro i
    rcases eq_or_ne i 1 with rfl | n
    · simp [u]
    · simpa only [u, Function.update_of_ne n] using mem_box.mp hq i
  have b := (pair (u p) hp).comp a m
  have c := (AxK.hol_rotM (p 1 * z)).comp
    ((Hol.id.apply 1).mul (.const z)) (fun _ hq => arg_small (r:=r) hz hq)
  exact (c.mul ((Hol.const (2:K)⁻¹).smul (b.add b.transposeZ))).mul c.transposeZ

private theorem zero_pose (t y z d : K) : Pose t y z d (fun _ => 0) where
  symm _ _ := Matrix.isSymm_zero
  moves _ _ _ _ _ _ := by simp [spin]

theorem models_twill [AxK.Theory]
    (ht : t ≠ 0) (hy : y ≠ 0) {T Y Z : Hy ℝ} (rt : Reads t T) (ry : Reads y Y)
    (rz : Reads z Z)
    {F : Hy (FieldData ℝ)} (h : ModelsOn f F Set.univ) :
    ModelsOn (twill t y z f) (twillR T Y Z F) Set.univ := by
  intro p _ q hq
  apply reads_turn ((hq.apply 1).mul rz)
  apply reads_wind 0 rt ht (reads_wind 3 ry hy h) (Set.mem_univ _)
  apply reads_pi_iff.mpr
  intro i
  rcases eq_or_ne i 1 with rfl | n
  · exact Reads.zero (A:=K) (R:=ℝ)
  · simpa only [Function.update_of_ne n] using hq.apply i

omit [Zoom] in
theorem tick_lower {x : ℝ} (hx : 0 < x) (n : ℕ) :
    8 * x ≤ tick x n := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((by norm_num : (8:ℝ) ≤ 9).trans (key_lower n)) hx.le

theorem Sheet.twill [AxK.Theory] [ElemTheory] {x n} {F : Hy (FieldData ℝ)}
    (h : Sheet x n f F) (hx : 0 < x)
    (ht : t ≠ 0) (hy : y ≠ 0) {T Y Z : Hy ℝ} (rt : Reads t T) (ry : Reads y Y)
    (rz : Reads z Z)
    (pt : Price (-(4*x)) t) (py : Price (-(4*x)) y) (pz : Price (-(4*x)) z) :
    Sheet x n (twill t y z f) (twillR T Y Z F) := by
  have g {d e} (he : 8 * x ≤ e) (s : Thin d (rate e) f) :
      Thin d (rate e) (Grid.twill t y z f) := by
    have k (j : Fin 4) : -(rate e j) ≤ -(4*x) := by
      have a := mul_le_mul_of_nonneg_left he (slope_pos j).le
      have b := mul_le_mul_of_nonneg_right (slope_range j).1 (by positivity : 0 ≤ 8*x)
      unfold rate
      linarith only [a, b, hx]
    exact s.twill (pt.mono (k _)) (py.mono (k _)) (pz.mono (k _))
  refine ⟨models_twill ht hy rt ry rz h.reads,
    fun p => g (tick_lower hx n) (fun p _ => h.hol p) p rfl, ?_, ?_⟩
  · intro p d hd e
    exact g hd (fun q k => h.sharp hd (by rwa [k])) p rfl
  · intro p np
    by_contra d
    refine np ((zero_pose _ _ _ _).twill ht hy ?_ p rfl)
    intro q k
    exact by_contra fun nq => d (by rw [← k]; exact h.support nq)

end Grid
end

/-!
## A sleeve as a Cartesian metric piece

Descend from pocket coordinates when pose laws hold. Here the
piece will be supported well inside the chart tube, and is given by
the pocket formula on the tube and zero elsewhere.

We work with the twill frequencies that give the desired physical
periods (and axial symmetry), as well as the chart deck symmetry.
-/

section
open scoped ZoomCalc.ZMove ZoomCalc.ZRead

open Grid T.Glide
open scoped Matrix

section

variable {R : Type} [Field R]

def clock (b : Ann R) (π ν : R) : R := b.pocketUnit * b.red * ν / (2*π)
def drum (b : Ann R) (π : R) : R := b.a⁻¹ / (2*π)
def wheel (b : Ann R) : R := b.pocketUnit / 3

end

variable [Zoom]

abbrev SetUp (b : Ann K) (ν : K) (f : FieldData K) : Prop :=
  ∀ d, Pose (clock b K.pi ν) (drum b K.pi) (wheel b) d f

open Classical in
/-- Cartesian field from a pocket formula; zero off the tube. -/
def sash (b : Ann K) (f : FieldData K) (x : Q K) : Grid.M K :=
  if h : ∃ q ∈ b.band, b.chart q = x then f (b.unpocket h.choose) else 0

variable {b : Ann K} {w : ℝ} (hb : b.Regular w)

private theorem t_diff (p q : Q K) (ν : K) :
    (p 0 - q 0) * clock b K.pi ν =
      ν * (b.pocket p 0 - b.pocket q 0) / (2*K.pi) := by
  simp [Ann.pocket, clock]
  ring

private theorem y_diff (p q : Q K) :
    (p 3 - q 3) * drum b K.pi =
      (b.pocket p 3 - b.pocket q 3) / (2*K.pi) := by
  simp [Ann.pocket, drum]
  ring

private theorem z_diff (p q : Q K) :
    (p 1 - q 1) * wheel b = b.pocket p 1 - b.pocket q 1 := by
  simp [Ann.pocket, wheel]
  ring

variable {ν : K} {f : FieldData K}

include hb in
theorem SetUp.spin (h : SetUp b ν f) (p q : Q K) (d : p 2 = q 2)
    (t : IntK (ν * (p 0 - q 0) / (2*K.pi)))
    (y : Turn (p 3 - q 3)) :
    f (b.unpocket p) = Grid.spin (p 1 - q 1) (f (b.unpocket q)) := by
  have e : b.unpocket p 2 = b.unpocket q 2 := congrArg b.x d
  have k := (h _).moves _ _ e rfl
  rw [t_diff, y_diff, z_diff, hb.pocket_unpocket, hb.pocket_unpocket] at k
  exact k t y

theorem sash_off {x} (hx : x ∉ b.tube) (h : b.Regular w) :
    sash b f x = 0 := by
  rw [sash, dite_eq_right]
  rintro ⟨q,hq,rfl⟩
  exact hx (h.toCharted.into hq)

theorem SetUp.sash_symm (h : SetUp b ν f) (x) : (sash b f x).IsSymm := by
  rw [sash]; split
  · exact (h _).symm _ rfl
  · exact Matrix.isSymm_zero

section
variable [AxK.Theory]

theorem rotM_turn {z} (hz : Turn z) : AxK.rotM z = 1 := by
  obtain ⟨n,hn⟩ := hz
  have j : (2*K.pi) ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  have rz := hn.mul ((Reads.ofNat 2).mul Reads.pi_const)
  rw [div_mul_cancel₀ _ j] at rz
  rw [← AxK.rotM_zero]
  apply (AxK.model_rotM (Set.mem_univ _) rz).uniq
  refine (AxK.model_rotM (Set.mem_univ _) Reads.zero).congr (.of_forall ?_)
  intro i
  have s : Real.sin (n * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 n
  change Ax.rotM 0 = Ax.rotM (n * (2 * Real.pi))
  rw [Ax.rotM, Ax.rotM, s, Real.cos_int_mul_two_pi, Real.cos_zero, Real.sin_zero]

include hb

theorem SetUp.sash_chart (h : SetUp b ν f) {q} (hq : q ∈ b.band) :
    sash b f (b.chart q) = f (b.unpocket q) := by
  have e : ∃ p ∈ b.band, b.chart p = b.chart q := ⟨_,hq,rfl⟩
  rw [sash, dite_eq_left e]
  obtain ⟨t,z,d,y⟩ := (hb.chart_eq e.choose_spec.1 hq).mp e.choose_spec.2
  simp only [Pi.sub_apply] at t z d y
  exact (h.spin hb _ _ (sub_eq_zero.mp d) (by simp [t]) y).trans (by
    rw [Grid.spin, rotM_turn z, one_mul, Matrix.transpose_one, mul_one])

theorem SetUp.sash_pocket (h : SetUp b ν f) {q} (hq : q ∈ b.pocketBand) :
    sash b f (b.pocketChart q) = f q := by
  have qp : b.pocket q ∈ b.band := hq
  rw [Ann.pocketChart, Function.comp_apply, h.sash_chart hb qp, hb.unpocket_pocket]

theorem SetUp.sash_moves (h : SetUp b ν f) {t : K}
    (ht : IntK (ν * t / (2*K.pi))) (x : Q K) (z : K) :
    sash b f (AxK.shiftT t (AxK.rot z x)) = Grid.spin z (sash b f x) := by
  by_cases hx : x ∈ b.tube
  · obtain ⟨q,hq,rfl⟩ := hb.onto hx
    have d : slide t z q 2 = q 2 := by simp [slide]
    have hq' : slide t z q ∈ b.band := show b.Wide _ by rw [d]; exact hq
    rw [← hb.chart_slide hq, h.sash_chart hb hq', h.sash_chart hb hq]
    rw [h.spin hb _ _ d (by simpa [slide] using ht) (by simp [Turn, slide])]
    simp [slide]
  · have hy : AxK.shiftT t (AxK.rot z x) ∉ b.tube := by
      show ¬ b.Wide _
      rw [hb.pitch_time, hb.pitch_rot]; exact hx
    rw [sash_off hx hb, sash_off hy hb, Grid.spin, mul_zero, zero_mul]

theorem SetUp.sash_time (h : SetUp b ν f) {t : K}
    (ht : IntK (ν * t / (2*K.pi))) (x) :
    sash b f (AxK.shiftT t x) = sash b f x := by
  simpa only [AxK.rot_zero, spin_zero] using h.sash_moves hb ht x 0

theorem SetUp.sash_axial (h : SetUp b ν f) (z : K) (x) :
    sash b f (AxK.rot z x) =
      AxK.rotM z * sash b f x * (AxK.rotM z)ᵀ := by
  simpa only [AxK.shiftT_zero, Grid.spin] using h.sash_moves hb (t:=0) (by simp) x z

end

/-! ### Conversely, encoding on a depth slice -/

include hb

private theorem chart_pose {p q : Q K} (hp : p ∈ b.band) (hq : q ∈ b.band)
    (d : p 2 = q 2) (y : Turn (p 3 - q 3)) :
    b.chart p = AxK.shiftT (p 0 - q 0) (AxK.rot (p 1 - q 1) (b.chart q)) := by
  rw [← hb.chart_slide hq]
  apply (hb.chart_eq hp _).mpr
  · change p 0 - (q 0 + (p 0 - q 0)) = 0 ∧
      Turn (p 1 - (q 1 + (p 1 - q 1))) ∧
      p 2 - (q 2 + 0) = 0 ∧ Turn (p 3 - (q 3 + 0))
    simpa [d, Turn] using y
  · change b.Wide (q 2 + 0)
    rw [add_zero]; exact hq

theorem pose_pocket {d : K} (band : b.Wide (b.atDepth d))
    {g : FieldData K}
    (s : ∀ x, (g x).IsSymm)
    (t : ∀ t, IntK (ν * t / (2*K.pi)) → ∀ x, g (AxK.shiftT t x) = g x)
    (r : ∀ z x, b.level x = d →
      g (AxK.rot z x) = AxK.rotM z * g x * (AxK.rotM z)ᵀ) :
    Pose (clock b K.pi ν) (drum b K.pi) (wheel b) d (g ∘ b.pocketChart) := by
  refine ⟨fun _ _ => s _, ?_⟩
  intro p q pd qd tp yp
  have pq := pd.trans qd.symm
  have pb : b.pocket p ∈ b.band := show b.Wide (b.atDepth _) by rwa [pd]
  have qb : b.pocket q ∈ b.band := show b.Wide (b.atDepth _) by rwa [qd]
  have pq' : b.pocket p 2 = b.pocket q 2 := congrArg b.atDepth pq
  rw [t_diff] at tp; rw [y_diff] at yp; rw [z_diff]
  have dq : b.level (b.pocketChart q) = d := (Door.level_chart hb qb).trans qd
  simp only [Function.comp_apply, Ann.pocketChart]
  rw [chart_pose hb pb qb pq' yp, t _ tp]
  exact r _ _ dq

omit hb

/-! ### Rendering and widths -/

def sashR (b : Ann ℝ) (f : FieldData ℝ) (x : Q ℝ) : Grid.M ℝ :=
  if |b.level x| < b.a * b.quiet / 2 then f (b.unpocket (b.anyRaw x)) else 0

variable {r : Hy (Ann ℝ)}

include hb in
theorem unpocket_models (l : b.Link r) :
    ModelsOn b.unpocket r.unpocket Set.univ := by
  have u : Reads b.pocketUnit r.pocketUnit := l.len.div l.a hb.a.pos.ne'
  unfold Ann.unpocket Ann.x
  zread [u, l.red, l.pdag, l.a] <;>
    first | exact hb.red_pos.ne' | exact hb.pocketUnit_pos.ne'

include hb in
theorem pocket_lifts : LiftsOn b.pocketChart b.pocketBand := by
  refine hb.chart_reg.lifts.comp ?_ (fun _ h => h)
  unfold Ann.pocket Ann.atDepth
  zmove

theorem unpocket_hol : Hol b.unpocket Set.univ := by
  unfold Ann.unpocket Ann.x
  zmove

private theorem pos_low {y : K} (h : Pos w y) : Low w y := by
  simpa only [neg_neg, inv_inv] using h.inv.inv (inv_ne_zero h.pos.ne')

private theorem low_three : ExactPrice 0 (3:K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (3:ℝ) ≠ 0)

include hb
theorem red_price : ExactPrice 0 b.red := by
  have h := low_three.sqrt (by norm_num)
  rwa [hb.red, ← show 0 / (2:ℝ) = 0 by norm_num]

theorem unit_price : Price (-(2*w)) b.pocketUnit := by
  rw [show -(2*w) = -w-w by ring]
  exact hb.len.val.div (pos_low hb.a)

theorem unit_low : Low (2*w) b.pocketUnit := by
  rw [show 2*w = w - -w by ring]
  exact (pos_low hb.len).div hb.a.val hb.a.pos.ne'

theorem level_small {l : K} (h : High (2*w) l) :
    |l| < b.a * b.quiet / 2 := by
  have p := (pos_low hb.a).mul (pos_low hb.quiet)
  have q := p.div (Price.ofNat 2) (by norm_num)
  rw [sub_zero, ← two_mul] at q
  have m := h.abs_lt q
  rwa [abs_of_pos (div_pos (mul_pos hb.a.pos hb.quiet.pos) (by norm_num : 0 < (2:K)))] at m

theorem tube_of_small {x} (h : High (2*w) (b.level x)) : x ∈ b.tube :=
  Door.tube hb (level_small hb h).le

theorem pocket_of_small {q} (h : High (2*w) (q 2)) : q ∈ b.pocketBand :=
  Door.band hb (level_small hb h).le

theorem high_unpocket {p : ℝ} {q q' : Q K} (h : High (p + 2*w) (q - q')) :
    High p (b.unpocket q - b.unpocket q') := by
  have a (i) : High (p + 2*w) (q i - q' i) := h.apply i
  have u := unit_low hb
  have v : p ≤ -w + (p + 2*w) := by linarith only [hb.width]
  apply high_pi_iff.mpr
  intro i; fin_cases i
  · change High p (_ / b.red / _ - _ / b.red / _)
    rw [← sub_div, ← sub_div]
    simpa only [sub_zero, add_sub_cancel_right] using
      ((a 0).div (red_price hb).low).div u
  · change High p (_ * (3:K) / _ - _ * 3 / _)
    rw [← sub_div, ← sub_mul]
    simpa only [add_zero, add_sub_cancel_right] using
      ((a 1).mul_price low_three.price).div u
  · change High p (b.a * (_ - _) - b.a * (_ - _))
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact (hb.a.val.mul_high (a 2)).mono v
  · change High p (_ * b.a - _ * b.a)
    rw [← sub_mul, mul_comm]
    exact (hb.a.val.mul_high (a 3)).mono v

/-- Pay for the change of coordinates in a width on the tube. -/
theorem hol_in_tube {g : FieldData K} {p : ℝ} {x : Q K} (hp : 0 ≤ p)
    (hf : ∀ q, Hol f (disc p q))
    (e : ∀ q ∈ b.band, g (b.chart q) = f (b.unpocket q))
    (hx : disc (p + 2*w + w) x ⊆ b.tube) : Hol g (disc (p + 2*w + w) x) := by
  obtain ⟨q,hq,rfl⟩ := hb.onto (hx mem_disc_self)
  let x := b.chart q
  let c := (q 1, q 3)
  have hc : (c, x) ∈ b.branches := ⟨q,hq,by simp [c],by simp [c],rfl⟩
  have r : 0 ≤ p + 2*w := add_nonneg hp (mul_nonneg (by norm_num) hb.width)
  have hu : Hol (b.unchart c) (disc (p + 2*w + w) x) :=
    (hb.unchart_reg.hol _ hc).comp (f := fun y => (c,y)) (by zmove)
      fun _ hy => by
        rw [disc_prod]
        exact ⟨mem_disc_self, disc_anti (le_add_of_nonneg_left r) hy⟩
  have hit (y) (hy : y ∈ disc (p + 2*w + w) x) :
      b.unpocket (b.unchart c y) ∈ disc p (b.unpocket q) ∧
      f (b.unpocket (b.unchart c y)) = g y := by
    obtain ⟨q',hq',rfl,h⟩ := Door.chart_near hb r hq (hx hy) hy
    have j (i) : |q' i - q i| < 2 :=
      (((h.apply i).mono r).abs_lt ExactPrice.one.low).trans (by norm_num)
    rw [hb.unchart_chart (c:=c) hq' (j 1) (j 3)]
    exact ⟨high_unpocket hb h, (e _ hq').symm⟩
  have hv := (unpocket_hol (b:=b)).comp hu (fun _ _ => Set.mem_univ _)
  exact ((hf _).comp hv (fun y hy => (hit y hy).1)).congr (fun y hy => (hit y hy).2)

section
variable [AxK.Theory]
variable (hs : SetUp b ν f) (supp : ∀ q, f q ≠ 0 → High (2*w) (q 2))
include hs supp

theorem sash_support {x} (h : sash b f x ≠ 0) : High (2*w) (b.level x) := by
  have hx : x ∈ b.tube := by_contra fun n => h (sash_off n hb)
  obtain ⟨q,hq,rfl⟩ := Door.exists_pocket hb hx
  rw [hs.sash_pocket hb hq] at h
  rw [Door.level_chart hb hq]; exact supp q h

theorem sash_hol {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ q, Hol f (disc p q)) (x) :
    Hol (sash b f) (disc (p + 2*w + w) x) := by
  have yd {y} (h : y ∈ disc (p + 2*w + w) x) :
      High (2*w) (b.level y - b.level x) :=
    (Door.high_level hb h).mono (le_add_of_nonneg_left hp)
  by_cases hx : High (2*w) (b.level x)
  · apply hol_in_tube hb hp hf (fun _ hq => hs.sash_chart hb hq)
    intro y hy
    exact tube_of_small hb (by simpa only [sub_add_cancel] using (yd hy).add hx)
  · refine (Hol.const 0).congr (fun y hy => Eq.symm ?_)
    by_contra h
    exact hx (by
      simpa only [sub_sub_cancel] using (sash_support hb hs supp h).sub (yd hy))

theorem sash_models [Geo.Locate] {F : Hy (FieldData ℝ)}
    (l : b.Link r) (m : ModelsOn f F Set.univ) :
    ModelsOn (sash b f) (sashR r F) Set.univ := by
  intro x _ X hX
  have g : Reads |b.level x| |r.level X| :=
    (l.a.mul ((l.pitch (Set.mem_univ _) hX).sub l.pdag)).abs
  have a : Reads (b.a * b.quiet / 2) (r.a * r.quiet / 2) :=
    (l.a.mul l.quiet).div (Reads.ofNat _) (by norm_num)
  unfold sashR
  by_cases h : Ev (|r.level X| < r.a * r.quiet / 2)
  · have ht := Door.tube hb (g.le a (h.mono fun s => s.le))
    obtain ⟨q,hq,rfl,rq⟩ := l.toLink.reads_anyRaw hb.toRegular ht hX
    rw [hs.sash_chart hb hq]
    have rf := m (Set.mem_univ _) (unpocket_models hb l (Set.mem_univ _) rq)
    exact rf.congr (h.mono fun h => (ite_eq_left h).symm)
  · have e : sash b f x = 0 := by_contra fun u =>
      h (g.ev_lt a (level_small hb (sash_support hb hs supp u)))
    rw [e]; exact Reads.zero.congr ((ev_not.mpr h).mono fun h => (ite_eq_right h).symm)

end

variable {N : Hy ℝ}

theorem rates_read (l : b.Link r) (n : Reads ν N) :
    Reads (clock b K.pi ν) (clock r Real.pi N) ∧
    Reads (drum b K.pi) (drum r Real.pi) ∧
    Reads (wheel b) (wheel r) := by
  have u := l.len.div l.a hb.a.pos.ne'
  have t := (Reads.ofNat 2).mul Reads.pi_const
  have j := mul_ne_zero (by norm_num : (2:K) ≠ 0) K.pi_pos.ne'
  exact ⟨(((u.mul l.red).mul n).div t j), (l.a.inv hb.a.pos.ne').div t j,
    u.div (Reads.ofNat 3) (by norm_num)⟩

omit hb in
private theorem twoPi_low : Low 0 (2*K.pi) := by
  have p : ExactPrice 0 K.pi := ExactPrice.real Real.pi_ne_zero
  have q : ExactPrice 0 (2:K) := by
    simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)
  simpa only [zero_add] using q.low.mul p.low

theorem rates_price (n : Price (-w) ν) :
    Price (-(4*w)) (clock b K.pi ν) ∧
    Price (-(4*w)) (drum b K.pi) ∧
    Price (-(4*w)) (wheel b) :=
  ⟨((((unit_price hb).mul (red_price hb).price).mul n).div twoPi_low).mono
      (by linarith only [hb.width]),
    (hb.a.inv.div twoPi_low).mono (by linarith only [hb.width]),
    ((unit_price hb).div low_three.low).mono (by linarith only [hb.width])⟩

theorem rates_pos (n : 0 < ν) :
    0 < clock b K.pi ν ∧ 0 < drum b K.pi :=
  let p := mul_pos (by norm_num : 0 < (2:K)) K.pi_pos
  ⟨div_pos (mul_pos (mul_pos hb.pocketUnit_pos hb.red_pos) n) p,
    div_pos (inv_pos.mpr hb.a.pos) p⟩

end

/-!
## Cold storage of a sleeve

Here is the real decoder for a checkpoint payload, used to
reconstruct a special sleeve in forming the metric at ingress
(after the first step). It is always interpretable in K, and
has the special widths and symmetries needed.

For the round trip: given a suitable outgoing metric we can build
a payload which this decoder will read correctly throughout
the required depth range in K.
-/

open Grid T.Glide

variable [Request] [Design] [Forecast]

def bins : ℕ := 200 * c 63

/-- Real decoder for a sleeve. -/
def cold (r : Ann ℝ) (a : Almanac ℝ) (f : Cloth ℝ) : Cloth ℝ :=
  sashR r (twillR (clock r Real.pi a.time.inherited) (drum r Real.pi) (wheel r)
    (rime a.X bins f))

variable [Zoom]

def unfoldSheet (b : Ann K) (s : Slip) (X : Hy ℝ) (f : Hy (Cloth ℝ)) : Cloth K :=
  twill (clock b K.pi s.time.inherited) (drum b K.pi) (wheel b)
    (image s.x X bins f)

def unfoldSleeve (b : Ann K) (s : Slip) (X : Hy ℝ) (f : Hy (Cloth ℝ)) : Cloth K :=
  sash b (unfoldSheet b s X f)

/-- Adequacy for cold storage. -/
structure Facility (b : Ann K) (s : Slip) (r : Hy (Ann ℝ)) (a : Hy (Almanac ℝ)) : Prop
    extends Clock b s r a where
  regular : b.Regular s.x
  fee : Price (-s.x) s.time.inherited

def Window (s : Slip) (l : K) : Prop :=
  5e-8 * Hall.collar s.X ≤ l ∧ l ≤ 600 * (s.X ^ 10)⁻¹

open scoped Matrix in
/-- Properties required for the round trip. -/
structure Fit (b : Ann K) (s : Slip) (g : Cloth K) : Prop where
  lifts : LiftsOn g Set.univ
  price (x) : Price 0 (g x)
  symm (x) : (g x).IsSymm
  time (t) : IntK (s.time.inherited * t / (2*K.pi)) → ∀ x, g (AxK.shiftT t x) = g x
  axial (z x) : Window s (b.level x) →
    g (AxK.rot z x) = AxK.rotM z * g x * (AxK.rotM z)ᵀ
  wx (q d) : q ∈ b.pocketBand → Window s (q 2) → ExactPrice d (q 2) →
    Hol (g ∘ b.pocketChart) (box (rate (0.99*d)) q)

namespace Facility

variable {b : Ann K} {s : Slip} {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)}

private theorem ticks (s : Slip) :
    tick s.x 0 < s.x * 10 ∧ Depth.W s.x < tick s.x bins := by
  unfold tick key Depth.W Depth.D0 bins Depth.U
  push_cast
  constructor
  · exact mul_lt_mul_of_pos_left (by norm_num) s.pos
  · linarith only [s.pos]

variable (h : Facility b s r a)
include h

theorem window_pos {l} (u : Window s l) : 0 < l :=
  (mul_pos (by norm_num) h.toClock.collar_pos).trans_le u.1

theorem span {l} (u : Window s l) :
    ∃ d, ExactPrice d l ∧ s.x * 10 ≤ d ∧ d ≤ Depth.W s.x := by
  have x : ExactPrice (-s.x) s.X := h.toClock.X_eq.symm ▸ .mon _
  have lip : Price (s.x * 10) (600 * (s.X ^ 10)⁻¹) := by
    rw [show s.x * 10 = 0 + -(↑(10:ℕ) * -s.x) by push_cast; ring]
    exact (Price.ofNat 600).mul (x.pow _).inv.price
  have W : ExactPrice (Depth.W s.x) (Hall.collar s.X) := by
    rw [show Depth.W s.x = ↑(2:ℕ) * -(↑(c 63) * -s.x) by
      unfold Depth.W Depth.D0 Depth.U; push_cast; ring]
    exact (x.pow _).inv.pow _
  obtain ⟨d,dd⟩ := exists_exact (h.window_pos u).ne'
  have r := (abs_of_pos (h.window_pos u)).le.trans (u.2.trans (le_abs_self _))
  refine ⟨d,dd,le_of_not_gt fun e => dd.low ((lip.of_abs_le r).high e), ?_⟩
  have k : ExactPrice 0 (5e-8 : K) := by
    rw [← show K.real 5e-8 = 5e-8 by norm_num [map_ofNat, div_eq_mul_inv]]
    exact .real (by norm_num)
  have t := k.low.mul W.low
  rw [zero_add] at t
  have p := mul_pos (by norm_num : (0:K) < 5e-8) h.toClock.collar_pos
  exact le_of_not_gt fun e =>
    t.of_abs_le ((abs_of_pos p).le.trans (u.1.trans (le_abs_self _))) (dd.price.high e)

theorem small {l} (u : Window s l) : High (2*s.x) l := by
  obtain ⟨d,dd,e,_⟩ := h.span u
  exact dd.price.high (by linarith only [e,s.pos])

theorem band : Band s.x a.X := ⟨s.pos, h.step⟩

variable [FilterTheory] [TransferTheory] [AxK.Theory] [ElemTheory]

omit [FilterTheory] [TransferTheory] [ElemTheory] in
theorem posed (f : Hy (Cloth ℝ)) : SetUp b s.time.inherited (unfoldSheet b s a.X f) := by
  obtain ⟨t,y⟩ := rates_pos h.regular h.freq
  exact fun d => pose_twill t.ne' y.ne' _ _ _

theorem sheet (f : Hy (Cloth ℝ)) :
    Sheet s.x bins (unfoldSheet b s a.X f)
      (twillR (clock r Real.pi a.time.inherited) (drum r Real.pi) (wheel r)
        (rime a.X bins f)) := by
  obtain ⟨rt,ry,rz⟩ := rates_read h.regular h.chart h.date.time.inherited
  obtain ⟨pt,py,pz⟩ := rates_price h.regular h.fee
  obtain ⟨t,y⟩ := rates_pos h.regular h.freq
  exact (h.band.sheet _ f).twill s.pos t.ne' y.ne' rt ry rz pt py pz

theorem support (f : Hy (Cloth ℝ)) (q) (hq : unfoldSheet b s a.X f q ≠ 0) :
    High (2*s.x) (q 2) :=
  ((h.sheet f).support hq).high (by linarith only [tick_lower s.pos 0, s.pos])

theorem models [Geo.Locate] (f : Hy (Cloth ℝ)) :
    ModelsOn (unfoldSleeve b s a.X f) (cold r a f) Set.univ :=
  sash_models h.regular (h.posed f) (h.support f) h.chart (h.sheet f).reads

theorem read [Geo.Locate] (f : Hy (Cloth ℝ)) :
    ArcticRead s (unfoldSleeve b s a.X f) (cold r a f) := by
  have P := h.posed f
  refine ⟨h.models f, P.sash_symm, P.sash_time h.regular, P.sash_axial h.regular,
    ⟨⟨_, h.models f⟩, fun x => ?_⟩⟩
  let e := tick s.x bins
  have e0 : 0 < e := tick_pos s.pos bins
  have p0 : 0 ≤ 2 * e := (mul_pos (by norm_num) e0).le
  have gap : 2*e + 2*s.x + s.x ≤ s.x * c 91 := by
    unfold e tick bins key
    push_cast
    price [s.pos]
  refine (sash_hol h.regular P (h.support f) p0 ?_ x).mono (disc_anti gap)
  intro q
  refine ((h.sheet f).hol q).mono ?_
  intro p d
  apply mem_box.mpr
  intro i
  have s := (slope_range i).2.trans (by norm_num : (1.095:ℝ) ≤ 2)
  exact ((mem_disc.mp d).apply i).mono (mul_le_mul_of_nonneg_right s e0.le)

omit [FilterTheory] [TransferTheory] [AxK.Theory] [ElemTheory] in
theorem box_inside {q : Q K} {d : ℝ} (lo : 8*s.x ≤ d) (hd : ExactPrice d (q 2))
    {d'} (lo' : 0.99*d ≤ d') :
    box (rate d') q ⊆ b.pocketBand := by
  intro p hp
  apply pocket_of_small h.regular
  have k := mem_box.mp hp 2
  have j : High (2*s.x) (p 2 - q 2) :=
    k.mono (by change _ ≤ 1.095 * d'; linarith only [lo, lo', s.pos])
  simpa only [sub_add_cancel] using j.add
    (hd.price.high (by linarith only [lo,s.pos]))

theorem wx (f : Hy (Cloth ℝ)) (q : Q K) (d) (lo : 8*s.x ≤ d) (hd : ExactPrice d (q 2)) :
    Hol (unfoldSleeve b s a.X f ∘ b.pocketChart) (box (rate d) q) := by
  refine ((h.sheet f).sharp lo hd).congr (fun p hp => ?_)
  exact ((h.posed f).sash_pocket h.regular
    (h.box_inside lo hd (by linarith only [lo,s.pos]) hp)).symm

variable {g : Cloth K} (i : Fit b s g)
include i

omit [TransferTheory] [AxK.Theory] [ElemTheory] in
theorem encode : ∃ f : Hy (Cloth ℝ),
    ModelsOn (g ∘ b.pocketChart) (data a.X f) b.pocketBand :=
  h.band.encode (i.lifts.comp (pocket_lifts h.regular) (fun _ _ => Set.mem_univ _))
    (fun _ _ => (i.price _).high (neg_neg_of_pos s.pos))

omit [ElemTheory] in
theorem decode {f : Hy (Cloth ℝ)}
    (m : ModelsOn (g ∘ b.pocketChart) (data a.X f) b.pocketBand)
    (x) (hx : Window s (b.level x)) :
    unfoldSleeve b s a.X f x = g x := by
  have hs := h.posed f
  have ht := tube_of_small h.regular (h.small hx)
  obtain ⟨q,hq,rfl⟩ := Door.exists_pocket h.regular ht
  rw [unfoldSleeve, hs.sash_pocket h.regular hq]
  rw [Door.level_chart h.regular hq] at hx
  have pose := pose_pocket h.regular (d := q 2) hq i.symm i.time
    (fun z x e => i.axial z x (by rwa [e]))
  obtain ⟨t,y⟩ := rates_pos h.regular h.freq
  refine pose.twill t.ne' y.ne' ?_ q rfl
  intro p e
  have hp : p ∈ b.pocketBand := by
    show b.Wide _; rw [e]; exact hq
  rw [← e] at hx
  obtain ⟨d,hd,l,u⟩ := h.span hx
  exact h.band.decode (h.window_pos hx).le hd ((ticks s).1.trans_le l)
    (u.trans_lt (ticks s).2)
    (m.mono (h.box_inside (by linarith only [l,s.pos]) hd le_rfl))
    (i.wx _ _ hp hx hd)

end Facility

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel
