module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArcsin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Ferry

/-!
# The bridge meridian in K

Lap, trial functions of radius and latitude, comparison lemmas and derivatives.
These functions are also our reference model for the perturbed rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith RealLinear TrigBox

open Ultra Set ZoomCalc

open scoped ZoomCalc.Ferry

def crownY (z : ℝ) := Real.arcsin (min (Real.sin 0.96) |z|)

variable [Zoom]

def crownYK (z : K) := K.arcsin (min (K.sin 0.96) |z|)

def coshK (t : K) := (K.exp t + K.exp (-t))/2
def sinhK (t : K) := (K.exp t - K.exp (-t))/2

def lapK (c y : K) := K.arcsin (K.sin y / K.sqrt (1 - c^2))
def lapRateK (c y : K) := K.cos y / K.sqrt (K.cos y ^ 2 - c^2)

def ridgeK (a y : K) := 0.5 + (a - 0.5) * coshK (lapK 0.5 y)

variable {x y c z : K} {X Y : Hy ℝ}

lemma crownY_reads (h : Reads z X) : Reads (crownYK z) (crownY X) :=
  (((Ferry.sci _ _ _).sin).min h.abs).arcsin

lemma expo (h : x ≤ 100) : ExpOK x :=
  (ExpOK.real 100).of_le (by simpa only [map_ofNat] using h)

lemma arcsin_box (x : K) : |x.arcsin| ≤ 2 := by
  ferry [x] via [Reads.arcsin]
  intro x
  rlinear [Real.neg_pi_div_two_le_arcsin x, Real.arcsin_le_pi_div_two x, Real.pi_le_four]

lemma cosh_reads (h : Reads x X) (b : |x| ≤ 100) : Reads (coshK x) (Real.cosh X) := by
  simp only [Real.cosh_eq]
  exact ((h.exp (expo ((le_abs_self _).trans b))).add
    (h.neg.exp (expo ((neg_le_abs _).trans b)))).div
    (.ofNat _) two_ne_zero

lemma sinh_reads (h : Reads x X) (b : |x| ≤ 100) : Reads (sinhK x) (Real.sinh X) := by
  simp only [Real.sinh_eq]
  exact ((h.exp (expo ((le_abs_self _).trans b))).sub
    (h.neg.exp (expo ((neg_le_abs _).trans b)))).div
    (.ofNat _) two_ne_zero

lemma cosh_ge (b : |x| ≤ 100) : 1 ≤ coshK x := by
  ferry [x] via [cosh_reads]
  · exact Real.one_le_cosh
  · exact b

lemma lap_box (c y : K) : |lapK c y| ≤ 2 := arcsin_box _

lemma lap_reads (h : Reads c X) (g : Reads y Y) (b : |c| < 1) :
    Reads (lapK c y) (lap X Y) :=
  (g.sin.div (Reads.one.sub (h.pow _)).sqrt
    (K.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr b))).ne').arcsin

lemma ridge_reads (h : Reads x X) (g : Reads y Y) : Reads (ridgeK x y) (ridge X Y) :=
  let u : Reads (0.5 : K) 0.5 := Ferry.sci ..
  u.add ((h.sub u).mul (cosh_reads (lap_reads u g (by norm_num)) ((lap_box ..).trans (by norm_num))))

namespace Plate

variable (f : Plate)

def latAtK (t : K) := K.arcsin (K.sqrt (1 - K.real f.pitch ^ 2) * K.sin t)

def spanK (y : K) := lapK (K.real f.pitch) y - K.real f.start

def trialK (a t : K) :=
  K.real f.pitch + (a - K.real f.pitch) * coshK t + K.real f.vel * sinhK t

def orbitK (a y : K) := f.trialK a (f.spanK y)

def slopeK (a y : K) :=
  ((a - K.real f.pitch) * sinhK (f.spanK y) + K.real f.vel * coshK (f.spanK y)) *
    lapRateK (K.real f.pitch) y

def labelK (R y : K) :=
  K.real f.pitch + (R - K.real f.pitch - K.real f.vel * sinhK (f.spanK y)) /
    coshK (f.spanK y)

def speedK (R y : K) := f.slopeK (f.labelK R y) y

lemma latAt_reads (g : Reads x X) : Reads (f.latAtK x) (f.latAt X) :=
  (((Reads.one.sub ((Reads.real _).pow _)).sqrt).mul g.sin).arcsin

lemma trial_reads (g : Reads x X) (h : Reads y Y) (box : |y| ≤ 100) :
    Reads (f.trialK x y) (f.trial X Y) :=
  ((Reads.real _).add ((g.sub (.real _)).mul (cosh_reads h box))).add
    ((Reads.real _).mul (sinh_reads h box))

namespace Ready
variable {f} (h : f.Ready)
include h

lemma startK : K.real f.start ∈ Icc (0 : K) 0.78 := by
  ferry []
  exact h.start_bounds

lemma latK : K.real f.lat ∈ Icc (0 : K) 0.65 := by
  ferry []
  exact h.lat

lemma pitchK : K.real f.pitch ∈ Icc (0.499 : K) 0.501 := by
  ferry []
  exact h.pitch

lemma velK : K.real f.vel ∈ Icc (-1 : K) 1 := by
  ferry []
  exact h.vel

lemma pitchNear : |(K.real f.pitch : K)| < 1 := by
  rw [abs_lt]
  constructor
  · karith [h.pitchK.1]
  · karith [h.pitchK.2]

lemma span_reads (g : Reads y Y) : Reads (f.spanK y) (f.span Y) :=
  (lap_reads (.real _) g h.pitchNear).sub (.real _)

lemma span_box (y : K) : |f.spanK y| ≤ 100 := by
  calc
    _ ≤ |lapK _ y| + |(K.real f.start : K)| := abs_sub ..
    _ ≤ 100 := by
      rw [abs_of_nonneg h.startK.1]
      karith [Bridge.lap_box (K.real f.pitch) y,h.startK.2]

lemma cos_gap (b : |y| < 0.97) :
    0.56 ≤ K.cos y ∧ 0.06 ≤ K.cos y ^ 2 - K.real f.pitch ^ 2 := by
  revert b
  ferry [y]
  intro y b
  have : y ∈ Icc (-0.97) 0.97 := by rlinear [b]
  constructor <;> trigbox [this,h.pitch]

lemma rate_reads (g : Reads y Y) (b : |y| < 0.97) :
    Reads (lapRateK (K.real f.pitch) y) (lapRate f.pitch Y) :=
  g.cos.div ((g.cos.pow _).sub ((Reads.real _).pow _)).sqrt
    (K.sqrt_pos.mpr (by karith [(h.cos_gap b).2])).ne'

lemma orbit_reads (g : Reads x X) (k : Reads y Y) :
    Reads (f.orbitK x y) (f.orbit X Y) :=
  trial_reads f g (h.span_reads k) (h.span_box _)

lemma label_reads (g : Reads x X) (k : Reads y Y) :
    Reads (f.labelK x y) (f.label X Y) :=
  let t := h.span_reads k
  let b := h.span_box y
  (Reads.real _).add (((g.sub (.real _)).sub ((Reads.real _).mul
    (sinh_reads t b))).div (cosh_reads t b) (zero_lt_one.trans_le (cosh_ge b)).ne')

lemma slope_reads (g : Reads x X) (k : Reads y Y) (b : |y| < 0.97) :
    Reads (f.slopeK x y) (f.slope X Y) :=
  let t := h.span_reads k
  let m := h.span_box y
  (((g.sub (.real _)).mul (sinh_reads t m)).add
    ((Reads.real _).mul (cosh_reads t m))).mul (h.rate_reads k b)

lemma speed_reads (g : Reads x X) (k : Reads y Y) (b : |y| < 0.97) :
    Reads (f.speedK x y) (f.speed X Y) :=
  h.slope_reads (h.label_reads g k) k b

lemma orbit_label (x y : K) : f.orbitK (f.labelK x y) y = x := by
  ferry [x,y] via [orbit_reads,label_reads]
  · exact f.orbit_label
  all_goals exact h

lemma longitudeK (b : |x| < 1.25) :
    0.04 ≤ K.cos (K.real f.lat) * K.cos (x - K.real f.start) -
      K.sin (K.real f.lat) *
        (K.sqrt (1-K.real f.pitch ^ 2)*K.cos (K.real f.start)/K.cos (K.real f.lat)) *
          K.sin (x-K.real f.start) := by
  revert b
  ferry [x]
  · intro x b
    exact h.longitude (abs_le.mp b.le)
  · have l : |(K.real f.lat : K)| < 0.97 := by
      rw [abs_of_nonneg h.latK.1]
      karith [h.latK.2]
    exact ne_of_gt (by karith [(h.cos_gap l).1])

lemma latAtK (b : |x| < 1.25) : |f.latAtK x| ≤ 0.966 := by
  revert b
  ferry [x] via [latAt_reads]
  intro x b
  exact abs_le.mpr (h.latAt_bounds (abs_le.mp b.le))

lemma lap_latAtK (b : |x| < 1.25) :
    lapK (K.real f.pitch) (f.latAtK x) = x := by
  revert b
  ferry [x] via [latAt_reads,lap_reads]
  · intro x b
    exact h.lap_latAt (abs_le.mp b.le)
  · exact h.pitchNear

lemma lapBoxK (b : |y| < 0.96) : |lapK (K.real f.pitch) y| ≤ 1.243 := by
  revert b
  ferry [y] via [lap_reads]
  · intro y b
    exact abs_le.mpr (h.lap_box (abs_le.mp b.le))
  · exact h.pitchNear

lemma latAt_lapK (b : |y| < 0.97) :
    f.latAtK (lapK (K.real f.pitch) y) = y := by
  revert b
  ferry [y] via [latAt_reads,lap_reads]
  · intro y b
    rw [latAt,sin_lap h.band (abs_le.mp b.le), mul_div_cancel₀,
      Real.arcsin_sin]
    · rlinear [b,Real.two_le_pi]
    · rlinear [b,Real.two_le_pi]
    · exact ne_of_gt (by trigbox [h.pitch])
  · exact h.pitchNear

lemma lapRateBoxK (b : |y| < 0.97) :
    lapRateK (K.real f.pitch) y ∈ Icc 1 4 := by
  have g : |y| < 0.97 → Bridge.lapRateK (K.real f.pitch) y ∈ Icc 1 4 := by
    ferry [y] via [rate_reads]
    · intro y v
      exact lapRate_bounds h.band (abs_le.mp v.le)
    all_goals assumption
  exact g b

lemma lapArgK (b : |y| < 0.97) :
    0 < K.sqrt (1 - K.real f.pitch ^ 2) ∧
    |K.sin y / K.sqrt (1 - K.real f.pitch ^ 2)| < 1 ∧
    K.sqrt (1 - (K.sin y / K.sqrt (1 - K.real f.pitch ^ 2))^2) =
      K.sqrt (K.cos y ^ 2 - K.real f.pitch ^ 2) / K.sqrt (1 - K.real f.pitch ^ 2) := by
  have t := K.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h.pitchNear))
  refine ⟨t, lt_of_le_of_lt ?_ (by karith : (0.98 : K) < 1), ?_⟩
  · revert b
    ferry [y]
    · intro y b
      have : y ∈ Icc (-0.97) 0.97 := by rlinear [b]
      trigbox [this,h.pitch]
    · exact t.ne'
  · revert b
    ferry [y]
    · intro y b
      rw [← Real.cos_arcsin]
      exact cos_lap h.band (abs_le.mp b.le)
    all_goals exact t.ne'

end Ready
end Plate

/-! ### Slopes -/

variable {A : Type} [Add A] [SMul K A] {g : A → K} {a u : A} {v : K}

private lemma adjust {z : K} (h : HasDifZ g a u v) (e : v = z) : HasDifZ g a u z := e ▸ h

lemma cosh_dif [ElemTheory] (h : HasDifZ g a u v) (b : |g a| ≤ 100) :
    HasDifZ (fun i => coshK (g i)) a u (sinhK (g a)*v) := by
  apply adjust (((h.exp (expo ((le_abs_self _).trans b))).add
    (h.neg.exp (expo ((neg_le_abs _).trans b)))).div (.const 2) two_ne_zero)
  unfold sinhK
  karith

lemma sinh_dif [ElemTheory] (h : HasDifZ g a u v) (b : |g a| ≤ 100) :
    HasDifZ (fun i => sinhK (g i)) a u (coshK (g a)*v) := by
  apply adjust (((h.exp (expo ((le_abs_self _).trans b))).sub
    (h.neg.exp (expo ((neg_le_abs _).trans b)))).div (.const 2) two_ne_zero)
  unfold coshK
  karith

namespace Plate.Ready

variable [ArcTheory] [ElemTheory] {f : Plate} (h : f.Ready)
include h

lemma lap_dif (k : HasDifZ g a u v) (b : |g a| < 0.97) :
    HasDifZ (fun i => lapK (K.real f.pitch) (g i)) a u (lapRateK (K.real f.pitch) (g a) * v) := by
  obtain ⟨p,q,s⟩ := h.lapArgK b
  apply adjust ((k.sin.div (.const _) p.ne').arcsin q)
  rw [s]
  unfold lapRateK
  field_simp
  simp

lemma span_dif (k : HasDifZ g a u v) (b : |g a| < 0.97) :
    HasDifZ (fun i => f.spanK (g i)) a u (lapRateK (K.real f.pitch) (g a) * v) :=
  adjust ((h.lap_dif k b).sub (.const _)) (sub_zero _)

lemma orbit_dif {r : A → K} {w : K} (j : HasDifZ r a u w) (k : HasDifZ g a u v)
    (b : |g a| < 0.97) :
    HasDifZ (fun i => f.orbitK (r i) (g i)) a u
      (w * coshK (f.spanK (g a)) + f.slopeK (r a) (g a) * v) := by
  have t := h.span_dif k b
  apply adjust ((((HasDifZ.const _).add ((j.sub (.const _)).mul
    (cosh_dif t (h.span_box _)))).add
    ((HasDifZ.const _).mul (sinh_dif t (h.span_box _)))))
  unfold slopeK
  karith

lemma label_dif {r : A → K} {w : K} (j : HasDifZ r a u w) (k : HasDifZ g a u v)
    (b : |g a| < 0.97) :
    HasDifZ (fun i => f.labelK (r i) (g i)) a u
      ((w - f.speedK (r a) (g a) * v) / coshK (f.spanK (g a))) := by
  have t := h.span_dif k b
  have n := (zero_lt_one.trans_le (cosh_ge (h.span_box (g a)))).ne'
  apply adjust ((HasDifZ.const _).add (((j.sub (.const _)).sub
    ((HasDifZ.const _).mul (sinh_dif t (h.span_box _)))).div
      (cosh_dif t (h.span_box _)) n))
  unfold speedK slopeK labelK
  simp only [zero_add, zero_mul, sub_zero, add_sub_cancel_left]
  field_simp
  karith

end Plate.Ready

section
variable {S R : Type} [Reps S R] {U : Set S} {y : S → K}

lemma Plate.Ready.span_lifts {f : Plate} (h : f.Ready) (k : LiftsOn y U) :
    LiftsOn (fun i => f.spanK (y i)) U :=
  ((k.sin.div (.const _) fun _ _ =>
    (K.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h.pitchNear))).ne').arcsin).sub
    (.const _)

lemma Plate.Ready.label_lifts {f : Plate} {r : S → K} (h : f.Ready)
    (j : LiftsOn r U) (k : LiftsOn y U) :
    LiftsOn (fun i => f.labelK (r i) (y i)) U := by
  have s := h.span_lifts k
  have e := s.exp fun i _ => expo ((le_abs_self _).trans (h.span_box (y i)))
  have l := s.neg.exp fun i _ => expo ((neg_le_abs _).trans (h.span_box (y i)))
  have t := (e.sub l).div (.const 2) (fun _ _ => two_ne_zero)
  have c := (e.add l).div (.const 2) (fun _ _ => two_ne_zero)
  exact (.add (.const _) (((j.sub (.const _)).sub ((LiftsOn.const _).mul t)).div c
    (fun i _ => (zero_lt_one.trans_le (cosh_ge (h.span_box (y i)))).ne')))

end

/-! ### Comparing with an actual slab of rays

The mission of a Pencil is to depict what happens within the **whole slab**:
through negative affine times and through a little more latitude than
we use for the arch handoffs.

Variables are **unwrapped**.

* label q = (time, longitude, launch R, affine).
* point x = (time, longitude, R, latitude).

Oriented latitude is `σ * latitude`, with sign σ. Here affine increases
with oriented latitude and has physical time increment about σ√27.
To simplify inversion, match the two systems across the slab, using
`prompt` (ideal calculation of the label; only aims for crude accuracy
in longitude).
-/

namespace Plate

variable (f : Plate)

def slab (inset : K) : Set (KV 4) :=
  {q | q 2 ∈ Icc (0.06 + inset) (0.252 - inset) ∧ |K.real f.start + q 3| ≤ 1.249 - inset}

def prompt (σ : K) (x : KV 4) : KV 4 :=
  let y := σ * x 3
  let u := f.spanK y
  vec4 (x 0 - σ * K.sqrt 27 * u) (x 1) (f.labelK (x 2) y) u

def dp (σ : K) (x w : KV 4) : KV 4 :=
  let y := σ * x 3
  let dy := σ * w 3
  let du := lapRateK (K.real f.pitch) y * dy
  let da := (w 2 - f.speedK (x 2) y * dy) / coshK (f.spanK y)
  vec4 (w 0 - σ * K.sqrt 27 * du) (w 1) da du

def lit (σ : K) (x : KV 4) : Prop :=
  |x 3| < 0.97 ∧ f.prompt σ x ∈ f.slab 0.0003

def longitudeRate (σ : K) (x : KV 4) : K := -(σ * K.real f.pitch / (K.cos (x 3))^2)

structure Position (σ ε : K) (q x : KV 4) : Prop where
  latitude : |x 3| ≤ 0.967
  longitude : |x 1 - q 1| ≤ 2
  near {i : Fin 4} : i ≠ 1 → |f.prompt σ x i - q i| ≤ ε

structure Rate (σ ε : K) (x v w : KV 4) : Prop where
  near {i : Fin 4} : i ≠ 1 → |f.dp σ x w i - v i| ≤ ε
  longitude : |w 1 - v 1 - f.longitudeRate σ x * v 3| ≤ ε

/-- Certificate of a good slab. -/
structure Shape (σ ε : K) (m : KV 4 → KV 4) : Prop where
  ready : f.Ready
  sign : σ = 1 ∨ σ = -1
  tiny : ε ∈ Icc 0 1e-20
  lifts : LiftsOn m (f.slab 0)
  hol {q} : q ∈ f.slab 0 → HolAt m q
  pos {q} : q ∈ f.slab 0 → f.Position σ ε q (m q)
  rate {q v} : q ∈ f.slab 0 → (∀ i, |v i| ≤ 1) → f.Rate σ ε (m q) v (difZ m q v)

def root (m : KV 4 → KV 4) (x : KV 4) : KV 4 :=
  Classical.epsilon (fun q => q ∈ f.slab 0 ∧ m q = x)

variable {f} {σ : K}

lemma Ready.prompt_dif [ArcTheory] [ElemTheory] (h : f.Ready) {X : A → KV 4} {w : KV 4}
    (k : HasDifZ X a u w) (b : |σ * X a 3| < 0.97) :
    HasDifZ (fun i => f.prompt σ (X i)) a u (f.dp σ (X a) w) := by
  have d : HasDifZ (fun i => σ * X i 3) a u (σ * w 3) :=
    adjust ((HasDifZ.const σ).mul (k.apply 3)) (by simp)
  have t := h.span_dif d b
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact (k.apply 0).sub (adjust ((HasDifZ.const _).mul t) (by simp))
  · exact k.apply 1
  · exact h.label_dif (k.apply 2) d b
  · exact t

lemma Ready.prompt_lifts {S R : Type} [Reps S R] {U : Set S} {y : S → KV 4}
    (h : f.Ready) (σ : K) (k : LiftsOn y U) : LiftsOn (fun i => f.prompt σ (y i)) U := by
  have d := (LiftsOn.const σ).mul (k.apply 3)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact (k.apply 0).sub ((LiftsOn.const _).mul (h.span_lifts d))
  · exact k.apply 1
  · exact h.label_lifts (k.apply 2) d
  · exact h.span_lifts d

namespace Ready

variable (h : f.Ready)
include h

omit [Zoom] in
private lemma secantR {x y r s : ℝ} (hx : x ∈ Icc (-0.97) 0.97)
    (hy : y ∈ Icc (-0.97) 0.97) (hr : f.label r x ∈ Icc 0 1) :
    |r-s| ≤ 4 * |f.label r x - f.label s y| + 25*|x-y| ∧
    |f.label r x - f.label s y| ≤ |r-s| + 25*|x-y| := by
  let a := f.label r x
  have l {z w : ℝ} (hz : z ∈ Icc (-0.97) 0.97) (hw : w ∈ Icc (-0.97) 0.97) (e : w ≤ z) :
      |f.orbit a z - f.orbit a w| ≤ 25*|z-w| := by
    have t := Icc_subset_Icc hw.1 hz.2
    obtain ⟨ξ,hi,q⟩ := secant e fun u hu => h.deriv (t hu) a
    rw [q, abs_mul]
    exact mul_le_mul_of_nonneg_right (h.slope_bound (t hi) hr) (abs_nonneg _)
  have k : |f.orbit a y - r| ≤ 25*|x-y| := by
    rw [show r = f.orbit a x from (f.orbit_label _ _).symm]
    rcases le_total x y with e|e
    · rw [abs_sub_comm x]; exact l hy hx e
    · rw [abs_sub_comm]; exact l hx hy e
  have v := congrArg abs (f.orbit_sub a (f.label s y) y)
  rw [f.orbit_label, abs_mul, abs_of_pos (Real.cosh_pos _)] at v
  have n := abs_nonneg (a - f.label s y)
  rlinear [k,v, mul_le_mul_of_nonneg_left (h.stretch hy).1 n,
    mul_le_mul_of_nonneg_left (h.stretch hy).2 n]

lemma secRadius {r s : K} (hx : |x| < 0.97) (hy : |y| < 0.97)
    (hr : f.labelK r x ∈ Ioo 0 1) :
    |r-s| ≤ 4 * |f.labelK r x - f.labelK s y| + 25*|x-y| ∧
    |f.labelK r x - f.labelK s y| ≤ |r-s| + 25*|x-y| := by
  revert hx hy hr
  ferry [x,y,r,s] via [label_reads]
  · intro x y r s p q z
    exact h.secantR (abs_le.mp p.le) (abs_le.mp q.le) ⟨z.1.le,z.2.le⟩
  all_goals exact h

lemma secLap (hx : |x| < 0.97) (hy : |y| < 0.97) :
    |x-y| ≤ |f.spanK x - f.spanK y| ∧ |f.spanK x - f.spanK y| ≤ 4 * |x-y| := by
  revert hx hy
  ferry [x,y] via [span_reads]
  · intro x y p q
    wlog e : y ≤ x generalizing x y
    · rw [abs_sub_comm x, abs_sub_comm (f.span x)]
      exact this _ _ q p (le_of_not_ge e)
    unfold span
    rw [sub_sub_sub_cancel_right]
    have t := Icc_subset_Icc (abs_le.mp q.le).1 (abs_le.mp p.le).2
    obtain ⟨ξ,hi,v⟩ := secant e fun u hu => lap_deriv h.band (t hu)
    rcases lapRate_bounds h.band (t hi) with ⟨a,b⟩
    rw [v, abs_mul, abs_of_nonneg (zero_le_one.trans a)]
    exact ⟨le_mul_of_one_le_left (abs_nonneg _) a,
      mul_le_mul_of_nonneg_right b (abs_nonneg _)⟩
  all_goals exact h

lemma speedBox (b : |y| < 0.97) (a : f.labelK x y ∈ Ioo 0 1) :
    |f.speedK x y| ≤ 25 := by
  have g : |y| < 0.97 → f.labelK x y ∈ Ioo 0 1 → |f.speedK x y| ≤ 25 := by
    ferry [x,y] via [label_reads,speed_reads]
    · intro x y p r
      exact h.slope_bound (abs_le.mp p.le) ⟨r.1.le,r.2.le⟩
    all_goals assumption
  exact g b a

lemma radiusBox (b : |y| < 0.97) (a : f.labelK x y ∈ Ioo 0 1) :
    |x| ≤ 8 := by
  revert b a
  ferry [x,y] via [label_reads]
  · intro x y p r
    rw [← f.orbit_label x y]
    unfold orbit trial
    have s : f.label x y ∈ Icc 0 1 := ⟨r.1.le,r.2.le⟩
    trigbox [s,h.vel,h.pitch,h.span_bounds (abs_le.mp p.le)]
  · exact h

lemma stretchK (b : |y| < 0.97) : coshK (f.spanK y) ∈ Icc 1 4 := by
  revert b
  ferry [y] via [span_reads,cosh_reads]
  · intro y p
    exact h.stretch (abs_le.mp p.le)
  all_goals first | exact h | exact h.span_box y

lemma orbit_sub (x y z : K) :
    f.orbitK x y - f.orbitK z y = (x - z)*coshK (f.spanK y) := by
  ferry [x,y,z] via [orbit_reads,cosh_reads,span_reads]
  · intro x y z
    exact f.orbit_sub x z y
  all_goals first | exact h | exact h.span_box y

end Ready

lemma Ready.prompt_inj (h : f.Ready) (s : σ = 1 ∨ σ = -1) :
    InjOn (f.prompt σ) {w | |w 3| < 0.97} := by
  intro x hx y hy e
  have a : f.spanK (σ*x 3) = f.spanK (σ*y 3) := congrFun e 3
  have b : f.labelK (x 2) (σ*x 3) = f.labelK (y 2) (σ*y 3) := congrFun e 2
  have c : x 0 - σ * K.sqrt 27 * f.spanK (σ*x 3) =
          y 0 - σ * K.sqrt 27 * f.spanK (σ*y 3) := congrFun e 0
  have sig : |σ| = 1 := by rcases s with rfl|rfl <;> simp
  have d : σ*x 3 = σ*y 3 := by
    apply abs_sub_nonpos.mp
    refine (h.secLap ?_ ?_).1.trans ?_
    · rw [abs_mul,sig,one_mul]; exact hx
    · rw [abs_mul,sig,one_mul]; exact hy
    · simp [a]
  funext i
  fin_cases i
  · rw [a] at c
    exact sub_left_inj.mp c
  · exact congrFun e 1
  · change x 2 = y 2
    rw [← h.orbit_label (x 2) (σ*x 3), b, d, h.orbit_label]
  · exact mul_left_cancel₀ (by rcases s with rfl|rfl <;> simp) d

end Plate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
