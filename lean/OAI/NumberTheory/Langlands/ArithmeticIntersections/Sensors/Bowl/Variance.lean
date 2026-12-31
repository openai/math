module

public import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Variance cost (local calculation)

We will use three variance steps in the proof of the Picard sensors
theorem, each for a pair of atoms with equal masses (possibly the
same atom twice). In the last step we allow minimization subject
to a split-locus constraint: applying the argument of
`sensors:variance` directly to a metric projection, rather than first
approximating it by an orbit barycenter.

Here, local ingredients:

* Choose a reference point for which the increase of charge (average
  for atoms minus charge for output) can pay for squared defect
  (as `sensors:variance-price`).
* Directly use this defect of one system (low) to pay for squared
  discrepancies against *any* other system (high), up to an error
  from input discrepancies, and a **signed** mass difference
  to telescope out in the averaging. No separate Lipschitz assertion
  for square roots of gains is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

/-- Variance problem: two inputs (or one doubled), and one output.
When localized, `out` is the specialization of the generic-space
output, not necessarily optimal locally. -/
structure Bowl (X : Type) where
  x : X
  y : X
  out : X

namespace Bowl

variable {X Y : Type}

def map (L : Bowl X) (f : X → Y) : Bowl Y :=
  ⟨f L.x, f L.y, f L.out⟩

variable [MetricSpace X] [Zero X]

/-- Variance improvement over the origin. -/
def gain (L : Bowl X) (z : X) :=
  (dist L.x 0 ^ 2 - dist L.x z ^ 2 + (dist L.y 0 ^ 2 - dist L.y z ^ 2)) / 2

@[simp] lemma gain_zero (L : Bowl X) : L.gain 0 = 0 := by simp [gain]

def Sound (L : Bowl X) : Prop := dist L.out 0 ^ 2 ≤ L.gain L.out

/-- Cost defect against a test point (typically the local optimum). -/
def loss (L : Bowl X) (z : X) :=
  max 0 (Real.sqrt (L.gain z) - dist L.out 0)

lemma loss_nonneg (L : Bowl X) (z : X) : 0 ≤ L.loss z := le_max_left ..

lemma gain_le (L : Bowl X) (z : X) :
    L.gain z ≤ (dist L.out 0 + L.loss z) ^ 2 := by
  have h : Real.sqrt (L.gain z) - dist L.out 0 ≤ L.loss z := le_max_right ..
  rcases le_total (L.gain z) 0 with h'|h'
  · exact h'.trans (sq_nonneg _)
  · exact (Real.sq_sqrt h').symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _)

section
variable [MetricSpace Y] [Zero Y] {f : X → Y}

/-- Stability under localization, with scale (time). -/
lemma Sound.map {L : Bowl X} (h : L.Sound) (t : ℝ)
    (radial : ∀ x, dist (f x) 0 = t * dist x 0)
    (lip : ∀ x y, dist (f x) (f y) ≤ t * dist x y) :
    (L.map f).Sound := by
  unfold Sound gain at *
  simp only [Bowl.map, radial]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t),
    pow_le_pow_left₀ dist_nonneg (lip L.x L.out) 2,
    pow_le_pow_left₀ dist_nonneg (lip L.y L.out) 2]

lemma loss_map (hf : Isometry f) (h0 : f 0 = 0)
    (L : Bowl X) (z : X) :
    (L.map f).loss (f z) = L.loss z := by
  unfold loss gain
  simp only [map, ← h0, hf.dist_eq]

end

section
variable [CAT0 X] {L H : Bowl X}

/-- Gain is strongly concave. -/
lemma gain_interp (L : Bowl X) (a b : X) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - r) * L.gain a + r * L.gain b + r * (1-r) * dist a b ^ 2 ≤
      L.gain (interp a b r) := by
  have hx := dist_interp_sq_le a b L.x hr hr'
  have hy := dist_interp_sq_le a b L.y hr hr'
  unfold gain
  simp only [dist_comm] at *
  linarith

lemma shift {e : ℝ} (hx : dist L.x H.x ≤ e) (hy : dist L.y H.y ≤ e) (z : X) :
    H.gain z ≤ L.gain z + 2 * e * dist z 0 := by
  have hx' := CAT0.quadrilateral L.x H.x 0 z
  have hy' := CAT0.quadrilateral L.y H.y 0 z
  unfold gain
  rw [dist_comm z]
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ dist (0:X) z from dist_nonneg),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ dist (0:X) z from dist_nonneg)]

/-- Reference selection for rebates. Using a local optimizer `m`,
on the segment to `m` one finds a reference such that the gain,
even discounted by twice the reference radius times the output
radius, covers squared loss. -/
lemma reference (L : Bowl X) (m : X) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, let z := interp 0 m r
      (L.loss m)^2 + 2 * dist L.out 0 * dist z 0 ≤ L.gain z := by
  let d := Real.sqrt (L.gain m)
  by_cases h : d ≤ dist L.out 0
  · refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    simpa [loss] using h
  replace h := lt_of_not_ge h
  have hd := lt_of_le_of_lt dist_nonneg h
  let r := 1 - dist L.out 0 / d
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hd).mpr h.le)
  have hr' : r ≤ 1 := sub_le_self _ (by positivity)
  have hrd : (1-r) * d = dist L.out 0 := by
    rw [show 1-r = dist L.out 0 / d by dsimp [r]; ring]
    exact div_mul_cancel₀ _ hd.ne'
  have hd2 : d^2 = L.gain m := Real.sq_sqrt (Real.sqrt_pos.mp hd).le
  refine ⟨r, ⟨hr,hr'⟩, ?_⟩
  dsimp
  rw [dist_interp_left _ _ hr hr', loss, max_eq_right (sub_nonneg.mpr h.le)]
  refine le_trans ?_ (L.gain_interp 0 m hr hr')
  change (d - _) ^ 2 + _ ≤ _
  rw [gain_zero, ← hrd, ← hd2]
  linarith [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (dist 0 m - d))]

/-- Reference with `m` at least as good as testing the midpoint
between the two outputs. `R` bounds both output radii.
Use signed radius difference. -/
lemma compare {e R : ℝ}
    (l : L.Sound) (h : H.Sound)
    (hl : dist L.out 0 ≤ R) (hh : dist H.out 0 ≤ R)
    (hx : dist L.x H.x ≤ e) (hy : dist L.y H.y ≤ e)
    (m : X)
    (hm : L.gain (interp L.out H.out (1/2)) ≤ L.gain m) :
    dist L.out H.out ^ 2 ≤ 12 * R * L.loss m + 4 * R * e +
      2 * (dist L.out 0 ^ 2 - dist H.out 0 ^ 2) := by
  have he := dist_nonneg.trans hx
  have hR := dist_nonneg.trans hl
  rcases le_total R (L.loss m) with hd|hd
  · have hdist : dist L.out H.out ≤ 2 * R := by
      linarith [dist_triangle L.out 0 H.out, dist_comm H.out 0]
    refine (pow_le_pow_left₀ dist_nonneg hdist 2).trans ?_
    linarith [pow_le_pow_left₀ dist_nonneg hh 2, mul_le_mul_of_nonneg_left hd hR,
      mul_nonneg hR he, sq_nonneg (dist L.out 0), sq_nonneg R]
  have upper := hm.trans (L.gain_le m)
  have lower := L.gain_interp L.out H.out (r := 1/2) (by norm_num) (by norm_num)
  have backup := h.trans (shift hx hy H.out)
  have hh' := mul_le_mul_of_nonneg_left hh he
  have d₁ := mul_le_mul_of_nonneg_right hl (L.loss_nonneg m)
  have d₂ := mul_le_mul_of_nonneg_right hd (L.loss_nonneg m)
  unfold Sound at l
  linarith

lemma compare_scaled {t B e : ℝ} (ht : 0 < t)
    (l : L.Sound) (h : H.Sound)
    (hl : dist L.out 0 / t ≤ B) (hh : dist H.out 0 / t ≤ B)
    (hx : dist L.x H.x / t ≤ e) (hy : dist L.y H.y / t ≤ e)
    (m : X)
    (hm : L.gain (interp L.out H.out (1/2)) ≤ L.gain m) :
    (dist L.out H.out / t) ^ 2 ≤ 12 * B * (L.loss m / t) + 4 * B * e +
      2 * ((dist L.out 0 / t) ^ 2 - (dist H.out 0 / t) ^ 2) := by
  rw [div_le_iff₀ ht] at hl hh hx hy
  have := compare l h hl hh hx hy m hm
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine this.trans_eq ?_
  field_simp

lemma sound_mid (hr : L.out = interp L.x L.y (1/2)) : L.Sound := by
  unfold Sound gain
  rw [hr, dist_comm L.x (interp ..), dist_comm L.y (interp ..),
    dist_interp_left, dist_interp_right] <;> try norm_num
  linarith [dist_interp_sq_le L.x L.y 0 (t := 1/2) (by norm_num) (by norm_num)]

lemma gain_mid_max (L : Bowl X) (z : X) :
    L.gain z ≤ L.gain (interp L.x L.y (1/2)) := by
  unfold gain
  rw [dist_comm L.x (interp ..), dist_comm L.y (interp ..),
    dist_interp_left, dist_interp_right] <;> try norm_num
  linarith [dist_interp_sq_le L.x L.y z (t := 1/2) (by norm_num) (by norm_num),
    sq_nonneg (dist (interp L.x L.y (1/2)) z)]

end

section
open EN

variable {K : LabelKit} {G : Geo K} {A B : Lab K}
variable {L : Bowl (State G (A.prod B))}

lemma sound_split (same : L.y = L.x) (hr : L.out = splitProj L.x) : L.Sound := by
  unfold Sound gain
  rw [same, hr]
  linarith [splitProj_obtuse (x := L.x) (isSplit_zero ..)]

lemma gain_split_max (same : L.y = L.x) {z} (hz : IsSplit z) :
    L.gain z ≤ L.gain (splitProj L.x) := by
  unfold gain
  rw [same]
  linarith [splitProj_obtuse (x := L.x) hz, sq_nonneg (dist (splitProj L.x) z)]

end

end Bowl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
