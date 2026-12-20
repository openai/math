module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Product
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Central projection and centered energy

In a product each request has means in the factors. As a flag
this is the central projection of the optimizer (for OK requests).
The pairing of the means gives a PSD bilinear form. Centered energy,
subtracting half the diagonal of this form from energy, is still
convex. It measures the part of the optimizer away from the center.

For products coming from grading, the form at bare requests is
`cellCov`; also the form increases under refinement.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open HeckeWeil.AR ShaFiniteness LatPi

variable {P : Paint} {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

section
variable (x : F (LatPi M)) (s t : ι → ℝ)

lemma pair_central_add :
    pair x (central (s + t)) = pair x (central s) + pair x (central t) := by
  simp only [pair_central, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma pair_central_neg : pair x (central (-s)) = -pair x (central s) := by
  simp [pair_central]

lemma pair_central_smul (a : ℝ) : pair x (central (a • s)) = a * pair x (central s) := by
  simp only [pair_central, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma pair_central_central :
    pair (central (M := M) s) (central t) = ∑ i, t i * (total (M i) * s i) := by
  simp only [pair_central, get_central, len_anchor, rate_F]

lemma size_central_sq_neg :
    size (central (M := M) (-s)) ^ 2 = size (central (M := M) s) ^ 2 := by
  simp [size_central_sq]

end

variable {L : Type*} [RankLat L]

lemma eval_anchor_mul (D : MatrixDegree P L) (q : Request P L) (a : ℝ) :
    D.eval q (anchor a) = a * D.eval q (anchor 1) := by
  simp only [eval, spread_anchor, Paint.dot_smul_right, Request.toll, pair_anchor, one_mul,
    Request.tally_mul, mul_add]

section Pi
variable (D : ∀ i, MatrixDegree P (M i))

/-- Vector of coordinate means (request evaluation at constant unit
score, per mass; zero if mass zero). -/
def piMeans : Request P (LatPi M) →ₗ[ℝ] (ι → ℝ) where
  toFun q i := (D i).eval (q.coord i) (anchor 1) / total (M i)
  map_add' _ _ := funext fun _ => by simp [add_div]
  map_smul' _ _ := funext fun _ => by simp [mul_div_assoc]

variable (q r : Request P (LatPi M))

lemma piMeans_apply (i : ι) :
    piMeans D q i = (D i).eval (q.coord i) (anchor 1) / total (M i) := rfl

lemma total_mul_piMeans (i : ι) :
    total (M i) * piMeans D q i = (D i).eval (q.coord i) (anchor 1) := by
  by_cases h : total (M i) = 0
  · rw [h, zero_mul, ← ind_top, len_eq_zero.mp h, ind_bot, eval_at_zero]
  rw [piMeans_apply, mul_div_cancel₀ _ h]

lemma piMeans_channel {q : Request P (LatPi M)} (hq : 0 ≤ q) (i : ι) :
    piMeans D q i = ((D i).channel (q.coord i)).mean := by
  rw [piMeans_apply, Degree.mean,
    ← (D i).spread_channel (Request.coord_nonneg i hq) ((D i).simple_anchor _).regular,
    Degree.spread_anchor, one_mul]

lemma piMeans_bare (X : P.Swatch) (i : ι) :
    piMeans D (bare X) i = X ⬝ₘ (D i).mean := by
  rw [piMeans_apply, Request.coord_bare, eval_bare, spread_anchor, one_smul, mean,
    Paint.dot_smul_right, div_eq_inv_mul]

lemma eval_central (s : ι → ℝ) :
    (pi D).eval q (central s) = pair (central (piMeans D q) : F (LatPi M)) (central s) := by
  rw [eval_pi_simple D q (simple_central D s), pair_central_central]
  exact Finset.sum_congr rfl fun i _ => by
    rw [get_central, total_mul_piMeans, eval_anchor_mul _ _ (s i)]

lemma eval_central_add (s t : ι → ℝ) :
    (pi D).eval q (central (s + t)) =
      (pi D).eval q (central s) + (pi D).eval q (central t) := by
  simp only [eval_central, pair_central_add]

lemma eval_central_smul (a : ℝ) (s : ι → ℝ) :
    (pi D).eval q (central (a • s)) = a * (pi D).eval q (central s) := by
  simp only [eval_central, pair_central_smul]

lemma eval_central_neg (s : ι → ℝ) :
    (pi D).eval q (central (-s)) = -(pi D).eval q (central s) := by
  simp only [eval_central, pair_central_neg]

lemma eval_slide {x : F (LatPi M)} (hx : (pi D).Simple x) (s : ι → ℝ) :
    (pi D).eval q (slide s x) = (pi D).eval q x + (pi D).eval q (central s) := by
  simp only [eval, spread_slide D hx, Paint.dot_add_right, Request.toll, pair_slide_right,
    Request.tally_add]
  exact add_add_add_comm ..

lemma pair_opt_central {q : Request P (LatPi M)} (h : (pi D).OK q) (s : ι → ℝ) :
    pair ((pi D).opt q) (central s) = (pi D).eval q (central s) := by
  have hl (t : ι → ℝ) := h.eval_le_pair (simple_central D t).regular
  apply le_antisymm _ (hl s)
  have p := hl (-s)
  rwa [pair_central_neg, eval_central_neg, neg_le_neg_iff] at p

/-- Means dot product, mass weighted. -/
def piCov : Request P (LatPi M) →ₗ[ℝ] Request P (LatPi M) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun q r => (pi D).eval q (central (piMeans D r)))
    (fun _ _ _ => eval_add ..) (fun _ _ _ => eval_smul ..)
    (fun _ _ _ => by rw [map_add, eval_central_add])
    (fun _ _ _ => by rw [map_smul, eval_central_smul, smul_eq_mul])

lemma eval_means : (pi D).eval q (central (piMeans D r)) = piCov D q r := rfl

lemma pair_means :
    pair (central (M := M) (piMeans D q)) (central (piMeans D r)) = piCov D q r :=
  (eval_central D q _).symm

lemma size_means_sq : size (central (M := M) (piMeans D q)) ^ 2 = piCov D q q := by
  rw [← pair_self, pair_means]

lemma piCov_apply :
    piCov D q r = ∑ i, total (M i) * piMeans D q i * piMeans D r i := by
  rw [← pair_means, pair_central_central]
  exact Finset.sum_congr rfl fun i _ => mul_comm ..

lemma piCov_comm : piCov D q r = piCov D r q := by
  rw [← pair_means, pair_comm, pair_means]

lemma piCov_nonneg : 0 ≤ piCov D q q := by
  rw [← size_means_sq]
  exact sq_nonneg _

/-- Energy after subtracting the means. -/
def piResidual (q : Request P (LatPi M)) : ℝ := (pi D).energy q - piCov D q q / 2

variable {q r}

lemma piResidual_eq (h : (pi D).OK q) :
    piResidual D q = (((pi D).channel q).tilt (central (-piMeans D q))).energy := by
  rw [energy_of_channel_tilt D h, eval_central_neg, eval_means, size_central_sq_neg,
    size_means_sq, piResidual]
  ring

lemma piResidual_nonneg (h : (pi D).OK q) : 0 ≤ piResidual D q := by
  rw [piResidual_eq D h]
  exact (h.finite.tilt _).energy_nonneg

lemma piResidual_dist (h : (pi D).OK q) :
    dist ((pi D).opt q) (central (piMeans D q)) ^ 2 = 2 * piResidual D q := by
  rw [dist_sq_eq, h.size_sq, size_means_sq, pair_opt_central D h, eval_means, piResidual]
  ring

lemma piResidual_bare {X : P.Swatch} (h : (pi D).OK (bare X)) :
    piResidual D (bare X) = (pi (fun i => (D i).center)).energy (bare X) := by
  rw [piResidual_eq D h, energy]
  congr 1
  simp only [center, channel_pi_shift D _ h.nonneg, bare_fst, funext (piMeans_bare D X),
    Paint.dot_neg_right]
  rfl

lemma piResidual_le_iff (h : (pi D).OK q) (b : ℝ) :
    piResidual D q ≤ b ↔
    ∀ x, (pi D).Simple x → (pi D).obj q x - pair x (central (piMeans D q)) ≤ b := by
  have hf := h.finite.tilt (central (-piMeans D q))
  rw [piResidual_eq D h]
  refine (and_iff_right hf).symm.trans ?_
  rw [← Degree.bound_iff]
  simp only [Degree.Bound, Degree.simple_tilt, simple_channel]
  exact forall_congr' fun x => imp_congr_right fun hx => by
    rw [Degree.obj_tilt _ (hx.regular.channel h.nonneg), obj_channel _ h.nonneg hx.regular,
      pair_central_neg, sub_eq_add_neg]

lemma piResidual_convex (hq : (pi D).OK q) (hr : (pi D).OK r) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    piResidual D ((1-t) • q + t • r) ≤ (1-t) * piResidual D q + t * piResidual D r := by
  have ht'' := sub_nonneg.mpr ht'
  rw [piResidual_le_iff D ((hq.smul ht'').add (hr.smul ht))]
  intro x hx
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left ((piResidual_le_iff D hq _).mp le_rfl x hx) ht'')
    (mul_le_mul_of_nonneg_left ((piResidual_le_iff D hr _).mp le_rfl x hx) ht))
  simp only [obj, eval_add, eval_smul, map_add, map_smul, pair_central_add, pair_central_smul]
  exact le_of_eq (by ring)

open Filter Topology

/-- Convexity upgrade to a bound with the full mean-square of the sum.
Uses a short-scale slope bound for uncentered energy. -/
lemma piResidual_gain (hq : (pi D).OK q) (hr : (pi D).OK (q+r)) {b : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), (pi D).energy q + t * b ≤ (pi D).energy (q + t • r)) :
    piResidual D q + b - piCov D q r ≤ piResidual D (q+r) := by
  have hl : Tendsto (fun t => piResidual D q + b - piCov D q r - t * (piCov D r r / 2))
      (𝓝[>] (0:ℝ)) (𝓝 (piResidual D q + b - piCov D q r)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [id_eq, zero_mul, sub_zero] using
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (piCov D r r / 2)).const_sub
        (piResidual D q + b - piCov D q r)
  apply le_of_tendsto hl
  filter_upwards [h, Ioc_mem_nhdsGT zero_lt_one] with t hb ht
  have hi := piResidual_convex D hq hr ht.1.le ht.2
  rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hi
  apply le_of_mul_le_mul_left _ ht.1
  simp only [piResidual, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, piCov_comm D r q] at hi ⊢
  cash only [hb, hi]

/-- Residual test at a flag whose central projection agrees with that of `r`. -/
lemma piResidual_test (hq : (pi D).OK q) (r : Request P (LatPi M))
    {x : F (LatPi M)} (hx : (pi D).Regular x)
    (hp : ∀ s, pair x (central s) = (pi D).eval r (central s))
    {t : ℝ} (ht : 0 ≤ t) :
    t * ((pi D).eval q x - piCov D q r) - t^2 * (size x ^ 2 - piCov D r r) / 2 ≤
      piResidual D q := by
  let y := slide (-piMeans D q) ((pi D).opt q)
  let z := slide (-piMeans D r) x
  have sy : size y ^ 2 = 2 * piResidual D q := by
    rw [← piResidual_dist D hq, ← dist_slide _ _ (-piMeans D q),
      ← slide_zero, slide_neg_slide]
    rfl
  have sz : size z ^ 2 = size x ^ 2 - piCov D r r := by
    rw [show z = cadd x (central (-piMeans D r)) from rfl, size_sq_cadd, hp,
      eval_central_neg, eval_means, size_central_sq_neg, size_means_sq]
    ring
  have pz (s : ι → ℝ) : pair (central s) z = 0 := by
    rw [pair_comm, pair_slide_left, hp, eval_central,
      pair_comm (central (-piMeans D r)), pair_central_neg, pair_comm, add_neg_cancel]
  have hz : (pi D).eval q x - piCov D q r ≤ pair y z := by
    rw [pair_slide_left, pz, add_zero, pair_slide_right, pair_opt_central D hq,
      eval_central_neg, eval_means]
    exact sub_le_sub (hq.eval_le_pair hx) le_rfl
  have hd := sq_nonneg (dist y (dil t z))
  rw [dist_sq_eq, sy, size_dil ht, mul_pow, sz, pair_dil_right ht] at hd
  cash only [mul_le_mul_of_nonneg_left hz ht, hd]

end Pi

/-! ## Refinements -/

variable (D : MatrixDegree P L) {g h : Grading L}

lemma piMeans_bare_cell (hg : D.GradingRegular g) (X : P.Swatch) :
    piMeans (D.cell hg) (bare X) = fun i => X ⬝ₘ D.cellMean g i := by
  funext i
  rw [piMeans_bare, mean_cell]

lemma piCov_bare_cell (hg : D.GradingRegular g) (X Y : P.Swatch) :
    piCov (D.cell hg) (bare X) (bare Y) = D.cellCov g X Y := by
  rw [piCov_apply, piMeans_bare_cell, piMeans_bare_cell, cellCov_apply]

lemma piResidual_bare_cell (hg : D.GradingRegular g) (X : P.Swatch) :
    piResidual (D.cell hg) (bare X) =
      ((D.graded hg).view X).energy - D.squareMean g X / 2 := by
  rw [piResidual, piCov_bare_cell, cellCov_self, energy_bare, graded]

variable (w : g.Refinement h) (hg : D.GradingRegular g) (hh : D.GradingRegular h)

/-- The refined means project back to the original means. -/
lemma pair_means_refine (q : Request P g.Gr) (s : g.I → ℝ) :
    pair (central (piMeans (D.cell hh) (Request.map w.gradeF q))) (w.gradeF (central s)) =
      (D.graded hg).eval q (central s) := by
  rw [← D.eval_refine w (hh := hh) (simple_central (D.cell hg) s).regular
    (w.alignedF_central s) q, w.gradeF_central]
  exact (eval_central (D.cell hh) _ _).symm

lemma dist_means_refine (q : Request P g.Gr) :
    dist (central (piMeans (D.cell hh) (Request.map w.gradeF q)))
        (w.gradeF (central (piMeans (D.cell hg) q))) ^ 2 =
      piCov (D.cell hh) (Request.map w.gradeF q) (Request.map w.gradeF q) -
        piCov (D.cell hg) q q := by
  rw [dist_sq_eq, w.size_gradeF, size_means_sq, size_means_sq,
    D.pair_means_refine w hg hh, graded, eval_means]
  ring

lemma piCov_le_refine (q : Request P g.Gr) :
    piCov (D.cell hg) q q ≤ piCov (D.cell hh) (Request.map w.gradeF q) (Request.map w.gradeF q) := by
  rw [← sub_nonneg, ← D.dist_means_refine w hg hh]
  exact sq_nonneg _

end OAI.NumberTheory.BSD.Paints.MatrixDegree
