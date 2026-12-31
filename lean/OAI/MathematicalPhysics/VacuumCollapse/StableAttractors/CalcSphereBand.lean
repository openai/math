module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Area of a perturbed latitude band

If a height function on the two-sphere is perturbed by something
small in C² (constant shift allowed), its sublevel sets `|f| ≤ ε`
still have area O(ε). Quantitative statement: `area_band`.

* Work on the closed ball. For the part of the set in `Df(0) ≥ 0`
  (a hemisphere), use latitudes relative to a maximizing pole n.
  Since the derivative only varies a little, and `Df(n)` is a large
  multiple of n (`Good.pole`), it suffices to consider heights z > -1/2.
* On each meridian in this region f is increasing with derivative
  bounded below (with respect to z): see `slope`. Indeed we can
  approximate this derivative by substituting `Df(n)` for `Df(x)`:
  the distance to n compensates for the blow-up of dx/dz.
* Now use the mean value theorem and integrate. Replace f by -f to
  get the other hemisphere.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set MeasureTheory
open scoped Real

-- begin internal

namespace BandAux
open Extensions
open scoped Price

def ball := {x : X 3 | len x ≤ 1}

lemma center : 0 ∈ ball := by simp [ball]
lemma inc : shell 3 ⊆ ball := fun _ hx => (len_of_mem_shell hx).le

lemma convex : Convex ℝ ball := by
  intro x hx y hy a b ha hb hab
  refine (len_add_le _ _).trans ?_
  rw [len_smul, len_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  price only [ha, hb, hab, show len x ≤ 1 from hx, show len y ≤ 1 from hy]

structure Good (f : X 3 → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  reg : COn 2 f ball
  large : ∃ v ∈ shell 3, m ≤ fderiv ℝ f 0 v
  small : ∀ x ∈ ball, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ m / 100

variable {f : X 3 → ℝ} {m : ℝ}

lemma Good.neg (h : Good f m) : Good (-f) m where
  pos := h.pos
  reg x hx := (h.reg x hx).neg
  large := by
    obtain ⟨v, hv, h⟩ := h.large
    exact ⟨-v, neg_mem_shell.mpr hv, by simpa [fderiv_neg]⟩
  small x hx := by
    have e : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
    rw [e, fderiv_neg]
    exact le_trans (norm_neg (fderiv ℝ (fderiv ℝ f) x)).le (h.small x hx)

lemma Good.diff (h : Good f m) {x} (hx : x ∈ ball) : DifferentiableAt ℝ f x :=
  (h.reg x hx).differentiableAt (by decide)

lemma Good.lip (h : Good f m) {x y} (hx : x ∈ ball) (hy : y ∈ ball) (v : X 3) :
    |fderiv ℝ f x v - fderiv ℝ f y v| ≤ m / 100 * len (x-y) * len v := by
  refine ((fderiv ℝ f x - fderiv ℝ f y).le_opNorm v).trans ?_
  have hd z hz : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((h.reg z hz).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hb := convex.norm_image_sub_le_of_norm_fderiv_le hd h.small hy hx
  exact mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left (norm_le_len _) (by price only [h.pos])))
    (norm_le_len _) (norm_nonneg _) (by price only [h.pos, len_nonneg (x-y)])

structure Pole (f : X 3 → ℝ) (m : ℝ) (n : X 3) : Prop where
  unit : n ∈ shell 3
  large : 0.9 * m ≤ fderiv ℝ f n n
  normal : ∀ v, fderiv ℝ f n v = fderiv ℝ f n n * (n ⬝ᵥ v)

lemma Good.pole (h : Good f m) : ∃ n, Pole f m n := by
  obtain ⟨n, hn, he⟩ := (isCompact_len_le 3 1).exists_isMaxOn ⟨0, center⟩
    (fun _ hx => (h.reg _ hx).continuousAt.continuousWithinAt)
  have p x (hx : x ∈ ball) : fderiv ℝ f n x ≤ fderiv ℝ f n n := by
    rw [← sub_nonpos, ← map_sub]
    exact he.isLocalMaxOn.hasFDerivWithinAt_nonpos (h.diff hn).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (convex.segment_subset hn hx))
  have hp : 0.9 * m ≤ fderiv ℝ f n n := by
    obtain ⟨v, hv, ev⟩ := h.large
    apply le_trans _ (p v (inc hv))
    have hl := h.lip hn center v
    rw [len_of_mem_shell hv, sub_zero, mul_one] at hl
    price only [hl, ev, h.pos, show len n ≤ 1 from hn]
  have hu : n ∈ shell 3 := by
    rcases lt_or_eq_of_le (show len n ≤ 1 from hn) with hlt | hu
    · have nz : 0 < fderiv ℝ f n n := (mul_pos (by norm_num) h.pos).trans_le hp
      have hm := he.isLocalMax (continuous_len.continuousAt (ge_mem_nhds hlt))
      rw [hm.fderiv_eq_zero, zero_apply] at nz
      exact (lt_irrefl _ nz).elim
    · exact hu
  have hm : IsLocalMax (f ∘ ang) n := by
    simp only [IsLocalMax, IsMaxFilter, Function.comp_apply, ang_of_mem hu]
    exact ((tendsto_ang_of_mem hu).eventually self_mem_nhdsWithin).mono fun _ hx => he (inc hx)
  refine ⟨n, hu, hp, fun v => ?_⟩
  have hz := fderiv_comp_ang hu (h.diff hn) (dot_tanPart hu v)
  rw [hm.fderiv_eq_zero, zero_apply, tanPart, map_sub, map_smul, smul_eq_mul, mul_comm] at hz
  exact sub_eq_zero.mp hz.symm

lemma lat_deriv {z : ℝ} (hz : z ∈ Ioo (-1) 1) (w : X 2) :
    HasDerivAt (fun s => latitude s w)
      (X.cons 1 ((-z / √(1-z^2)) • w)) z := by
  have h : 0 < 1-z^2 := by price only [hz.1, hz.2]
  have hd : HasDerivAt (fun s => √(1-s^2)) (-z / √(1-z^2)) z := by
    convert! (((hasDerivAt_pow 2 z).const_sub 1).sqrt h.ne') using 1
    ring
  exact (hasDerivAt_id' z).xcons (hd.smul_const w)

variable {n : X 3} (U : X 3 →L[ℝ] X 3) (hU : ∀ v, len (U v) = len v)
  (hcoord : ∀ v, n ⬝ᵥ U v = v 0)
include hU hcoord

lemma slope (h : Good f m) (p : Pole f m n)
    {z : ℝ} (hz : z ∈ Ioo (-1/2) 1) {w} (hw : w ∈ shell 2) :
    let F (s : ℝ) := f (U (latitude s w))
    DifferentiableAt ℝ F z ∧ 0.8 * m ≤ deriv F z := by
  intro F
  let x := U (latitude z w)
  let v := U (X.cons 1 ((-z / √(1-z^2)) • w))
  have hz' : z ∈ Ioo (-1) 1 := ⟨lt_trans (by norm_num) hz.1, hz.2⟩
  have hx : x ∈ shell 3 := by
    rw [mem_shell, hU]
    exact latitude_mem (Ioo_subset_Icc_self hz') hw
  have hd : HasDerivAt F (fderiv ℝ f x v) z :=
    (h.diff (inc hx)).along_path (U.hasFDerivAt.comp_hasDerivAt z (lat_deriv hz' w)) rfl
  rw [hd.deriv]
  refine ⟨hd.differentiableAt, ?_⟩
  have he : (len (x-n))^2 = 2 * (1-z) := by
    rw [len_sub_sq, len_of_mem_shell hx, len_of_mem_shell p.unit,
      dotProduct_comm, hcoord, latitude_head]
    ring
  have hz2 : 0 < 1-z^2 := by price only [hz'.1, hz'.2]
  have hv : len v ^ 2 = 1 / (1-z^2) := by
    rw [hU, X.len_sq_tail, X.cons_zero, X.tail_cons, len_smul, len_of_mem_shell hw,
      mul_one, sq_abs, div_pow, Real.sq_sqrt hz2.le]
    rw [one_pow, even_two.neg_pow, one_add_div hz2.ne', sub_add_cancel]
  have hb : len (x-n) * len v ≤ 2 := by
    apply (sq_le_sq₀ (mul_nonneg (len_nonneg _) (len_nonneg _)) (by norm_num)).mp
    rw [mul_pow, he, hv, ← mul_div_assoc, div_le_iff₀ hz2]
    price only [hz.1, hz.2]
  have hl := h.lip (inc hx) (inc p.unit) v
  have ed : n ⬝ᵥ v = 1 := (hcoord _).trans (X.cons_zero ..)
  rw [p.normal, ed, mul_one, mul_assoc] at hl
  price only [hl, hb, h.pos, p.large]

def half (f : X 3 → ℝ) (ε : ℝ) :=
  {x ∈ shell 3 | |f x| ≤ ε ∧ 0 ≤ fderiv ℝ f 0 x}

lemma length_bound (h : Good f m) (p : Pole f m n)
    (ε : ℝ) {w} (hw : w ∈ shell 2) :
    volume ({z : ℝ | U (latitude z w) ∈ half f ε} ∩ Ioo (-1) 1) ≤
      ENNReal.ofReal (6 * ε / m) := by
  let S := {z : ℝ | U (latitude z w) ∈ half f ε} ∩ Ioo (-1) 1
  let F (z : ℝ) := f (U (latitude z w))
  have inc' : S ⊆ Ioo (-1/2) 1 := by
    rintro z ⟨⟨hx, _, hp⟩, hz⟩
    have hl := h.lip (inc p.unit) center (U (latitude z w))
    rw [p.normal, hcoord, latitude_head, len_of_mem_shell hx, sub_zero,
      len_of_mem_shell p.unit, mul_one, mul_one] at hl
    refine ⟨?_, hz.2⟩
    price only [hp, hl, p.large, h.pos]
  have hd z (hz : z ∈ Ioo (-1/2) 1) :
      DifferentiableAt ℝ F z ∧ 0.8 * m ≤ deriv F z :=
    slope U hU hcoord h p hz hw
  have he z y (hz : z ∈ S) (hy : y ∈ S) : y-z ≤ 6 * ε / m := by
    have hz' : |F z| ≤ ε := hz.1.2.1
    have hy' : |F y| ≤ ε := hy.1.2.1
    rw [le_div_iff₀ h.pos]
    rcases le_total z y with hzy | hzy
    · have h1 := (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv
        (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
        (fun t ht => (hd t (interior_subset ht)).2) z (inc' hz) y (inc' hy) hzy
      price only [hz', hy', h1]
    · price only [hz', hzy, h.pos]
  refine (Real.volume_le_diam S).trans (Metric.ediam_le_of_forall_dist_le ?_)
  intro z hz y hy
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨he y z hy hz, he z y hz hy⟩

omit hU hcoord

lemma Good.half_bound (h : Good f m) (ε : ℝ) :
    area 3 (half f ε) ≤ ENNReal.ofReal (6 * ε / m) * ENNReal.ofReal (2 * π) := by
  have hs : MeasurableSet (half f ε) := by
    have hc : ContinuousOn (fun x => (|f x|, fderiv ℝ f 0 x)) (shell 3) :=
      ContinuousOn.prodMk (ContinuousOn.abs (fun _ hx =>
        (h.diff (inc hx)).continuousAt.continuousWithinAt))
        (fderiv ℝ f 0).continuous.continuousOn
    exact (hc.preimage_isClosed_of_isClosed (isCompact_shell 3).isClosed
      (isClosed_Iic.prod isClosed_Ici)).measurableSet
  obtain ⟨n, p⟩ := h.pole
  obtain ⟨U, hU, hn⟩ := exists_map_of_len
    ((len_axis (ι := Fin 3) 0).trans (len_of_mem_shell p.unit).symm)
  have hcoord v : n ⬝ᵥ U v = v 0 := by
    rw [← hn, dot_map_of_len U hU, axis_dot]
  have hm := (area_preserving U hU).comp measurePreserving_latitude
  rw [← hm.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm (hm.measurable hs),
    ← area_two_univ, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_area 2] with w hw
  rw [Measure.restrict_apply' measurableSet_Ioo]
  exact length_bound _ hU hcoord h p ε hw

end BandAux

open BandAux

-- end internal

/-- Band estimate; a first derivative large at the center,
with small Hessian throughout the ball. -/
public theorem area_band {f : X 3 → ℝ} {m ε : ℝ}
    (hm : 0 < m) (hf : COn 2 f {x | len x ≤ 1})
    (hl : ∃ v ∈ shell 3, m ≤ fderiv ℝ f 0 v)
    (hs : ∀ x, len x ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ m / 100)
    (hε : 0 ≤ ε) :
    (area 3).real {x | |f x| ≤ ε} ≤ 24 * π * ε / m := /-impl-/ by
  have h : Good f m := ⟨hm, hf, hl, hs⟩
  have hb : area 3 {x | |f x| ≤ ε} ≤ area 3 (half f ε ∪ half (-f) ε) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_area 3] with x hx
    intro h'
    rcases le_total 0 (fderiv ℝ f 0 x) with h₁ | h₁
    · exact Or.inl ⟨hx, h', h₁⟩
    · exact Or.inr ⟨hx, by rw [Pi.neg_apply, abs_neg]; exact h',
        by simpa [fderiv_neg]⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hb.trans ((measure_union_le ..).trans
    ((add_le_add (h.half_bound ε) (h.neg.half_bound ε)).trans ?_)))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
