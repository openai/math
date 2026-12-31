module

public import OAI.NumberTheory.Langlands.BlochKato.Solar
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reach
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure

import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Absolute chord slack in generic geometry

For certain long trajectories the CAT slack in a fixed chord test not
only remains controlled on the long scale, but tends to zero. This is due
to absolute preservation of squared distances under shear and Euclidean
cancellation for thermal trajectories. The latter reduces the slack
to endpoints which, on their own scales, hardly move at all.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open _root_.Matrix EN Probability.Langlands.Cov Filter
open scoped Topology Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {I κ m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {E : κ → Type} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}
  (U : UFrame I) (L : I → ℝ) (c : Tapestry E W X)
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}

def gap {Z : Type} [Dist Z] (u : ℝ) (x y p : Z) : ℝ :=
  slack u (dist x y) (dist x p) (dist y p)

structure Trajectory (S : Stack E m) (f : ℝ → Point m) : Prop where
  pace : Paced U L (fun i => f (L i))
  chord (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun i => gap (t / L i) (c i S (f 0)) (c i S (f (L i))) (c i S (f t)))
      U.f (𝓝 0)

variable {U L c}

lemma Paced.fixed (P : Point m) : Paced U L (fun _ => P) :=
  ⟨.const _, fun _ => P, fun _ => rfl⟩

namespace Trajectory

open Analysis.Langlands Probability.Langlands

lemma fixed (P : Point m) (S : Stack E m) : Trajectory U L c S (fun _ => P) where
  pace := .fixed _
  chord t _ := by simp [gap, slack]

lemma prod {S : Stack E m} {T : Stack E n} {f g}
    (hf : Trajectory U L c S f) (hg : Trajectory U L c T g) :
    Trajectory U L c (S.sum T) (fun s => (f s).prod (g s)) where
  pace := ⟨hf.pace.tame.prod hg.pace.tame, fun s => (f s).prod (g s), fun _ => rfl⟩
  chord t ht := by
    have H := (hf.chord t ht).add (hg.chord t ht)
    rw [add_zero] at H
    apply H.congr
    intro i
    simp only [Shuttle.split, gap, slack, dist_push, dist_tens_sq]
    ring

variable (h : Wings U L c e w)

include h in
lemma shear {S : Stack E (m ⊕ n)} {f} (hf : Trajectory U L c S f)
    (A : Matrix n m ℂ) :
    Trajectory U L c S (fun t => lower A • f t) where
  pace := ⟨hf.pace.tame.act (.const _), fun t => lower A • f t, fun _ => rfl⟩
  chord t ht := by
    have hu : Tendsto (fun i => t / L i) U.f (𝓝 0) :=
      tendsto_const_nhds.div_atTop h.long
    have hv := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hu
    have H := (hf.chord t ht).add
      (((hv.mul (h.far S A _ _ (.fixed (f 0)) (.fixed (f t)))).add
        (hu.mul (h.far S A _ _ hf.pace (.fixed (f t))))).sub
        ((hu.mul hv).mul (h.far S A _ _ (.fixed (f 0)) hf.pace)))
    simp only [mul_zero,add_zero,sub_zero] at H
    apply H.congr
    intro i
    unfold gap slack
    ring

private lemma thermal_gap {G : Geo finiteKit} {A : Lab finiteKit}
    (x y p : State G A) {u t s : ℝ} (hu : t = u*s) :
    gap u x (warm y (-s)) (warm p (-t)) = gap u x y p := by
  subst t
  unfold gap slack
  rw [dist_warm_warm, dist_comm x (warm y _), dist_comm x (warm p _),
    dist_warm_sq, dist_warm_sq, dist_warm_sq, dist_comm p x, dist_comm y x]
  ring

private lemma thermal_le {G : Geo finiteKit} {A : Lab finiteKit}
    (x y p : State G A) {u t s : ℝ} (hu : t = u*s) (h₀ : 0 ≤ u) :
    ‖gap u x y p‖ ≤ (dist (warm x t) p + u * dist (warm x s) y)^2 := by
  rw [← thermal_gap x y p hu]
  have a (z) (r : ℝ) : dist (warm x r) z = dist x (warm z (-r)) := by
    rw [← dist_warm _ _ (-r), warm_neg]
  rw [a p, a y]
  generalize warm p (-t) = p'
  generalize warm y (-s) = y'
  unfold gap slack
  have h : (dist x y' - dist x p')^2 ≤ (dist y' p')^2 := by
    rw [← sq_abs, dist_comm x y', dist_comm x p']
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) _
  have h' : (dist y' p')^2 ≤ (dist x y' + dist x p')^2 :=
    pow_le_pow_left₀ dist_nonneg ((dist_triangle y' x p').trans_eq (by rw [dist_comm y' x])) _
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · linear_combination u * h'
  · linear_combination u * h + sq_nonneg (dist x p' - u * dist x y')

include h

lemma thermal {r : ℝ} (hw : Weighs U.f r c) (S : Stack E m) :
    Trajectory U L c S (fun t => Cov.scale (-t) 1) where
  pace := by
    let s := U.cls (fun i => Real.exp (L i))
    have pos : Budget s (fun i => Real.exp (L i)) := budget_real.mpr moderate_self
    have neg : Budget s (fun i => Real.exp (-L i)) :=
      .of_limit (Real.tendsto_exp_neg_atTop_nhds_zero.comp h.long)
    have aux (f : I → ℝ) (hf : Budget s (fun i => Real.exp (f i))) :
        Budget s (fun i => (Cov.scale (f i) (1 : Point m)).val) := by
      simp only [val_scale, two_mul, Real.exp_add]
      exact (hf.mul hf).clm (.toSpanSingleton ℝ _)
    refine ⟨⟨aux _ neg, ?_⟩, fun t => Cov.scale (-t) 1, fun _ => rfl⟩
    have eq (Q : Point m) : (Q.unit)⁻¹.val = Q⁻¹.val := by
      symm
      exact Matrix.inv_eq_right_inv (Units.mul_inv Q.unit)
    have inv : (1 : Point m)⁻¹ = 1 := Point.ext (by simp)
    simpa only [eq, inv_scale, inv, neg_neg] using! aux _ pos
  chord t ht := by
    have H := ((hw.thermal S 1 t).add ((h.heat S).const_mul t)).pow 2
    rw [mul_zero,add_zero,zero_pow (by decide)] at H
    rw [neg_zero,scale_zero]
    refine squeeze_zero_norm' ?_ H
    filter_upwards [h.long.eventually (eventually_gt_atTop 0)] with i hi
    rw [mul_div_left_comm, mul_comm _ (t / L i)]
    exact thermal_le _ _ _ (div_mul_cancel₀ _ hi.ne').symm (by positivity)

private theorem solar (he : ∀ᶠ i in U.f, Resolves (e i))
    {S : Stack E m} {f} (hf : Trajectory U L c S f)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i =>
      (s * dist (c i S (f 0)) (c i S (f (L i))))^2 -
        (e i).δ (c i S (f 0)) (c i S (f (L i))) s (w i)^2) U.f (𝓝 0) := by
  apply squeeze_zero_norm' _ (h.solar S _ _ (.fixed (f 0)) hf.pace _ hs)
  filter_upwards [he] with i hi
  have := hi.cone
  obtain ⟨_,_,he⟩ := hi.law
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ (he.δ_nonneg _ _ _ (w i))
    (he.δ_le (c i S (f 0)) (c i S (f (L i))) hs.le _) 2)
  rw [Real.norm_of_nonneg hd]
  refine le_mul_of_one_le_right hd (one_le_pow₀ ?_)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right dist_nonneg) dist_nonneg

/-- Increment lower bound along the chord, from the long increment.
Temperature norms should be bounded (we use convergence here). -/
theorem lower_test (he : ∀ᶠ i in U.f, Resolves (e i))
    {S : Stack E m} {f} (hf : Trajectory U L c S f)
    {v : ∀ i, Tone (Strip (W i) m)} {a b : ℝ}
    (hv : Tendsto (fun i => dist ((v i).state (X i)) 0) U.f (𝓝 a))
    {t : ℝ} (ht : 0 ≤ t)
    (hL : Tendsto (fun i =>
      ((e i).J (c i S (f (L i))) (v i) (w i) - (e i).J (c i S (f 0)) (v i) (w i)) / L i)
      U.f (𝓝 b)) :
    ∀ q < t * b, ∀ᶠ i in U.f, q <
      (e i).J (c i S (f t)) (v i) (w i) - (e i).J (c i S (f 0)) (v i) (w i) := by
  intro q hq
  let s := (a^2+1) / (t*b-q)
  have hq' : 0 < t*b-q := sub_pos.mpr hq
  have hs : 0 < s := by unfold s; positivity
  have hu : Tendsto (fun i => t / L i) U.f (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.long
  have hr := (((hv.pow 2).const_mul 2).add ((hf.chord t ht).const_mul (s^2))).add
    ((hu.mul (tendsto_const_nhds (x := (3:ℝ)) |>.sub hu)).mul (solar h he hf hs))
  have hcmp := hr.eventually_lt
    (((hL.const_mul t).sub_const q).const_mul (2*s)) (by
      rw [mul_assoc 2, show s * (t*b-q) = _ from div_mul_cancel₀ _ hq'.ne']
      linarith)
  filter_upwards [hcmp,he,h.long.eventually (eventually_gt_atTop t)] with i hi he hl
  have hl' := lt_of_le_of_lt ht hl
  have := he.cone
  obtain ⟨_,_,he⟩ := he.law
  have H := lt_of_le_of_lt
    (he.chord _ _ _ _ hs (div_nonneg ht hl'.le) ((div_le_one hl').mpr hl.le) (w i)) hi
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*s)).mp
  linear_combination H

end Trajectory
end OAI.NumberTheory.Langlands.BlochKato.Cal
