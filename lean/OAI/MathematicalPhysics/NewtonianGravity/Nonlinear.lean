module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.Analytic
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nonlinear perturbation bounds: remainder under composition, sensitivity, fixed point
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity
open Filter Metric Asymptotics
open scoped FastNormed

/-! ## Analytic error calculus -/

section

variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {z : ι → E} {v : ι → ℝ}

/-- Analytic closeness of two families (only estimate on the difference). -/
abbrev AErr (l : Filter ι) (z : ι → E) (v w : ι → ℝ) (f g : ι → E → F) : Prop :=
  AEst l z v (fun i y => f i y - g i y) w

variable {w : ι → ℝ} {f g : ι → E → F}

lemma AEst.sub_in (hg : AEst l z v g w) (h : AErr l z v w f g) :
    AEst l z v f w :=
  (h.add hg).congr (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma AMov.sub_in (hg : AMov l z v g w) (h : AErr l z v w f g) :
    AMov l z v f w :=
  (h.mov.add hg).congr (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma AErr.weaken (h : AErr l z v w f g) {w' : ι → ℝ} (hw : w =O[l] w') :
    AErr l z v w' f g := h.mono hw

lemma AErr.symm (h : AErr l z v w f g) : AErr l z v w g f :=
  (AEst.neg h).congr (.of_forall fun _ => (neg_sub ..).symm)

lemma AErr.trans {p : ι → E → F} (h : AErr l z v w f g) (h' : AErr l z v w g p) :
    AErr l z v w f p :=
  (AEst.add h h').congr (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma AErr.refl (hv : ∀ᶠ i in l, 0 < v i) (p : ι → E → F) :
    AErr l z v w p p :=
  (AEst.zero hv).congr (.of_forall fun _ => sub_self _)

lemma AErr.pair (h : AErr l z v w f g)
    {p q : ι → E → G} (h' : AErr l z v w p q) :
    AErr l z v w (fun i y => (f i y, p i y)) (fun i y => (g i y, q i y)) :=
  AEst.prodMk h h'

lemma AErr.left {p q : ι → E → F × G} (h : AErr l z v w p q) :
    AErr l z v w (fun i y => (p i y).1) (fun i y => (q i y).1) :=
  AEst.fst h

end

/-! ## Second order -/

section
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem remainder {q : Y → Z} {c y v : Y} {s ε M : ℝ}
    (hq : HolBound s q c M) (hs : 0 < s)
    (hy : dist y c ≤ s / 4) (he : ε ≤ s / 4) (hv : ‖v‖ ≤ ε) :
    ‖q (y + v) - q y - fderiv ℂ q y v‖ ≤ (M / (s / 4) / (s / 4)) * ε * ε := by
  have hinc (z) (hz : z ∈ closedBall y ε) : z ∈ closedBall c (s / 2) := by
    rw [mem_closedBall] at *
    est [dist_triangle z y c, hz, hy, he]
  have hy' : y ∈ closedBall y ε := mem_closedBall_self ((norm_nonneg _).trans hv)
  have hM : 0 ≤ M / (s / 4) / (s / 4) := by est [hs, hq.nonneg hs]
  have hd (z) (hz : z ∈ closedBall y ε) : DifferentiableAt ℂ q z :=
    (hq.analytic z (lt_of_le_of_lt (mem_closedBall.mp (hinc z hz)) (by est [hs]))).differentiableAt
  have hb (z) (hz : z ∈ closedBall y ε) :
      ‖fderiv ℂ q z - fderiv ℂ q y‖ ≤ M / (s / 4) / (s / 4) * ε := by
    have h := (hq.fderiv (s := 3 * s / 4) (by est [hs])).lip
      (s := s / 2) (by est [hs]) (hinc z hz) (hinc y hy')
    rw [show s - 3 * s / 4 = s / 4 by est, show 3 * s / 4 - s / 2 = s / 4 by est, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz hM)
  have hz : y + v ∈ closedBall y ε := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have ht := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le' hd hb hy' hz
  rw [add_sub_cancel_left] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hM ((norm_nonneg _).trans hv)))

private theorem hol_remaining {q : Y → Z} {b d : X → Y} {c : Y} {x : X} {r s ε M : ℝ}
    (hq : HolBound s q c M) (hb : HolBound r b x (s / 4)) (hd : HolBound r d x ε)
    (hs : 0 < s) (he : ε ≤ s / 4) :
    HolBound r (fun z => q (c + b z + d z) - q (c + b z) - fderiv ℂ q (c + b z) (d z))
      x (M / (s / 4) / (s / 4) * ε * ε) := by
  have hnear (z) (hz : z ∈ ball x r) : dist (c + b z) c ≤ s / 4 := by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hb.bound z hz
  refine ⟨?_, fun z hz => remainder hq hs (hnear z hz) he (hd.bound z hz)⟩
  have h0 : HolBound s q (c + 0) M := by simpa only [add_zero]
  have hv := ((h0.fderiv (s := s / 2) (by est [hs])).translate.comp_zero hb
    (by est [hs])).clm_apply hd
  have ha := h0.translate.comp_zero hb (by est [hs])
  have hb' := h0.translate.comp_zero (hb.add hd) (by est [hs, he])
  simp only [add_assoc]
  exact ((hb'.sub ha).sub hv).analytic

end

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open Cplx

private theorem real_remaining {q : F → G} {b d : E → F} {c : F} {x : E} {r s ε M : ℝ}
    (hq : ABound s q c M) (hb : ABound r b x (s / 4)) (hd : ABound r d x ε)
    (hs : 0 < s) (he : ε ≤ s / 4) :
    ABound r (fun z => q (c + b z + d z) - q (c + b z) - fderiv ℝ q (c + b z) (d z))
      x (M / (s / 4) / (s / 4) * ε * ε) := by
  refine .of_hol (hol_remaining hq.extend hb.extend hd.extend hs he) ?_
  intro z hz
  have hi : ofReal (c + b z) ∈ ball (ofReal c) s := by
    rw [ofReal_mem_ball, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hb.bound z hz).trans_lt (by est [hs])
  have ht := (hq.extend.analytic _ hi).differentiableAt
  rw [extend_ofReal b, extend_ofReal d, ← ofReal_add, ← ofReal_add, extend_ofReal,
    extend_ofReal, fderiv_extend_ofReal ht, map_ofReal, ofReal_sub, ofReal_sub]

/-- Second-order estimate for composition when perturbing an argument by
a small amount. -/
theorem AMov.compose_remainder {ι : Type*} {l : Filter ι}
    {x : ι → E} {q : ι → F → G} {b d : ι → E → F} {r s ε w : ι → ℝ}
    (hb : AMov l x r b s)
    (hd : AEst l x r d ε)
    (he : ε =o[l] s)
    (hq : AMov l (fun i => b i (x i)) s q w) :
    AEst l x r
      (fun i z => q i (b i z + d i z) - q i (b i z) - fderiv ℝ (q i) (b i z) (d i z))
      (fun i => w i * (ε i / s i) ^ 2) := by
  obtain ⟨a, ha, C, _, h₁⟩ := hq.est.bound
  obtain ⟨t, ht, h₂⟩ := hb.small_bound (show 0 < a / 4 by est [ha])
  obtain ⟨u, hu, D, _, h₃⟩ := hd.bound
  have hsmall : ∀ᶠ i in l, D * |ε i| ≤ a * s i / 4 := by growth [he, ha, hq.pos]
  have ho : (fun i => (C * |w i|) / (a * s i / 4) / (a * s i / 4) * (D * |ε i|) * (D * |ε i|))
      =O[l] (fun i => w i * (ε i / s i) ^ 2) := by growth
  refine .of_bound hb.pos (lt_min ht hu) ho ?_
  filter_upwards [h₁, h₂, h₃, hb.pos, hq.pos, hsmall] with i h₁ h₂ h₃ hr hs he
  rw [abs_of_pos hs, div_mul_eq_mul_div] at h₂
  have h := real_remaining h₁
    (h₂.shrink (mul_le_mul_of_nonneg_right (min_le_left t u) hr.le))
    (h₃.shrink (mul_le_mul_of_nonneg_right (min_le_right ..) hr.le))
    (mul_pos ha hs) he
  simp only [add_sub_cancel, sub_sub_sub_cancel_right, fderiv_sub_const] at h
  exact h

section
variable {ι : Type*} {l : Filter ι} {x : ι → E}
  {r s w ε : ι → ℝ} {a b : ι → E → F} {f : ι → F → G}

/-- An inner error of size `ε` on scale `s` costs `ε/s` in the outer estimate. -/
theorem AMov.comp_sub
    (hf : AMov l (fun i => b i (x i)) s f w)
    (hb : AMov l x r b s)
    (hd : AEst l x r (fun i y => a i y - b i y) ε)
    (he : ε =o[l] s) :
    AEst l x r (fun i y => f i (a i y) - f i (b i y)) (fun i => w i * ε i / s i) := by
  have h := hb.compose_remainder hd he hf
  simp only [add_sub_cancel] at h
  have rem := h.mono (show _ =O[l] (fun i => w i * ε i / s i) by growth [he])
  have lin := (hf.fderiv.comp_mov hb).clm_apply hd
  exact (lin.mono (by growth)).sub_in rem

end

variable {ι : Type*} {x y z : ι → E} {r v : ι → ℝ} {l : Filter ι}

/-- Quantitative sensitivity at points in the tube. -/
theorem AMov.value_sub_bigO {f : ι → E → F}
    (hf : AMov l x r f v)
    (hy : (fun i => y i - x i) =o[l] r)
    (hz : (fun i => z i - x i) =o[l] r) :
    (fun i => f i (y i) - f i (z i)) =O[l] (fun i => v i / r i * ‖y i - z i‖) := by
  obtain ⟨d, hd, c, _, hl⟩ := hf.lip
  have hy' := (tendsto_near hf.pos hy).eventually (near_ball hd)
  have hz' := (tendsto_near hf.pos hz).eventually (near_ball hd)
  have h := (hl.and (hy'.and hz')).mono fun _ t => t.1 _ t.2.1 _ t.2.2
  growth [h]

/-! ## Fixed point -/

/-- Small analytic map → analytic fixed point depending on parameter.
Also uniqueness in a fixed fraction of the radius. -/
theorem AEst.fix_small [CompleteSpace F] {f : ι → E × F → F}
    (hf : AEst l (fun i => (x i, 0)) r f v) (hs : v =o[l] r) :
    let q := fun i a => rootNear (fun b => b - f i (a, b)) 0
    AEst l x r q v ∧
    (∀ᶠ p in OAI.MathematicalPhysics.NewtonianGravity.near l x r, q p.1 p.2 = f p.1 (p.2, q p.1 p.2)) ∧
    ∃ d > 0, ∀ᶠ p in OAI.MathematicalPhysics.NewtonianGravity.near l x r,
      ∀ b, ‖b‖ < d * r p.1 → b = f p.1 (p.2, b) → b = q p.1 p.2 := by
  obtain ⟨d, hd, c, _, hb⟩ := hf.bound
  have hc : ∀ᶠ i in l, c * |v i| < d * r i / 2 := by growth [hs, hd, hf.pos]
  have he := ((hb.and hc).and hf.pos).mono
    (fun _ h => h.1.1.fixed (mul_pos hd h.2) h.1.2)
  have ho : (fun i => c * |v i|) =O[l] v := by growth
  exact ⟨.of_bound hf.pos hd ho (he.mono fun _ h => h.1),
    eventually_near.mpr ⟨d, hd, he.mono fun _ h a ha => (h.2 a ha).1⟩,
    d, hd, eventually_near.mpr ⟨d, hd, he.mono fun _ h a ha => (h.2 a ha).2⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity
