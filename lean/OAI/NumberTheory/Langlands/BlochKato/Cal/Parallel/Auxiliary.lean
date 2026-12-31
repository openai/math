module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Trajectory
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Rings

import OAI.Probability.Langlands.Cov.LDL
import OAI.NumberTheory.Langlands.BlochKato.Cal.Thermal
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Auxiliary coordinates

Lift the long trajectory to auxiliary registers carrying a small,
fixed linear combination of the source and cooling in tandem with
the target. This lets a small auxiliary shear correct the position
dependence in the source-target shear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Parallel

open Probability.Langlands

open _root_.Matrix EN Cov _root_.Filter
open scoped Topology Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {m z n : Type} [Fintype m] [Fintype z] [Fintype n]
  [DecidableEq m] [DecidableEq z] [DecidableEq n]

def packed (B : Matrix z m ℂ) (t : ℝ) : Point ((m ⊕ z) ⊕ n) :=
  (bridge B t).prod (Cov.scale (-t) 1)

def path (B : Matrix z m ℂ) (M : Matrix n m ℂ) (t : ℝ) : Point ((m ⊕ z) ⊕ n) :=
  lower (flank M 0 : Matrix n (m ⊕ z) ℂ) • packed B t

private lemma error (B : Matrix z m ℂ) (M dm : Matrix n m ℂ) (dc : Matrix n z ℂ) (t : ℝ) :
    dist (lower (flank (-dm) dc) • path B M t) (packed B t) =
      dist (lower (fromCols (Real.exp t • (M - dm + dc * B)) dc) •
        (1 : Point ((m ⊕ z) ⊕ n))) 1 := by
  let F := lower B * (1 : Frame m).prod (scaling (-t) : Frame z)
  let G := (scaling (-t) : Frame n)
  have hp : packed B t = F.prod G • (1 : Point ((m ⊕ z) ⊕ n)) := by
    have h {m n : Type} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n] :
        (1 : Point m).prod (1 : Point n) = 1 := Point.ext Matrix.fromBlocks_one
    rw [← h, prod_smul_prod, ← h]
    simp [F,G, packed, bridge, mul_smul, prod_smul_prod]
  have hf : flank (-dm) dc + flank M 0 = fromCols (M - dm) dc := by
    ext i (j|j) <;> simp [flank, sub_eq_add_neg, add_comm]
  rw [path, hp, ← mul_smul, lower_mul_lower, hf, ← mul_smul, lower_mul_prod,
    mul_smul, Cov.dist_smul]
  have hm :
      (G⁻¹).val * fromCols (M - dm) dc * F.val =
        fromCols (Real.exp t • (M - dm + dc * B)) dc := by
    simp only [F,G, Units.val_mul, inv_scaling, neg_neg, coe_scaling,
      coe_lower, Frame.coe_prod, Units.val_one]
    rw [smul_mul, Matrix.one_mul, smul_mul, ← Matrix.mul_assoc]
    simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_smul,
      zero_add, add_zero]
    ext i (j|j)
    · rfl
    · change Real.exp t • Real.exp (-t) • dc i j = dc i j
      rw [smul_smul, ← Real.exp_add]; simp
  rw [hm]

variable {I κ : Type} {U : UFrame I}

private lemma precise {B : Matrix z m ℂ} {M : Matrix n m ℂ}
    {dm : I → Matrix n m ℂ} {dc : I → Matrix n z ℂ} {t : I → ℝ}
    (hc : Tendsto dc U.f (𝓝 0))
    (hm : Tendsto (fun i => Real.exp (t i) • (M - dm i + dc i * B)) U.f (𝓝 0)) :
    Tendsto (fun i => dist (lower (flank (-dm i) (dc i)) • path B M (t i))
      (packed B (t i))) U.f (𝓝 0) := by
  have hp : Tendsto (fun i => fromCols (Real.exp (t i) • (M - dm i + dc i * B)) (dc i)) U.f (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    rintro (j|j)
    · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm i) j
    · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc i) j
  simp only [error, ← Cov.tendsto_iff_dist]
  simpa using ((continuous_lower.tendsto _).comp hp).smul
    (tendsto_const_nhds (x := (1 : Point ((m ⊕ z) ⊕ n))))

variable {E : κ → Type} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}
  {c : Tapestry E W X} {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
  {L : I → ℝ} (h : Wings U L c e w)
  (he : ∀ᶠ i in U.f, Resolves (e i))
  {r : ℝ} (hw : Weighs U.f r c)
  {S : Stack E m} {R : Stack E z} {T : Stack E n}

include h hw

private theorem longitude (T : Stack E n) :
    Tendsto (fun i => (lon (c i T (Cov.scale (-L i) 1)) - lon (c i T 1)) / L i)
      U.f (𝓝 (r * Fintype.card n)) := by
  have H := (h.heat T).mul_const (√(r * Fintype.card n))
  rw [zero_mul] at H
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun i => norm_nonneg _) ?_ H
  filter_upwards [hw.rate, h.long.eventually (eventually_gt_atTop 0)] with i hi hl
  have g := abs_lon_sub_le (warm (c i T 1) (L i)) (c i T (Cov.scale (-L i) 1))
  have hr : (X i).rate (Strip (W i) n) = r * Fintype.card n := by
    calc _ = _ := rate_reg
         _ = _ := by rw [hi,mul_comm]
  rw [lon_warm,hr, abs_sub_comm, ← sub_sub] at g
  rw [Real.norm_eq_abs, div_mul_eq_mul_div]
  rw [show ∀ a b : ℝ, a / L i - b = (a - L i*b) / L i by
    intros; rw [sub_div,mul_div_cancel_left₀ _ hl.ne'], abs_div, abs_of_pos hl]
  exact div_le_div_of_nonneg_right g hl.le

include he

omit [DecidableEq m] in
private theorem near {P Q : I → Point (m ⊕ n)}
    (A : ∀ i, Matrix n m (W i))
    (near : Tendsto (fun i =>
      (e i).δ (push (Strip.shear (A i)) (c i (S.sum T) (P i))) (c i (S.sum T) (Q i)) 1 (w i)
        / L i) U.f (𝓝 0))
    {a : I → ℝ} {b : ℝ} (hb : 0 < b) (ha : Tendsto a U.f (𝓝 b)) :
    Tendsto (fun i =>
      ((e i).J (c i (S.sum T) (P i)) (graphTone (-A i) (a i)) (w i) -
        (e i).J (c i (S.sum T) (Q i)) (graphTone 0 (a i)) (w i)) / L i) U.f (𝓝 0) := by
  have ht := hw.norm_graph (m := m) (n := n) (fun _ => 0) hb ha
  have H := (near.mul ht).add (((ht.pow 2).div_const 2).div_atTop h.long)
  rw [zero_mul, add_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [he, h.long.eventually (eventually_gt_atTop 0),
    ha.eventually (lt_mem_nhds hb)] with i hi hl hai
  have := hi.cone
  obtain ⟨_,_,hlaw⟩ := hi.law
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hl, div_mul_eq_mul_div, ← add_div,
    ← zero_sub (A i), ← hi.graph_shear _ _ _ hai.le, abs_sub_comm]
  exact div_le_div_of_nonneg_right (hlaw.solar_err ..) hl.le

omit h [DecidableEq m] in
private theorem remove
    (X Y : ∀ i, Matrix n m (W i))
    (P : Point (m ⊕ n))
    (near : Tendsto (fun i =>
      let x := c i (S.sum T) P
      dist (push (Strip.shear (Y i)) x) x) U.f (𝓝 0))
    {a : I → ℝ} {b : ℝ} (hb : 0 < b) (ha : Tendsto a U.f (𝓝 b)) :
    Tendsto (fun i =>
      (e i).J (c i (S.sum T) P) (graphTone (X i - Y i) (a i)) (w i) -
        (e i).J (c i (S.sum T) P) (graphTone (X i) (a i)) (w i)) U.f (𝓝 0) := by
  have H := near.mul (hw.norm_graph X hb ha)
  rw [zero_mul] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [he, ha.eventually (lt_mem_nhds hb)] with i hi hai
  have := hi.cone
  obtain ⟨_,_,hlaw⟩ := hi.law
  rw [Real.norm_eq_abs, ← hi.graph_shear _ _ _ hai.le]
  exact hlaw.J_lip ..

variable {M : Matrix n m ℂ} {A : ∀ i, Matrix n m (W i)}
  {D : Matrix z m ℂ} {dm : I → Matrix n m ℂ}

theorem auxiliary (hr : Reaches U L c e w S T R A M D dm)
    {a : I → ℝ} {b : ℝ} (hb : 0 < b) (ha : Tendsto a U.f (𝓝 b))
    {α : ℝ} (hp : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ q < t * (b * (r * Fintype.card n)), ∀ᶠ i in U.f,
      let F s := c i ((S.sum R).sum T) (path (α • D) M s)
      let v := graphTone (m := m ⊕ z) (flank (A i) 0) (a i)
      q < (e i).J (F t) v (w i) - (e i).J (F 0) v (w i) := by
  obtain ⟨C, dc, hc, hm, small, move⟩ := hr.correction α hp
  let B := α • D
  have p : Trajectory U L c ((S.sum R).sum T) (packed B) :=
    (((Trajectory.fixed 1 S).prod (.thermal h hw R)).shear h B).prod (.thermal h hw T)
  have g : Trajectory U L c ((S.sum R).sum T) (path B M) := p.shear h _
  let F i s := c i ((S.sum R).sum T) (path B M s)
  let C' i := -flank (-A i) (C i)
  have sg :
      Tendsto (fun i =>
        let v := graphTone (C' i) (a i)
        ((e i).J (F i (L i)) v (w i) - (e i).J (F i 0) v (w i)) / L i)
      U.f (𝓝 (b * (r * Fintype.card n))) := by
    have lend := near h he hw _
      (move _ _ g.pace p.pace (precise hc hm)) hb ha
    have h0 : Tendsto (fun i => Real.exp 0 • (M - dm i + dc i * B)) U.f (𝓝 0) := by
      have H := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h.long).smul hm
      rw [zero_smul] at H
      exact H.congr fun i => by rw [Function.comp_apply, smul_smul, ← Real.exp_add, neg_add_cancel]
    have start := near h he hw _
      (move _ _ (.fixed _) (.fixed _) (precise hc (t := fun _ => 0) h0)) hb ha
    have H := (lend.sub start).add (ha.mul (longitude h hw T))
    rw [sub_self, zero_add] at H
    apply H.congr'
    filter_upwards [he, ha.eventually (lt_mem_nhds hb)] with i hi hai
    dsimp only [F,C',B]
    simp only [packed, Shuttle.split, hi.target _ _ hai.le, neg_zero, scale_zero]
    ring

  intro q hq
  obtain ⟨b',hqb,hb'⟩ := exists_between hq
  have pre := Trajectory.lower_test h he g (hw.norm_graph C' hb ha) ht sg b' hb'
  let G i := flank (A i) 0 (z := z)
  have hc' (i) : G i - flank 0 (C i) = C' i := by
    ext u (v|v) <;> simp [G,C',flank]
  have rm (s) := remove (w := w) he hw G _ (path B M s) (small _) hb ha
  simp_rw [hc'] at rm
  have H := (rm t).sub (rm 0)
  rw [sub_self] at H
  filter_upwards [pre,H.eventually (gt_mem_nhds (sub_pos.mpr hqb))] with i hi hj
  dsimp only
  linear_combination hi + hj

end OAI.NumberTheory.Langlands.BlochKato.Cal.Parallel
