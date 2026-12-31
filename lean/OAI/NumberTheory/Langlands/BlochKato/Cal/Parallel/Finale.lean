module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Parallel.Auxiliary

import OAI.Probability.Langlands.CovarianceReindexing
import OAI.Probability.Langlands.Cov.LDL
import OAI.NumberTheory.Langlands.BlochKato.Cal.Docking
import OAI.NumberTheory.Langlands.BlochKato.Cal.Thermal
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Ringing on the original plane

Let the auxiliary amplitude go to zero; discard the auxiliary coordinates
and apply Cauchy–Schwarz.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Parallel

open Probability.Langlands

open _root_.Matrix EN Lab Cov Filter
open scoped Topology Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {m z n : Type} [Fintype m] [Fintype z] [Fintype n]
  [DecidableEq m] [DecidableEq z] [DecidableEq n]

private def σ : ((m ⊕ z) ⊕ n) ≃ z ⊕ (m ⊕ n) :=
  (Equiv.sumCongr (.sumComm ..) (.refl _)).trans (.sumAssoc ..)

private theorem front (M : Matrix n m ℂ) :
    Frame.reindex σ (lower (flank M 0)) = (1 : Frame z).prod (lower M) := by
  apply Units.ext
  -- need align source-sum block identity
  have e : (1 : Matrix (m ⊕ z) (m ⊕ z) ℂ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [Frame.val_reindex, coe_lower, e]
  ext (i|i) (j|j)
  · rfl
  · cases j <;> rfl
  · cases i <;> rfl
  · cases i <;> cases j <;> rfl

private theorem split (M : Matrix n m ℂ) (t : ℝ) :
    (path 0 M t).reindex σ = (Cov.scale (-t) (1 : Point z)).prod (bridge M t) := by
  have sw (a : Point m) (b : Point z) (c : Point n) :
      ((a.prod b).prod c).reindex σ = b.prod (a.prod c) := by
    apply Point.ext
    ext (i|(i|i)) (j|(j|j)) <;> rfl
  unfold path packed bridge
  rw [lower_zero, one_smul, Point.reindex_smul, front, sw, prod_smul_prod, one_smul]

variable {κ : Type} {E : κ → Type}

section

variable {W : Type} [CommRing W] [Finite W]

private def strip :
    Gate (Strip W ((m ⊕ z) ⊕ n)) ((Strip W z).prod (Strip W (m ⊕ n))) :=
  (Strip.reindex _ σ).trans (Strip.sew ..).symm

omit [DecidableEq m] [DecidableEq z] in
private theorem read (A : Matrix n m W) (x : (m ⊕ z) ⊕ n → W) :
    graph (flank A 0) *ᵥ x = graph A *ᵥ (strip x).2 := by
  change graph (fromCols A 0) *ᵥ x = _
  simp only [graph, fromCols_mulVec, neg_mulVec, zero_mulVec, add_zero, one_mulVec]
  rfl

private theorem clean {X : Geo finiteKit} {Ω : Type} {e : Eye X Ω}
    (he : Resolves e) (w : Ω)
    (c : Shuttle E W X) (S : Stack E m) (R : Stack E z) (T : Stack E n)
    (A : Matrix n m W) (M : Matrix n m ℂ) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    e.J (c ((S.sum R).sum T) (path 0 M t)) (graphTone (flank A 0) a) w =
      e.J (c (S.sum T) (bridge M t)) (graphTone A a) w := by
  have hs : ((S.sum R).sum T).reindex σ = R.sum (S.sum T) := by
    rw [σ, Stack.reindex_trans, Stack.mapSplit, Stack.mapComm, Stack.reindex_refl, Stack.mapAssoc]
  have hv : graphTone (flank A 0 (z := z)) a =
      Tone.pull strip ((0 : Tone (Strip W z)).product (graphTone A a)) :=
    heat_blend (L := Strip W ((m ⊕ z) ⊕ n)) (X := Strip W z) (Y := Strip W (m ⊕ n))
      Port.std strip.toEquiv Port.std ha (read A)
  have ht := graphTone_good X A ha
  rw [hv, he.pull _ (Tone.good_zero.product ht), strip, push_trans, ← c.reindex,
    hs, split, c.split, push_symm_push, he.left_pad _ _ ht]

end

variable {I : Type} {U : UFrame I} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}
  {c : Tapestry E W X} {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
  {L : I → ℝ} (h : Wings U L c e w)
  (he : ∀ᶠ i in U.f, Resolves (e i))
  {r : ℝ} (hw : Weighs U.f r c)
  {S : Stack E m} {R : Stack E z} {T : Stack E n}
  {M : Matrix n m ℂ} {A : ∀ i, Matrix n m (W i)}
  {D : Matrix z m ℂ} {dm : I → Matrix n m ℂ}

include h he hw

theorem ringsAt (hr : Reaches U L c e w S T R A M D dm) :
    RingsAt U.f r c e w S T A M := by
  intro t ht a b hb ha
  let j i s := (e i).J (c i (S.sum T) (bridge M s)) (graphTone (A i) (a i)) (w i)
  let d := t * (b * (r * Fintype.card n))
  rw [mul_assoc t b]
  change Tendsto (fun i => j i t - j i 0) _ (𝓝 d)
  apply tendsto_order.2
  constructor
  · intro q hq
    obtain ⟨q',hqq,hq'⟩ := exists_between hq
    let B (α : ℝ) s := path (α • D) M s
    let err (α s : ℝ) := √r * dist (path 0 M s) (B α s) * (b * √(r * Fintype.card n))
    obtain ⟨α,hα,hsmall⟩ : ∃ α > 0, err α t + err α 0 < q' - q := by
      have hc (s) : Continuous (fun α => err α s) := by
        unfold err B path packed bridge
        fun_prop
      have H := ((hc t).add (hc 0)).tendsto 0
      have H' : ∀ᶠ α in 𝓝 (0 : ℝ), err α t + err α 0 < q' - q :=
        H.eventually (gt_mem_nhds (by simp [err, B, hqq]))
      exact ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi 0)).and
        (H'.filter_mono nhdsWithin_le_nhds)).exists
    let v i := graphTone (flank (A i) 0 (z := z)) (a i)
    let Δ s i :=
      dist (c i ((S.sum R).sum T) (path 0 M s)) (c i ((S.sum R).sum T) (B α s)) *
        dist ((v i).state (X i)) 0
    have hΔ s : Tendsto (Δ s) U.f (𝓝 (err α s)) :=
      (hw.metric _ _ _).mul (hw.norm_graph _ hb ha)
    filter_upwards [auxiliary h he hw hr hb ha hα ht q' hq',
      ((hΔ t).add (hΔ 0)).eventually (gt_mem_nhds hsmall),
      he, ha.eventually (lt_mem_nhds hb)] with i hi hd he hai
    have := he.cone
    obtain ⟨_,_,hl⟩ := he.law
    have near s :
        |j i s - (e i).J (c i ((S.sum R).sum T) (B α s)) (v i) (w i)| ≤ Δ s i := by
      unfold j
      rw [← clean he _ _ _ R _ _ _ _ hai.le]
      exact hl.J_lip ..
    linear_combination hi + hd + (abs_le.mp (near t)).1 + (abs_le.mp (near 0)).2
  · intro q hq
    have H := (hw.metric (S.sum T) (bridge M t) (bridge M 0)).mul (hw.norm_graph A hb ha)
    have sq : √r * dist (bridge M t) (bridge M 0) = t * √(r * Fintype.card n) := by
      have hd := Point.dist_nonneg (bridge M t) (bridge M 0)
      have hr := hw.pos
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      unfold bridge
      rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by positivity),
        neg_zero, scale_zero, Point.dist_comm, Cov.dist_smul, dist_prod_sq, dist_scale_sq]
      simp
      ring
    rw [sq, mul_mul_mul_comm, Real.mul_self_sqrt (mul_nonneg hw.pos.le (by positivity)), mul_assoc] at H
    filter_upwards [H.eventually (gt_mem_nhds hq), he] with i hi he
    have := he.cone
    obtain ⟨_,_,hl⟩ := he.law
    exact lt_of_le_of_lt ((le_abs_self _).trans (hl.J_lip ..)) hi

end OAI.NumberTheory.Langlands.BlochKato.Cal.Parallel
