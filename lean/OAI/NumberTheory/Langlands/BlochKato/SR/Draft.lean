module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Inflate
public import OAI.Probability.Langlands.Cov.Hot
public import OAI.Probability.Langlands.Cov.ResponseAPI
import OAI.Probability.Langlands.Cov.HotOrder
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

import OAI.Probability.Langlands.Cov.Monotone

/-!
# From diagonal incidence to a draft, SR §29

Let the hot Busemann function extended to an equal-sized passive stack
face a cold column test (one bound on one ray). This suffices: by
reciprocity and a matrix lever, we get the isotropic bound needed for
full covariance activation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c : Rack E}

variable {ι : Type} [Fintype ι]

namespace Grove

def breeze (G : Grove E) (a : Rack E) (B : Matrix a.ι ι ℂ) (x Q t) :=
  G.ins (.start a) x (Cov.cold Q B t)

def column (G : Grove E) (a : Rack E) (B : Matrix a.ι ι ℂ) :=
  titsEnd (G.breeze a B (G.o _) 1)

namespace Law

lemma breeze_ruler (h : G.Law) (B : Matrix a.ι ι ℂ) (x Q) :
    Ruler (G.breeze a B x Q) (B.rank/G.n) := by
  intro s t; rw [breeze,breeze,h.chart,dist_self,Cov.dist_cold_sq]; ring

lemma column_speed (h : G.Law) (B : Matrix a.ι ι ℂ) :
    dist (G.column a B) 0 ^ 2 = B.rank/G.n := by
  rw [column,(h.breeze_ruler _ _ _).isLine.end_speed,h.breeze_ruler]; ring

lemma cold (h : G.Law) (B : Matrix a.ι ι ℂ) (x Q) {t} (ht : 0 ≤ t) :
    G.ins (.start a) x (Cov.cold Q B t) = (G.column a B).ray (G.ins (.start a) x Q) t := by
  let l := G.breeze a B (G.o _) 1
  let r := dist x (G.o _) ^ 2 + (dist Q 1 * √(Fintype.card a.ι))^2 / G.n
  have e : ∀ᶠ s in atTop, dist (G.breeze a B x Q s) ((titsEnd l).ray (l 0) s) ≤ √r := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [(h.breeze_ruler _ _ _).isLine.ray.titsEnd_ray hs]
    apply Real.le_sqrt_of_sq_le
    rw [breeze,breeze,h.chart]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Cov.Point.dist_nonneg ..) (Cov.cold_dist_le B Q 1 hs) _) h.n_pos.le)
  simpa only [breeze,Cov.cold_zero,column,l] using
    ((h.breeze_ruler _ _ _).isLine.ray.asymptotic_bounded (titsEnd l) _ _ e ht)

end Law
end Grove

lemma Faces.ray {X : Type} [MetricSpace X] {l : ℝ → X} {h}
    (e : Faces l h) {t} (ht : 0 ≤ t) :
    h.ray (l 0) t = l (-t) := by
  simpa using e (show -t ≤ 0 by linarith)

lemma Faces.recip {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X] {l : ℝ → X} {h}
    (e : Faces l h) (k : Tits X) {m}
    (c : ∀ t, 0 ≤ t → k.busemann (l 0) (l (-t)) ≤ t*m)
    (y : X) {t} (ht : 0 ≤ t) :
    h.busemann y (k.ray y t) ≤ t*m := by
  apply (h.busemann_ray_le k y ht).trans
  rw [pairing_comm,neg_mul,←mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ ht
  apply le_of_tendsto (k.tendsto_pairing h (l 0))
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [e.ray hs.le]
  exact (div_le_iff₀' hs).mpr (c s hs.le)

namespace Briar

def pull (p : Briar G a) (x Q) :=
  p.tip.busemann (p.L x 0) (G.ins (.start _) x Q)

namespace Lines
variable {p : Briar G a}

lemma pull_sub (x P Q) :
    p.pull x Q - p.pull x P =
      p.tip.busemann (G.ins (.start _) x P) (G.ins (.start _) x Q) := by
  rw [pull,pull,←Tits.busemann_add _ _ (G.ins (.start _) x P),add_sub_cancel_left]

lemma lip (h : p.Lines) (x) :
    Cov.Lip (dist p.tip 0 / √G.n) (p.pull x) := by
  intro P Q
  rw [pull_sub]
  apply (b_lip ..).trans_eq
  have hn := h.base.n_pos
  rw [div_mul_eq_mul_div,mul_div_assoc]
  congr 1
  apply (sq_eq_sq₀ dist_nonneg
    (div_nonneg (Cov.Point.dist_nonneg ..) (Real.sqrt_nonneg _))).mp
  rw [h.base.chart, div_pow,Real.sq_sqrt hn.le]; simp

def scan (p : Briar G a) (x Q) (t : ℝ) :=
  (dist (G.ins (.start _) x Q) (p.L x (-t)) ^ 2 - t^2 * G.mass a) / (2*t)

lemma scan_limit (h : p.Lines) (x Q) :
    Tendsto (scan p x Q) atTop (𝓝 (p.pull x Q)) := by
  apply (b_inf ..).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(h.faces x).ray ht,h.speed]; rfl

lemma extend (h : p.Lines) (j : Join a b c) (x P Q) :
    (p.tack j).pull x (j.block P Q) =
      p.pull x P + G.n⁻¹ * Cov.logVol Q := by
  apply tendsto_nhds_unique ((h.tack j).scan_limit x (j.block P Q))
  have v : Tendsto (fun t => (dist Q 1 ^ 2 / G.n / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have u := ((h.scan_limit x P).add_const (G.n⁻¹ * Cov.logVol Q)).add v
  rw [add_zero] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [scan,Briar.tack,Grove.split]
  rw [h.base.start_ins,h.base.chart,G.mass_join j,
    ballQ,←Cov.scale_one,Cov.dist_scale_sq,Cov.logVol_one,Grove.mass,Grove.mass]
  have ht' : t ≠ 0 := ht.ne'
  field_simp
  ring

lemma dummy (h : p.Lines) (x) :
    Cov.Dummy (p.pull x) G.n⁻¹ ((p.tack (.plain a a)).pull x) where
  lip := ⟨_, (h.tack _).lip x⟩
  split P Q := by rw [←Join.plain_block,h.extend]

lemma cold_test [DecidableEq ι] (h : p.Lines) (B : Matrix a.ι ι ℂ) (o)
    (c : ∀ t, 0 ≤ t →
      (G.column a B).busemann (p.L o 0) (p.L o (-t)) ≤ t * (Fintype.card ι / G.n))
    (x) :
    Cov.ColdBound (p.pull x) G.n⁻¹ B := by
  intro F H hH s hs
  rw [hH.eq_proj,←Cov.cold_frame,pull_sub,h.base.cold _ _ _ hs]
  exact ((h.faces o).recip _ c _ hs).trans_eq (by ring)

end Lines

def testCol (a : Rack E) : Matrix (a.sum a).ι a.ι ℂ :=
  Matrix.fromRows 1 1

def Tested (p : Briar G a) : Prop :=
  let l := (p.tack (.plain a a)).L (G.o _)
  ∀ t, 0 ≤ t →
    (G.column _ (testCol a)).busemann (l 0) (l (-t)) ≤ t * G.mass a

lemma Lines.draft {p : Briar G a} (h : p.Lines) (c : p.Tested) :
    p.Draft := by
  refine ⟨h, ?_⟩
  intro x P Q e
  change p.pull x Q - _ ≤ p.pull x P - _
  linear_combination (h.dummy x).order_cold ((h.tack _).cold_test (testCol a) (G.o _) c x) e

end Briar
end OAI.NumberTheory.Langlands.BlochKato.SR
