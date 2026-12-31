module

public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.PairInd
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter _root_.MeasureTheory Topology
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (D E : Degree L)

private abbrev μ := D.hn.pairLaw E.hn

def price (a b : ℝ) :=
  ∫ x, max (x.1 + a) 0 * max (x.2 + b) 0 ∂(D.hn.pairLaw E.hn)

namespace price

open Probability.Langlands

omit [CutOK L] in
lemma nonneg (a b) : 0 ≤ price D E a b :=
  integral_nonneg (fun _ => mul_nonneg (le_max_right ..) (le_max_right ..))

lemma flip (a b) : price D E a b = price E D b a := by
  let f := E.hn.realizes_fst D.hn
  let g := E.hn.realizes_snd D.hn
  rw [price,price,g.pairLaw f,E.hn.law_pairGrid,integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm ..)

private lemma marg (a b : ℝ) :
    (D.profit (-a) = ∫ x, max (x.1+a) 0 ∂(μ D E)) ∧
    (E.profit (-b) = ∫ x, max (x.2+b) 0 ∂(μ D E)) := by
  rw [D.profit_eq_callPayoff,E.profit_eq_callPayoff,(D.hn.realizes_fst E.hn).law,
    (D.hn.realizes_snd E.hn).law,D.hn.law_pairGrid,callPayoff_map (by fun_prop),
    callPayoff_map (by fun_prop)]
  simp [μ]


variable {D E} (d : D.hn.L2) (e : E.hn.L2)
include d e

omit e in
private lemma one : MemLp Prod.fst 2 (μ D E) := by
  rw [μ, ← D.hn.law_pairGrid]
  exact (D.hn.realizes_fst E.hn).memLp d

omit d in
private lemma two : MemLp Prod.snd 2 (μ D E) := by
  rw [μ, ← D.hn.law_pairGrid]
  exact (D.hn.realizes_snd E.hn).memLp e

omit e in
private lemma c1 (a) : MemLp (fun x => max (x.1+a) 0) 2 (μ D E) :=
  ((one d).add (memLp_const _)).sup (memLp_const _)

omit d in
private lemma c2 (b) : MemLp (fun x => max (x.2+b) 0) 2 (μ D E) :=
  ((two e).add (memLp_const _)).sup (memLp_const _)

private lemma ok (a b) : Integrable (fun x => max (x.1+a) 0 * max (x.2+b) 0) (μ D E) :=
  (c1 d _).integrable_mul (c2 e _)


omit d e in
private lemma vertical {z : L} {v : ℝ} (h : ↑v ≤ E z) {a} (g : z ≤ D.hn.ge (-a)) (b : ℝ) :
    v + b*rk z ≤ ∫ x in {x | -a ≤ x.1}, max (x.2+b) 0 ∂μ D E := by
  have c := EReal.coe_le_coe_iff.mp (h.trans (E.le_pair_hn z))
  rw [E.hn.pair_ind] at c
  have i := E.hn_l1.integrable_cutLaw
  calc
    _ ≤ (∫ t, t ∂(E.hn.cutLaw z)) + b*rk z := by gcongr
    _ = (∫ t, t+b ∂(E.hn.cutLaw z)) := by rw [integral_add (i _) (integrable_const _)]; simp [mul_comm b]
    _ ≤ (∫ t, max (t+b) 0 ∂(E.hn.cutLaw z)) := integral_mono
      ((i _).add (integrable_const b)) (((i _).add (integrable_const b)).sup (integrable_const _)) (fun t => le_max_left ..)
    _ ≤ (∫ t, max (t+b) 0 ∂(E.hn.cutLaw (D.hn.ge (-a)))) := integral_mono_measure
      (E.hn.cutLaw_mono g) (Eventually.of_forall fun _ => le_max_right ..)
      (((i _).add (integrable_const b)).sup (integrable_const _))
    _ = _ := by
      have u : UpperEvent {x : ℝ × ℝ | -a ≤ x.1} :=
        ⟨by measurability, fun _ _ e h => h.trans e.1⟩
      rw [← (D.hn.realizes_fst E.hn).cut_ge, (D.hn.realizes_snd E.hn).cutLaw u,
        D.hn.law_pairGrid, integral_map (by fun_prop) (by fun_prop)]

theorem secant {a b p v : ℝ} {z : L}
    (h : ↑v ≤ E z) (g : z ≤ D.hn.ge (-a)) (hp : 0 ≤ p) :
    p * (v + b*rk z) ≤ price D E (a+p) b - price D E a b := by
  refine (mul_le_mul_of_nonneg_left (vertical h g b) hp).trans ?_
  let s := {x : ℝ × ℝ | -a ≤ x.1}
  have m : MeasurableSet s := by measurability
  rw [← integral_const_mul, ← integral_indicator m, price, price,
    ← integral_sub (ok d e _ _) (ok d e _ _)]
  refine integral_mono ((((c2 e b).integrable (by norm_num)).const_mul p).indicator m)
    ((ok d e _ _).sub (ok d e _ _)) (fun x => ?_)
  dsimp
  rw [← sub_mul]
  by_cases w : x ∈ s
  · rw [Set.indicator_of_mem w]
    refine mul_le_mul_of_nonneg_right ?_ (le_max_right ..)
    have : -a ≤ x.1 := w
    rw [max_eq_left (show 0 ≤ x.1 + (a+p) by linarith),
      max_eq_left (show 0 ≤ x.1 + a by linarith)]
    linarith
  · rw [Set.indicator_of_notMem w]
    exact mul_nonneg (sub_nonneg.mpr (by gcongr; exact le_add_of_nonneg_right hp)) (le_max_right ..)

lemma cont (b : ℝ) : Continuous (fun a => price D E a b) := by
  rw [continuous_iff_continuousAt]
  intro a
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => (ok d e _ _).aestronglyMeasurable)
    ?_ (ok d e (a+1) b) (Eventually.of_forall (fun _ => Continuous.tendsto (by fun_prop) _))
  filter_upwards [ge_mem_nhds (show a < a+1 by linarith)] with t ht
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right ..) (le_max_right ..))]
  exact mul_le_mul_of_nonneg_right (by gcongr) (le_max_right ..)

private lemma reform (a b) :
    price D E a b - (b * D.profit (-a) + a * E.profit (-b) - rk (⊤ : L)*a*b) =
    ∫ x, (max (x.1+a) 0 - a) * (max (x.2+b) 0 - b) ∂μ D E := by
  obtain ⟨u,v⟩ := marg D E a b
  have m : rk (⊤ : L)*a*b = ∫ _, a*b ∂μ D E := by simp [μ,mul_assoc]
  have y := (((c1 (E := E) d a).integrable (by norm_num)).const_mul b)
  have z := (((c2 (D := D) e b).integrable (by norm_num)).const_mul a)
  erw [u,v,m, ← integral_const_mul, ← integral_const_mul, ← integral_add y z,
    ← integral_sub (y.add z) (integrable_const _),price,
    ← integral_sub (ok d e _ _) ((y.add z).sub (integrable_const _))]
  exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp; ring)

omit d e in
private lemma clip {a : ℝ} (p : 0 ≤ a) (t : ℝ) : ‖max (t+a) 0 - a‖ ≤ ‖t‖ := by
  simp only [Real.norm_eq_abs]
  rcases le_total 0 (t+a) with h|h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h,zero_sub,abs_neg,abs_of_nonneg p]
    linarith only [h, neg_le_abs t]

theorem limit :
    Tendsto (fun p : ℝ × ℝ => price D E p.1 p.2 -
      (p.2 * D.profit (-p.1) + p.1 * E.profit (-p.2) - rk (⊤ : L)*p.1*p.2)) atTop
        (𝓝 (D.hn.pair E.hn)) := by
  simp only [reform d e]
  change Tendsto _ _ (𝓝 (∫ x, x.1 * x.2 ∂μ D E))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => by fun_prop) ?_
    (((one d).integrable_mul (two e)).norm) ?_
  · filter_upwards [eventually_ge_atTop (0,0)] with p h
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,norm_mul]
    exact mul_le_mul (clip h.1 _) (clip h.2 _) (norm_nonneg _) (norm_nonneg _)
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-x.1,-x.2)] with p h
    rw [max_eq_left (neg_le_iff_add_nonneg'.mp h.1),
      max_eq_left (neg_le_iff_add_nonneg'.mp h.2)]
    simp

end price
end OAI.NumberTheory.Langlands.BlochKato.Joint
