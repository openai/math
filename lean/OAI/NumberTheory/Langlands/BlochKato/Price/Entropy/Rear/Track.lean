module

import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Gems
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear.Race
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.MomentCalc
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.SeasonProof

/-!
# Putting a singular measure into an asymptotic race

Also: quantile pairing well-defined.

MS: price:arcs:optimal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}
open Quantile Moment

def pick (d : ℝ) (μ : Measure unitInterval) : ℝ → unitInterval :=
  Classical.epsilon (Quantile d μ)

lemma pick_quantile {d μ x} (hx : Quantile d μ x) : Quantile d μ (pick d μ) :=
  Classical.epsilon_spec ⟨_, hx⟩

def pairing (d : ℝ) (μ ν : Measure unitInterval) :=
  ∫ t, (pick d μ t : ℝ) * (pick d ν t : ℝ) ∂(base d)

variable {d : ℝ} {μ ν : Measure unitInterval} {x y x' y' : ℝ → unitInterval}

private lemma drop (hx : Quantile d μ x) (hy : Quantile d ν y)
    (a c b : unitInterval) (h : c ≤ a) :
    share d x y c b - share d x y a b ≤ ((a : ℝ) - c) * bill ν b := by
  rw [share, share, bill, hy.transfer (hinge_cont b), ← integral_const_mul,
    ← integral_sub (hx.integ_mul hy ..) (hx.integ_mul hy ..)]
  apply integral_mono ((hx.integ_mul hy ..).sub (hx.integ_mul hy ..)) ((hy.integ b).const_mul _)
  intro t
  change hinge c (x t) * hinge b (y t) - hinge a (x t) * hinge b (y t) ≤ _
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr ?_) (hinge_nn ..)
  have hm := le_max_left ((x t : ℝ) - a) 0
  exact max_le (by unfold hinge; linarith only [hm]) (add_nonneg (sub_nonneg.mpr h) (hinge_nn ..))

private lemma cmp (hx : Quantile d μ x) (hy : Quantile d ν y)
    (hx' : Quantile d μ x') (hy' : Quantile d ν y') :
    (∫ t, (x t : ℝ) * (y t : ℝ) ∂(base d)) ≤ ∫ t, (x' t : ℝ) * (y' t : ℝ) ∂(base d) := by
  have other (a b c) (h : c ≤ b) :
      share d x y a c - share d x y a b ≤ ((b : ℝ) - c) * bill μ a := by
    rw [share_comm d x y, share_comm d x y]
    exact drop hy hx _ _ _ h
  simpa only [share_one, share_zero, sub_zero] using hx'.cost hy' _ (drop hx hy) other

lemma pairing_eq (hx : Quantile d μ x) (hy : Quantile d ν y) :
    pairing d μ ν = ∫ t, (x t : ℝ) * (y t : ℝ) ∂(base d) :=
  le_antisymm (cmp (pick_quantile hx) (pick_quantile hy) hx hy)
    (cmp hx hy (pick_quantile hx) (pick_quantile hy))

lemma pairing_integrable (hx : Quantile d μ x) (hy : Quantile d ν y) :
    Integrable (fun t => (x t : ℝ) * (y t : ℝ)) (base d) := by
  have e (z : unitInterval) : hinge 0 z = z := by simp [hinge, z.2.1]
  simpa only [e] using hx.integ_mul hy 0 0

lemma law_pick (r : Rank C) (f : Mor X Y) : Quantile (r.dim X) (law r f) (pick (r.dim X) (law r f)) := by
  let := (season C).finite r f
  obtain ⟨_, h⟩ := exists_quantile ((season C).mass r f)
  exact pick_quantile h

lemma bill_law (r : Rank C) (f : Mor X Y) (a : unitInterval) :
    bill (law r f) a = tail r f a :=
  ((season C).hinge _ _ a.2.1).symm

lemma row_lane (r : Rank C) (f : Mor X Y)
    (F : ℝ → ℝ) (h : ∀ p, 1 < p → F p = (R r p).val f) :
    Lane (fun n => law r (powArr f n)) F (r.val f + (1 : ℝ)) where
  pos := by positivity
  bd n _ a := by
    rw [bill_law]
    refine (tail_le _ _ a.2).trans ?_
    rw [cost_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) n
  append n m _ _ a b := by
    rw [bill_law, bill_law, bill_law]
    refine ((season C).lower _ _ _ a.2.1 b.2.1).trans ?_
    exact le_of_eq (eq_of_gem (by rw [gem_mul, gem_pow, gem_pow, gem_pow, pow_add])
      (diamond_tail _ (mul_nonneg a.2.1 b.2.1)))
  low p hp := by
    have exists_a (n) : ∃ a : unitInterval,
        powerBill (law r (powArr f n)) p a = m r p (powArr f n) := by
      obtain ⟨a, ah, k⟩ := (m_greatest r (powArr f n) hp.le).1
      exact ⟨⟨a, ah⟩, by rw [powerBill, bill_law]; exact k⟩
    choose a ha using exists_a
    refine ⟨a, ?_⟩
    rw [h p hp]
    simp only [ha]
    exact Roots.lim_low (Trim.roots r f hp.le)
  high p hp := by
    rw [h p hp]
    exact Roots.lim_high (Trim.roots r f hp.le)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear
