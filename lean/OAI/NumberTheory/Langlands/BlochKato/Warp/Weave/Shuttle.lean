module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Probe
public import OAI.NumberTheory.Langlands.BlochKato.Warp.Lock
public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Order
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.BlochKato.Crossover.Force
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Pricing the sum along a reading

Given a `Probe`, and an independent-pair witness for the two chains on a
lattice, probe costs of the form (left prices) + (right prices). Read
pixels in the induced order. The mirror test locks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open Crossover

variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {n m p : ℕ}

/-- Setup for one degree on two grids. Fix an independent pair
(as in `Gesture`): the legs fix respective grids, do not change the degree.
Assume the probe bound. The product loom grid (product-order reading)
is now available to analyze. -/
structure Weave (D : Degree M) (P : IndepPair M M M)
    (A : FlagChain M n) (B : FlagChain M m) : Prop where
  one : rk (⊤ : M) = 1
  probe : Probe D A B
  left (i) : P.left (A.cut i) = A.cut i
  right (j) : P.right (B.cut j) = B.cut j
  zero : D.total = 0
  sq : D.hn.L2
  finL (i) : D (A.cut i) ≠ ⊥
  finR (j) : D (B.cut j) ≠ ⊥
  dl (x) : D (P.left x) = D x
  dr (x) : D (P.right x) = D x

namespace Weave

variable {D : Degree M} {P : IndepPair M M M}
  {A : FlagChain M n} {B : FlagChain M m} {s : Fin n → ℝ} {t : Fin m → ℝ}
  (w : Weave D P A B) {r : Reading n m p}

local notation "C" => r.loom P A B
local notation "T" => (fun k => IndepPair.tensor (r.tooth P A B k)
  (Crossover.slope D A (r.i k)) (Crossover.slope D B (r.j k)))

include w

private theorem loom (hs : StrictAnti s) (ht : StrictAnti t) (hc : Antitone (r.cost s t)) :
    (C).point (r.cost s t) = A.point s + B.point t := by
  apply Score2.toScore_injective
  rw [loom_point _ _ hs ht hc, IndepPair.tensor, Score2.toScore_add]
  congr 1
  · ext; exact w.left _
  · ext; exact w.right _

private theorem pairing (hs : Antitone s) (ht : Antitone t) (hc : Antitone (r.cost s t))
    {k x} (lo : (C).lo k ≤ x) (hi : x ≤ (C).hi k) :
    (Score.ind x).pair (A.point s) + (Score.ind x).pair (B.point t) - r.cost s t k * rk x =
      ∑ j, max (r.cost s t j - r.cost s t k) 0 * (C).mass j := by
  have l j : (A.point s).slice ((C).le j) = Score.constant (s (r.i j)) := by
    apply Score.ext
    funext z
    have e : P.left ((A.point s).ge z) = (A.point s).ge z := w.left _
    rw [Score.ge_slice, ← e, r.crop_left, ← Score.ge_slice, A.slice_point hs,
      Score.ge_constant, Score.ge_constant]
    split <;> simp
  have h j : (B.point t).slice ((C).le j) = Score.constant (t (r.j j)) := by
    apply Score.ext
    funext z
    have e : P.right ((B.point t).ge z) = (B.point t).ge z := w.right _
    rw [Score.ge_slice, ← e, r.crop_right, ← Score.ge_slice, B.slice_point ht,
      Score.ge_constant, Score.ge_constant]
    split <;> simp
  rw [pair_test C l lo hi, pair_test C h lo hi,
     ← Finset.sum_add_distrib, ← charge_call C hc lo hi]
  simp only [← add_mul, Reading.cost]

private theorem test (hs : Antitone s) (ht : Antitone t) (hc : Antitone (r.cost s t))
    (h₁ : s ≤ 0) (h₂ : t ≤ 0) (k) {x}
    (lo : (C).lo k ≤ x) (hi : x ≤ (C).hi k) (hx : D x ≠ ⊥) (z) :
    D.netR z x ≤ ∑ j, residual (T j).law z (r.cost s t j - r.cost s t k) := by
  have law j : product D A B (r.e j) = (T j).law := by
    rw [product, convolve_eq]
    exact ((r.tooth P A B j).law_tensor ..).symm
  have h := (w.probe.separate hs ht h₁ h₂ hx (r.cost s t k) z).2
  rw [← r.e.sum_comp, ← r.e.sum_comp] at h
  simp only [law, Score.law_real_univ, FlagChain.rk_top_cell] at h
  exact h (w.pairing hs ht hc lo hi)

private theorem dot (s t) :
    ∑ j, r.cost s t j * (T j).mean = quote D A s + quote D B t := by
  let f i := (Crossover.slope D A i).mean
  let g j := (Crossover.slope D B j).mean
  have sf : ∑ i, f i = 0 := sum_zero w.zero w.finL
  have sg : ∑ j, g j = 0 := sum_zero w.zero w.finR
  have cost j : r.cost s t j * (T j).mean =
      (s (r.i j) * f (r.i j)) * B.mass (r.j j) + f (r.i j) * (t (r.j j) * B.mass (r.j j))
      + (s (r.i j) * A.mass (r.i j)) * g (r.j j) + A.mass (r.i j) * (t (r.j j) * g (r.j j)) := by
    rw [(r.tooth P A B j).mean_tensor (Degree.hn_l1 _) (Degree.hn_l1 _),
        FlagChain.rk_top_cell, FlagChain.rk_top_cell]
    dsimp [Reading.cost, f, g]; ring
  simp_rw [cost]
  rw [r.sum (fun i j => (s i * f i) * B.mass j + f i * (t j * B.mass j)
      + (s i * A.mass i) * g j + A.mass i * (t j * g j))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sf, sg,
    A.sum_mass, B.sum_mass, w.one, mul_one, one_mul, mul_zero, zero_mul, add_zero]
  rfl

private theorem total : D.total = ∑ j, (T j).mean := by
  have e := w.dot (r := r) (fun _ => 1) (fun _ => 0)
  simp only [Reading.cost, add_zero, quote, one_mul, zero_mul, sum_zero w.zero w.finL,
    Finset.sum_const_zero] at e
  rw [e, w.zero]

variable [Degree.GridAPI.{0}]

omit w in
private theorem super (hD : D.hn.L2) {X Y} (hx : X ∈ D.potential.dom)
    (hy : Y ∈ D.potential.dom) :
    X + Y ∈ D.potential.dom ∧ D.potential X + D.potential Y ≤ D.potential (X + Y) := by
  have h₁ : (0:ℝ) ≤ 1/2 := by norm_num
  have h₂ : (1:ℝ)/2 ≤ 1 := by norm_num
  rw [← Score2.coneAdd_eq, coneAdd, Score2.dilate_eq, (D.pf hD).dilate_mem _ zero_lt_two,
      (D.pf hD).dilate_val _ zero_le_two]
  refine ⟨D.potential.concave.1 hx hy h₁ h₂, ?_⟩
  linear_combination 2 * D.potential.concave.2 hx hy h₁ h₂

omit w in
private theorem val (hD : D.hn.L2) (fin : ∀ i, D (A.cut i) ≠ ⊥) (hs : Antitone s) :
    D.potential (A.point s) = quote D A s := by
  rw [(D.gf hD A).point_val fin hs]
  simp only [quote, Crossover.slope, Degree.mean_hn]

/-- The tensor prediction passes `Mirror`. In particular get call bounds
and mean equality on every product cell of this reading. -/
theorem lock (hr : r.Separated) : ∃ u, Mirror D C T u := by
  obtain ⟨s,t,hs,ht,h₁,h₂,hc⟩ := hr
  have h := super w.sq (((D.gf w.sq A).mem_point hs).mpr w.finL)
    (((D.gf w.sq B).mem_point ht).mpr w.finR)
  rw [← w.loom hs ht hc.antitone, val w.sq w.finL hs.antitone, val w.sq w.finR ht.antitone] at h
  have fin := ((D.gf w.sq C).mem_point hc).mp h.1
  refine ⟨_,fin,hc,?_, w.total, ?_, w.test hs.antitone ht.antitone hc.antitone h₁ h₂⟩
  · intro j; exact ((Degree.hn_l1 _).mapScore _).add ((Degree.hn_l1 _).mapScore _)
  · rw [w.dot, ← val w.sq fin hc.antitone]
    exact h.2

variable {u : Fin p → ℝ}

omit [Degree.GridAPI.{0}] in
private theorem add (mrr : Mirror D C T u)
    (s t) : quote D C (r.cost s t) = quote D A s + quote D B t := by
  refine Eq.trans ?_ (w.dot (r := r) s t)
  unfold quote
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (r.cost s t j * ·) (mrr.cell j)

variable [Degree.EnergyAPI.{0}]

omit [Degree.GridAPI.{0}] in
private theorem bound (mrr : Mirror D C T u) (a : Cash D A) (b : Cash D B) :
    D.gridEnergy C ≤ ENNReal.ofReal (energy D A + energy D B) := by
  rw [← pair_cost_sum r P a b w.one w.one]
  exact mrr.energy (fun _ => ((slope_l2 a _).mapScore _).add ((slope_l2 b _).mapScore _))

/-- With regular grids, HN **scores** agree on every product cell. -/
theorem identify (a : Cash D A) (b : Cash D B) (hr : r.Separated) :
    Cash D C ∧ ∀ k, Crossover.slope D C k = T k := by
  obtain ⟨u,mrr⟩ := w.lock hr
  have le := w.bound mrr a b
  have fin := le.trans_lt ENNReal.ofReal_lt_top
  have c : Cash D C := ⟨w.zero, (D.ef.grid_finite C).mp fin⟩
  refine ⟨c, force r P a b c w.one w.one w.dl w.dr (w.add mrr) ?_⟩
  rw [energy_eq c]
  refine ENNReal.toReal_le_of_le_ofReal ?_ le
  rw [energy_eq a, energy_eq b]
  exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem tensor (hs : StrictAnti s) (ht : StrictAnti t)
    {x y} (hx : D.potential.SlopeLe (A.point s) x) (hy : D.potential.SlopeLe (B.point t) y) :
    D.potential (A.point s + B.point t) = D.potential (A.point s) + D.potential (B.point t) ∧
      D.potential.SlopeLe (A.point s + B.point t) (Real.sqrt (x^2+y^2)) := by
  obtain ⟨a,ex⟩ := light hs w.zero w.sq hx
  obtain ⟨b,ey⟩ := light ht w.zero w.sq hy
  obtain ⟨p,r,hc,hr⟩ := order hs.antitone ht.antitone
  obtain ⟨u,mrr⟩ := w.lock hr
  rw [← w.loom hs ht hc]
  constructor
  · rw [val w.sq mrr.fin hc, val w.sq w.finL hs.antitone, val w.sq w.finR ht.antitone]
    exact w.add mrr s t
  · apply (D.sf w.sq).point_le _ hc (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact (w.bound mrr a b).trans (ENNReal.ofReal_le_ofReal (add_le_add ex ey))

end Weave

end OAI.NumberTheory.Langlands.BlochKato.Warp
