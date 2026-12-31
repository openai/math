module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Augment
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Comparing cell HN distances and full HN distance
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Axial

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

lemma pair_const (x : Score2 L) (t : ℝ) :
    pairing x (.constant t) = x.mean * t := by
  rw [x.pairing_eq]
  exact x.pair_constant t

lemma shift_zero (t : ℝ) : (0 : Score2 L).addConst t = .constant t := by
  apply Score2.toScore_injective
  simp [Score.addConst_eq_add]

variable [Degree.GridAPI.{0}]
variable {D : Degree L}

lemma mem (h : D.hn.L2) (t : ℝ) : Score2.constant t ∈ D.potential.dom := by
  rw [← shift_zero, (D.pf h).addConst_mem]
  exact D.zero_mem_dom

lemma val (h : D.hn.L2) (t : ℝ) :
    D.potential (.constant t) = t * D.total := by
  rw [← shift_zero, (D.pf h).addConst_val D.zero_mem_dom, D.potential_zero, zero_add]

lemma mean (h : D.hn.L2) : D.hn2.mean = D.total := by
  have g (t) := (D.pf h).major (mem h t)
  simp only [val h, ← Score2.pairing_eq, pair_const] at g
  linarith only [g 1, g (-1)]

variable [Degree.EnergyAPI.{0}]

omit [Degree.GridAPI] in
lemma norm_sq (h : D.hn.L2) : dist D.hn2 0 ^ 2 = D.energy.toReal := by
  rw [← pairing_self, Score2.pairing_eq, D.hn2_eq h, D.ef.energy_eq_pair h]

omit [Degree.GridAPI] [Degree.EnergyAPI] in
lemma const_sq (t : ℝ) : dist (Score2.constant (L := L) t) 0 ^ 2 = rk (⊤:L) * (t*t) := by
  rw [← pairing_self, pair_const]
  change (Score.constant (L := L) t).mean * t = _
  rw [Score.mean_constant]
  ring

lemma dist_le {n} (C : FlagChain L n) (hc : ∀ i, D.Regular (C.cut i))
    {s} (hs : Antitone s) :
    dist D.hn2 (C.point s) ^ 2 ≤
      ∑ i, dist (D.slice' (C.le i)).hn2 (.constant (s i)) ^ 2 := by
  have h := (hc 0).hn_l2
  have fin := fun i => (hc i).finite
  rw [dist_sq_eq, norm_sq h, Score2.pairing_eq]
  apply le_trans (sub_le_sub
    (add_le_add (ENNReal.toReal_mono ((D.ef.grid_finite C).mpr hc).ne
      (D.energy_le_gridEnergy C)) le_rfl)
    (mul_le_mul_of_nonneg_left
      ((D.pf h).major ((D.gf h C).point_mem fin hs)) (by norm_num)))
  rw [(D.gf h C).point_val fin hs, ← pairing_self, Score2.pairing_eq,
    C.pair_point hs hs, Degree.gridEnergy, ENNReal.toReal_sum]
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (D.slice' (C.le i)).hn.L2 := (hc _).hn_slice (hc _) (C.le i)
    rw [dist_sq_eq, pair_const, norm_sq hi, mean hi, const_sq,
      D.sliceEnergy_eq (C.le i) (fin _) (fin _), mul_comm (s i) (Degree.total _)]
    exact le_rfl
  · exact fun i _ => ((hc _).sliceEnergy_lt (hc _) _).ne
