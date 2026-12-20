module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Measure
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Score

/-! # Simplex moments on the tape -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

private lemma gap_score {X Ω : Type*} [Flags X] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : EventChart (Obj X) μ}
    {z : Ω → ℝ} {f : X} (h : C.Score z f) {u : ℝ} (hu : 0 ≤ u) :
    gap f (anchor u) = C.scale * ∫ r, max (z r - u) 0 ∂μ := by
  have pos : C.Score (fun r => max (z r - u) 0) (shift f (-u) ⊔ 0) := by
    refine ⟨h.lo_bot, .of_forall (fun _ => le_max_right ..), ?_, le_sup_right, ?_⟩
    · obtain ⟨b,hb⟩ := h.bounded
      exact ⟨max (b-u) 0, hb.mono fun _ he => max_le_max (sub_le_sub he le_rfl) le_rfl⟩
    · intro t ht
      rw [cut_sup, cut_zero, ite_eq_right ht.not_ge, sup_bot_eq, cut_shift, sub_neg_eq_add]
      simpa [le_max_iff, ht.not_ge, le_sub_iff_add_le] using
        h.has_cut (add_pos_of_pos_of_nonneg ht hu)
  rw [← pos.len_eq, ← gap_shift f _ (-u), shift_anchor, add_neg_cancel, anchor_zero,
    gap_eq_sup, len_zero, sub_zero]

variable {E : Curve} {g : ℕ}

namespace Sim
variable (f : Sim E g)

def coeff : Axis g → ℝ := Fin.cons 1 f.c

def prob (W : ℝ) : ℝ := f.box.mass / (W * f.color.degree)

lemma score_nonneg (R : ℝ) (r : Age (Fin g)) : 0 ≤ f.score R r :=
  Set.indicator_nonneg (fun _ _ => Age.normScore_nonneg ..) _

lemma score_pos {R : ℝ} {r : Age (Fin g)} (pos : 0 < f.score R r) :
    r ∈ Age.rectangle f.box (fun _ => R) := by
  by_contra h
  simp [Sim.score, h] at pos

private lemma integral_power {R : ℝ} (hR : 0 < R) (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ r, max (f.score R r - u) 0 ^ d ∂Age.law f.box (fun _ => R)) =
      f.box.mass * Cube.moment d Finset.univ f.coeff u := by
  let F (x : Axis g → ℝ) := Cube.score Finset.univ f.coeff u x ^ d
  refine Eq.trans ?_ (Age.integral_unitCoords f.box (fun _ => hR)
    (show Measurable F by unfold F Cube.score; fun_prop))
  refine integral_congr_ae ?_
  filter_upwards [Age.ae_rectangle f.box (fun _ : Fin g => R)] with r hr
  simp only [score, Set.indicator_of_mem hr, Age.normScore, Cube.score,
    Age.unitCoords, coeff, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
  rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr hu),
    sub_sub 1, sub_right_comm]

lemma integral_square {R : ℝ} (hR : 0 < R) (B : Box) (hle : f.box ≤ B) :
    (∫ r, f.score R r ^ 2 ∂Age.law B (fun _ => R)) =
      f.box.mass * Cube.moment 2 Finset.univ f.coeff 0 := by
  rw [← f.integral_power hR 2 le_rfl]
  simp only [sub_zero, max_eq_left (f.score_nonneg R _)]
  rw [← Age.law_restrict_rectangle hle]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro r hr
  simp [score, hr]

end Sim

namespace Stage.Basic
variable {s : Stage E g} (h : s.Basic) {f : Sim E g}
include h

lemma own_box (hf : f.Valid s.W s.k) :
    ∃ U D, ChartSpec s.S U s.R s.W s.k f.box f.color f.P f.P D ∧
      D.Score (f.score s.R) (s.S.sim f) := by
  obtain ⟨U,hu⟩ := h.charts
  obtain ⟨D,hd⟩ := hu.chart _ hf.mass hf.pos _ hf.depth _ _ hf.rational hf.rational
  exact ⟨_,_, hd, hd.score f hf rfl le_rfl (fun _ _ => rfl)⟩

lemma sim_gap (hf : f.Valid s.W s.k) {u : ℝ} (hu : 0 ≤ u) :
    gap (s.S.sim f) (anchor u) = f.prob s.W * Cube.moment 1 Finset.univ f.coeff u := by
  obtain ⟨U,D,hd,score⟩ := h.own_box hf
  rw [gap_score score hu, hd.scale, Sim.prob, div_eq_inv_mul, mul_assoc,
    ← f.integral_power h.Rp 1 hu]
  simp only [pow_one]

lemma sim_len (hf : f.Valid s.W s.k) :
    len (s.S.sim f) = f.prob s.W * Cube.moment 1 Finset.univ f.coeff 0 := by
  rw [← h.sim_gap hf le_rfl, gap_of_ge (h.prices.sim_cap f hf).1, anchor_zero, len_zero, sub_zero]

lemma sim_size_sq (hf : f.Valid s.W s.k) :
    size (s.S.sim f)^2 = f.prob s.W * Cube.moment 2 Finset.univ f.coeff 0 := by
  obtain ⟨U,D,hd,score⟩ := h.own_box hf
  rw [score.size_sq, hd.scale, Sim.prob, div_eq_inv_mul, mul_assoc, f.integral_square h.Rp _ le_rfl]

end Stage.Basic

lemma rect_mono {A B : Box} (h : A ≤ B) (w : Fin g → ℝ) :
    Age.rectangle A w ⊆ Age.rectangle B w := by
  intro r hr
  exact ⟨Set.Ioc_subset_Ioc h.1.1 h.1.2 hr.1, Set.Ioc_subset_Ioc le_rfl h.2 hr.2.1, hr.2.2⟩

lemma Sim.score_mono {a f : Sim E g} (box : a.box ≤ f.box) (coeff : f.c ≤ a.c)
    {R : ℝ} (r : Age (Fin g)) : a.score R r ≤ f.score R r := by
  rcases le_or_gt (a.score R r) 0 with z | pos
  · exact z.trans (f.score_nonneg ..)
  have hr := a.score_pos pos
  rw [score, score, Set.indicator_of_mem hr, Set.indicator_of_mem (rect_mono box _ hr)]
  have ap := hr.2.1.1.trans_le hr.2.1.2
  exact max_le_max (sub_le_sub
    (sub_le_sub le_rfl (div_le_div_of_nonneg_left hr.2.1.1.le ap box.2))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (coeff i)
      (div_nonneg (hr.2.2 i).1.le ((hr.2.2 i).1.le.trans (hr.2.2 i).2)))) le_rfl

namespace Stage.Basic

variable {s : Stage E g} (h : s.Basic) {a f : Sim E g}
    (ha : a.Valid s.W s.k) (hf : f.Valid s.W s.k)
    (box : a.box ≤ f.box) (color : a.color.colors ⊆ f.color.colors)
    (labels : ∀ i, 0 < f.c i → f.P i = a.P i)
include h ha hf box color labels

private lemma compare :
    ∃ (D : EventChart s.A.L (Age.law f.box (fun _ : Fin g => s.R))) (x : s.A.X),
      D.Score (a.score s.R) (s.S.sim a) ∧ D.Score (f.score s.R) x ∧ x ≤ s.S.sim f := by
  let f' := { f with color := a.color }
  have hf' : f'.Valid s.W s.k := { hf with depth := ha.depth }
  obtain ⟨U,hu⟩ := h.charts
  obtain ⟨D,hd⟩ := hu.chart _ hf.mass hf.pos _ ha.depth _ _ ha.rational ha.rational
  exact ⟨D,_, hd.score a ha rfl box (fun _ _ => rfl), hd.score f' hf' rfl le_rfl labels,
    hu.color_mono f' hf' _ hf.depth color⟩

lemma sim_le (coeff : f.c ≤ a.c) : s.S.sim a ≤ s.S.sim f := by
  obtain ⟨_,_,sa,sf,le⟩ := h.compare ha hf box color labels
  exact (sa.le sf (.of_forall (Sim.score_mono box coeff))).trans le

lemma plateau {p : ℝ}
    (high : ∀ r, 0 < a.score s.R r → p ≤ f.score s.R r) :
    p * len (s.S.sim a) ≤ pair (s.S.sim f) (s.S.sim a) := by
  obtain ⟨D,x,sa,sf,le⟩ := h.compare ha hf box color labels
  refine le_trans ?_ (pair_mono_left le sa.nonneg)
  rw [sa.len_eq, sf.pair_eq sa, mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono (sa.integrable.const_mul _)
    (sf.integrable_mul sa) ?_) D.scale_nonneg
  intro r
  rcases (a.score_nonneg s.R r).eq_or_lt with e | p
  · simp [← e]
  exact mul_le_mul_of_nonneg_right (high r p) p.le

end Stage.Basic
end OAI.NumberTheory.BSD.RADCOM.Find
