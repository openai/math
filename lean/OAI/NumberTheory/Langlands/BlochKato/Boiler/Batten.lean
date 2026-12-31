module

public import OAI.NumberTheory.Langlands.GridAPI

import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Tie a midpoint and uncross

At a regular flat midpoint, uncrossing the two endpoint scores
anywhere preserves the midpoint **and** regularity: the latter is
because the midpoint slope bound is inherited at both endpoints.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open _root_.MeasureTheory _root_.Filter

universe u

@[expose]
def half {X : Type*} [Dist X] (x y : X) := interp x y (1/2)

private theorem pair_bound {X : Type*} [PseudoMetricSpace X] [CAT0 X]
    (f : Concave X) {x y b}
    (hx : x ∈ f.dom) (hy : y ∈ f.dom)
    (he : f x + f y = 2 * f (half x y))
    (hm : f.SlopeLe (half x y) b) :
    f.SlopeLe x b := by
  unfold half at *
  refine ⟨hx, hm.nonneg, fun z hz => ?_⟩
  have lo : (0:ℝ) ≤ 1/2 := by norm_num
  have hi : (1:ℝ) / 2 ≤ 1 := by norm_num
  have d := dist_interp_interp_le x y z y lo hi
  rw [dist_self] at d
  have e := (hm.le (f.concave.1 hz hy lo hi)).trans
    (mul_le_mul_of_nonneg_left d hm.nonneg)
  linarith only [e, he, f.concave.2 hz hy lo hi]

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]

theorem half_eq (x y : Score2 L) : half x y = (x+y).scale (1/2) := by

  rw [half, x.interp_eq y (by norm_num) (by norm_num),
    show (1:ℝ) - 1/2 = 1/2 by norm_num]
  apply Score2.toScore_injective
  rw [Score2.toScore_add, Score2.toScore_scale, Score2.toScore_scale,
    ← Score.add_scale]
  rfl

@[expose] section

def low (x y : Score2 L) (t : ℝ) := x ⊓ y.addConst t
def high (x y : Score2 L) (t : ℝ) := y ⊔ x.addConst (-t)

structure Tied (D : Degree L) (x y : Score2 L) (b : ℝ) : Prop where
  left : x ∈ D.potential.dom
  right : y ∈ D.potential.dom
  iden : D.potential x + D.potential y = 2 * D.potential (half x y)
  center : D.potential.SlopeLe (half x y) b

end

theorem half_symm (x y : Score2 L) : half x y = half y x := by
  rw [half_eq, half_eq, add_comm]

theorem high_addConst (x y : Score2 L) (t : ℝ) :
    (high x y t).addConst t = y.addConst t ⊔ x := by
  apply Score2.toScore_injective
  ext z
  simp [high, Score.ge_addConst]

theorem half_step (x y : Score2 L) (t : ℝ) :
    half (low x y t) (high x y t) = half x y := by
  rw [half_eq, half_eq]
  have rx := x.realizes_fst y
  have ry := x.realizes_snd y
  congr 1
  apply Score2.toScore_injective
  exact ((rx.inf (ry.addConst _)).add (ry.sup (rx.addConst _))).eq_of
    (rx.add ry) (by rintro ⟨a,b⟩; dsimp; grind)


variable {D : Degree L} {x y : Score2 L} {b : ℝ}

lemma Tied.symm (h : Tied D x y b) : Tied D y x b :=
  ⟨h.right, h.left, by rw [half_symm, add_comm, h.iden], by rw [half_symm]; exact h.center⟩

lemma Tied.slope (h : Tied D x y b) : D.potential.SlopeLe x b :=
  pair_bound _ h.left h.right h.iden h.center

lemma neutral_l2 (d : D.Neutral) : D.hn.L2 := by
  rw [d.hn_eq_zero]
  exact (0 : Score2 L).2

private lemma lov_add (d : D.Neutral) (x : Score2 L) (t : ℝ) :
    D.lovasz (x.addConst t) = D.lovasz x := by
  have e : D.total = 0 := by simp [Degree.total, d.2]
  simpa [e] using D.lovasz_addConst (d.admissible x) t

variable [Degree.GridAPI.{u}]

lemma Tied.step (h : Tied D x y b) (d : D.Neutral) (t : ℝ) :
    Tied D (low x y t) (high x y t) b := by
  have pf := D.pf (neutral_l2 d)
  have e := d.supermodular_lovasz x (y.addConst t)
  rw [lov_add d, pf.lovasz_eq h.left, pf.lovasz_eq h.right, ← EReal.coe_add, add_comm (D.lovasz _)]
    at e
  have le : ↑(D.potential x + D.potential y) ≤
      D.lovasz (low x y t) + D.lovasz (high x y t) := by
    rw [← lov_add d (high ..) t, high_addConst, sup_comm]
    exact e
  have l : low x y t ∈ D.potential.dom := by
    rw [pf.mem_dom]
    intro he
    rw [he, EReal.bot_add] at le
    exact (EReal.bot_lt_coe _).not_ge le
  have r : high x y t ∈ D.potential.dom := by
    rw [pf.mem_dom]
    intro he
    rw [he, EReal.add_bot] at le
    exact (EReal.bot_lt_coe _).not_ge le
  refine ⟨l, r, le_antisymm ?_ ?_, by rw [half_step]; exact h.center⟩
  · unfold half
    linarith only [D.potential.concave.2 l r (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  · rw [pf.lovasz_eq l, pf.lovasz_eq r, ← EReal.coe_add, h.iden, EReal.coe_le_coe_iff] at le
    rwa [half_step]

omit [Degree.GridAPI.{u}] in
private lemma ae_eq_aux {f g : ℝ → EReal} (hf : AEMeasurable f volume)
    (le : f ≤ g) (non : ∀ z, g z ≤ 0) (fin : eIntegral volume f ≠ ⊥)
    (eq : eIntegral volume f = eIntegral volume g) :
    f =ᵐ[volume] g := by
  have nf z := (le z).trans (non z)
  rw [eIntegral_nonpos_eq (.of_forall nf)] at fin eq
  rw [eIntegral_nonpos_eq (.of_forall non)] at eq
  have eq' := EReal.coe_ennreal_injective (neg_injective eq)
  have e : (fun z => (-g z).toENNReal) =ᵐ[volume] fun z => (-f z).toENNReal := by
    refine ae_eq_of_ae_le_of_lintegral_le
      (.of_forall fun z => ?_) ?_ hf.neg.ereal_toENNReal eq'.le
    · exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (le z))
    · intro c
      rw [eq', c] at fin
      simp at fin
  filter_upwards [e] with z ez
  apply neg_injective
  rw [← EReal.coe_toENNReal (EReal.neg_nonneg.mpr (nf z)),
    ← EReal.coe_toENNReal (EReal.neg_nonneg.mpr (non z)), ez]

omit [Degree.GridAPI.{u}] [CutOK L] in
private lemma int_two (d : D.Neutral) (x y : Score2 L) :
    eIntegral volume (fun z => D (x.ge z) + D (y.ge z)) = D.lovasz x + D.lovasz y := by
  unfold Degree.lovasz
  rw [← eIntegral_add (d.admissible x) (d.admissible y)]
  simp_rw [d.layer_eq]

lemma Tied.ae (h : Tied D x y b) (d : D.Neutral) (t : ℝ) :
    ∀ᵐ z, D (x.ge z) + D ((y.addConst t).ge z) =
      D (x.ge z ⊔ (y.addConst t).ge z) + D (x.ge z ⊓ (y.addConst t).ge z) := by
  suffices (fun z => D (x.ge z) + D ((y.addConst t).ge z)) =ᵐ[volume]
      (fun z => D (((high x y t).addConst t).ge z) + D ((low x y t).ge z)) by
    filter_upwards [this] with z ez
    rw [ez, high_addConst, sup_comm (y.addConst t)]
    simp [low]
  have pf := D.pf (neutral_l2 d)
  apply ae_eq_aux
  · simp_rw [← d.layer_eq]
    exact ((D.measurable_layer _).add (D.measurable_layer _)).aemeasurable
  · intro z
    dsimp only
    rw [high_addConst, sup_comm (y.addConst t)]
    simpa [low] using D.supermod (x.ge z) ((y.addConst t).ge z)
  · exact fun _ => add_nonpos (d.1 _) (d.1 _)
  · rw [int_two d, lov_add d, pf.lovasz_eq h.left, pf.lovasz_eq h.right, ← EReal.coe_add]
    simp
  · have q := (h.step d t).symm
    rw [int_two d, int_two d, lov_add d, lov_add d, pf.lovasz_eq h.left,
      pf.lovasz_eq h.right, pf.lovasz_eq q.left, pf.lovasz_eq q.right, ← EReal.coe_add,
      ← EReal.coe_add, h.iden, q.iden, half_symm (high ..), half_step]

end OAI.NumberTheory.Langlands.BlochKato.Boiler
