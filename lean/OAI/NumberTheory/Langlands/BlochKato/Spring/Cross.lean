module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Book.Price
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CompatDense
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Cross budget from HN rounding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open _root_.Filter Topology
open scoped NNReal ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

section
open Degree
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] {D E : Degree L}

set_option backward.isDefEq.respectTransparency.types false in
lemma round_bound (d : D.hn.L2) (e : E.hn.L2)
    {a t : ℝ} (ht : 0 < t)
    (h : ∀ {n} (C : FlagChain L n), (∀ k, D.Regular (C.cut k)) →
      (∀ k, E.Regular (C.cut k)) ∧ ∃ b : Fin n → ℝ, a ≤ ∑ i, b i ∧
        ∀ i q, t * (b i - q * (E.slice' (C.le i)).total) ≤
          (D.slice' (C.le i) + flat (-q)).energy.toReal) :
    D.hn2 ∈ E.potential.dom ∧ a ≤ E.potential D.hn2 := by
  have aux (v) (hv : v < a) : D.hn2 ∈ E.potential.dom ∧ v ≤ E.potential D.hn2 := by
    apply (E.potential.isClosed v).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε he
    have hs : 0 < t * (a-v) := mul_pos ht (sub_pos.mpr hv)
    obtain ⟨n,C,q,hq,s,w⟩ := GridAPI.samples_point D.hn2
      (lt_min he (Real.sqrt_pos_of_pos hs))
    rw [dist_comm,lt_min_iff] at w
    rw [D.hn2_eq d] at s
    have r := (D.ef.grid_finite C).mp (by
      rw [(D.gf d C).hn_grid s]; exact D.energy_lt_top.mpr d)
    obtain ⟨u,b,hb,g⟩ := h C r
    have f := fun k => (u k).finite
    refine ⟨_, ⟨(E.gf e C).point_mem f hq.antitone,?_⟩,w.1⟩
    have l : t * (a - E.potential (C.point q)) ≤ dist D.hn2 (C.point q) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (sub_le_sub hb le_rfl) ht.le).trans ?_
      rw [(E.gf e C).point_val f hq.antitone,
        ← Finset.sum_sub_distrib,Finset.mul_sum,
        ← ENNReal.toReal_ofReal (sq_nonneg _), ← (D.gf d C).hn_residual s hq.antitone,
        Degree.residual,ENNReal.toReal_sum]
      · exact Finset.sum_le_sum fun i _ => g i _
      · exact fun i _ => ((energy_lt_top _).mpr ((ef _).add_flat _
          ((r _).hn_slice (r _) (C.le i))).1).ne
    have z := l.trans_lt (Real.lt_sqrt dist_nonneg |>.mp w.2)
    exact (sub_lt_sub_iff_left _).mp ((mul_lt_mul_iff_right₀ ht).mp z) |>.le
  exact ⟨(aux _ (sub_one_lt a)).1,le_of_forall_lt_imp_le_of_dense fun b hb => (aux b hb).2⟩


end

namespace Book.Strong

variable {T : Book L} (h : T.Strong)
include h
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

lemma cross (p) :
    p.a * T.c ⊥ ⊤ ≤ T.v.potential (T.B p).hn2 := by
  refine (round_bound (h.bl p) h.vl (mul_pos (by norm_num : (0:ℝ)<4) p.hb) ?_).2
  intro n C hc
  have r k := (h.reg p _).mp (hc k)
  refine ⟨fun k => h.ver (r k), fun i => p.a * T.c (C.lo i) (C.hi i), ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.chain C r) p.ha.le
  · intro i
    exact h.center_resid (C.le i) (r _) (r _) p

private lemma earn {p q} (w : 0 < det p q) :
    p.a * (det p q * T.c ⊥ ⊤) +
      q.a * (T.B p).energy.toReal ≤
        p.a * (T.B q).potential (T.B p).hn2 := by
  let z := h.priced_hn p
  rw [← ((T.B p).pf (h.bl p)).hn_val, z.val q, z.val p]
  have g := mul_le_mul_of_nonneg_left (h.cross p) w.le
  unfold det at *
  linarith only [g]

omit h [Degree.GridAPI.{0}] in
private lemma norm {D : Degree L} (d : D.hn.L2) : dist D.hn2 0 ^ 2 = D.energy.toReal := by
  rw [← pairing_self,Score2.pairing_eq,D.hn2_eq d,D.ef.energy_eq_pair d]

lemma test {p q} (w : 0 < det p q) {X} (hx : X ∈ (T.B p).potential.dom) :
    (4 * q.a / p.a) * (det p q * T.c ⊥ ⊤ + (T.B p).potential X) ≤
      (T.B q + X.degree).energy.toReal := by
  let Y := (T.B p).hn2
  let Z := (T.B q + X.degree).hn2
  have j := (T.B q).pf (h.bl q)
  have l := j.tilt_l2 X
  have f := (h.priced_hn p).mem q
  have a := ((T.B p).pf (h.bl p)).major hx
  rw [← Score2.pairing_eq, pairing_comm] at a
  have b : (T.B q).potential Y + pairing X Y ≤ dist Z 0 * dist Y 0 := by
    rw [Score2.pairing_eq, ← j.tilt_val X f]
    refine ((Degree.pf _ l).major ?_).trans ?_
    · rwa [j.tilt_dom]
    · rw [← Score2.pairing_eq]
      exact (abs_le.mp (abs_pairing_le Z Y)).2
  have c := h.earn w
  rw [← norm (h.bl p)] at c
  have g : p.a * (det p q * T.c ⊥ ⊤ + (T.B p).potential X) ≤
      p.a * (dist Z 0 * dist Y 0) - q.a * dist Y 0 ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left a p.ha.le,
      mul_le_mul_of_nonneg_left b p.ha.le,c]
  rw [← norm l, div_mul_eq_mul_div, div_le_iff₀ p.ha,
    ← mul_le_mul_iff_right₀ p.ha]
  linarith only [mul_le_mul_of_nonneg_left g q.ha.le,
    sq_nonneg (p.a * dist Z 0 - 2 * q.a * dist Y 0)]

private lemma shift {p q} (w : 0 < det p q) {X}
    (hx : X ∈ (T.B p).potential.dom) (z : ℝ) :
    (4 * q.a / p.a) * (det p q * T.c ⊥ ⊤ + (T.B p).potential X -
      z * (T.B p).total) ≤
      (T.B q + X.degree + Degree.flat (-z)).energy.toReal := by
  have j := (T.B p).pf (h.bl p)
  have t := h.test w ((j.addConst_mem X (-z)).mpr hx)
  rwa [j.addConst_val hx,Degree.degree_addConst, ← add_assoc, neg_mul,
    ← add_assoc, ← sub_eq_add_neg] at t

lemma gain {p q} (w : 0 < det p q) {X}
    (hx : X ∈ (T.B p).potential.dom) :
    det p q * T.c ⊥ ⊤ + (T.B p).potential X ≤
      (T.B p).potential ((T.B q).potential.prox 1 X) := by
  have j := (T.B q).pf (h.bl q)
  rw [← NNReal.coe_one, j.prox zero_lt_one, one_smul]
  refine (round_bound (j.tilt_l2 X) (h.bl p)
    (div_pos (mul_pos (by norm_num : (0:ℝ)<4) q.ha) p.ha) ?_).2
  intro n C hc
  have u k := (Degree.GridAPI.regular_tilt _ (h.bl q) X _).mp (hc k)
  have r k := (h.reg q _).mp (u k)
  have e k := h.regular p (r k)
  refine ⟨e, fun i => det p q * T.c (C.lo i) (C.hi i) +
    ((T.B p).slice' (C.le i)).potential (X.slice2 (C.le i)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.chain C r) w.le)
      (((T.B p).gf (h.bl p) C).grade_le e hx)
  · intro i z
    rw [Degree.GridAPI.slice_tilt _ (C.le i) (u _).finite (u _).finite]
    exact (h.slice (C.le i) (r _) (r _)).shift w
      (((T.B p).gf (h.bl p) C).grade_mem e hx i) z

end Book.Strong

end OAI.NumberTheory.Langlands.BlochKato.Spring
