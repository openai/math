module

import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Recover
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Capture

/-!
# No saturation gap even at cuts of infinite negative degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

open scoped NNReal RankMetric

variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}
variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

namespace Model.OneDim
variable (n : F.NullityFacts) (m : M.OneDim i)
variable {x : F.Generic} (hx : F.Thin i x)
include n m hx

/-- Proximal pinning from above. -/
private lemma pinch (a c : ℝ) (hc : c < M.ribbon i x a) {t : ℝ≥0} (ht : 0 < t) :
    ∃ z, F.ClearCut i z ∧ c ≤ (M.charge i z).toReal + a * rk z ∧
      rk z - rk (z ⊓ x) ≤ t * ((M.axis i).profit (-a) - c) := by
  let d := M.axis i
  let X := Score2.ind x
  let e := t • d + X.degree
  let k := 1 - t * a
  let z := e.hn.ge k
  have tz : F.Thin i z := by
    have pf := d.pf (M.axis_l2 i)
    have h : F.ThinScore i X.toScore := by
      intro r
      simp only [X,Score2.toScore_ind,Score.ge_ind]
      split
      · simpa using n.thin_sInf (i := i) (s := ∅) (by simp)
      · split
        · exact hx
        · simpa using n.thin_sSup (i := i) (s := ∅) (by simp)
    have v := n.prox m.clean h ht
    rw [pf.prox ht X, e.hn2_eq (((t • d).pf (pf.smul_l2 t)).tilt_l2 X)] at v
    exact v k
  have ep : e.net k z = ↑(e.profit k) := e.net_hn_ge k
  have p : 0 < (t : ℝ) := ht
  have fz : d z ≠ ⊥ := by
    intro eqn
    have nz : e z ≠ ⊥ := (e.net_ne_bot k z).mp (by rw [ep]; exact EReal.coe_ne_bot _)
    refine nz ?_
    unfold e
    rw [Degree.add_apply, Degree.smul_apply, eqn,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr p), EReal.bot_add]
  have cz : F.ClearCut i z := ⟨tz, (M.axis_finite_iff_free ..).mp fz⟩
  have calc_net (u) (f : d u ≠ ⊥) : e.net k u =
      ↑(t * ((d u).toReal + a * rk u) - (rk u - rk (u ⊓ x))) := by
    unfold e X
    rw [Degree.net,Degree.add_apply,Degree.smul_apply,Score2.toScore_ind,
      Score.degree_ind, Degree.cut_apply]
    nth_rw 1 [← EReal.coe_toReal (d.ne_top _) f]
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    dsimp [k]; ring
  obtain ⟨u,le,g,s⟩ := M.capture i hc
  have l : (↑(c - rk u * a) : EReal) ≤ d u :=
    s.trans (F.ax.charge_le_axis _ _ g.1)
  have fu : d u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) l
  rw [← EReal.coe_toReal (d.ne_top _) fu, EReal.coe_le_coe_iff] at l
  have v := e.net_le_profit k u
  rw [← ep, calc_net u fu, calc_net z fz, inf_eq_left.mpr le, sub_self, sub_zero,
    EReal.coe_le_coe_iff] at v
  replace v := (mul_le_mul_of_nonneg_left
    (show c ≤ (d u).toReal + a * rk u by linarith only [l]) p.le).trans v
  refine ⟨z, cz, ?_, ?_⟩
  · rw [cz.charge n]
    exact le_of_mul_le_mul_right
      (by nlinarith only [v, show 0 ≤ rk z - rk (z ⊓ x) from
        sub_nonneg.mpr (rk_mono inf_le_left)]) p
  · have up := d.net_le_profit (-a) z
    rw [Degree.net, ← EReal.coe_toReal (d.ne_top _) fz, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, neg_mul, sub_neg_eq_add] at up
    linarith only [v,mul_le_mul_of_nonneg_left up p.le]

private lemma ribbon_le (a) :
    M.ribbon i x a ≤ (F.len i a (F.singleRep i M.val x) ⊥).toReal := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨t,-,ht,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose z g v d using fun j => m.pinch n hx a c hc (ht j)
  have h : Tendsto (fun j => z j ⊔ x) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (show Tendsto (fun j => t j * ((M.axis i).profit (-a) - c)) _ _ by
        simpa using ((NNReal.continuous_coe.tendsto _).comp l).mul_const
          ((M.axis i).profit (-a) - c))
    rw [dist_comm, RankMetric.dist_eq_rdist, rdist_of_le le_sup_right, ← gap_eq]
    exact d j
  refine narrow_length_limit m.narrow _ h tendsto_const_nhds (fun j => ?_)
  have k := (g j).balanced n m
  have b := m.affine k a 1
  rw [max_eq_left zero_le_one, one_mul] at b
  exact ((v j).trans b).trans (ENNReal.toReal_mono
    ((M.small.mono (F.singleRep_le ..)).finite ..).ne
    ((F.len i a).mono_left (le_singleRep (m.straight_prefix k)
      inf_le_left (((F.gen_gc ..).mpr inf_le_right).trans le_sup_left))))

lemma tight :
    F.singleRep i M.val x = M.val ⊓ F.rep x := by
  let u := F.singleRep i M.val x
  let v := M.val ⊓ F.rep x
  have nar : F.Narrow i v := m.narrow.mono inf_le_left
  have le : u ≤ v := le_inf (F.singleRep_le ..) (F.singleRep_le_rep ..)
  refine le_antisymm le (F.reflect (fun w => ?_))
  apply le_bot_iff.mp
  apply (ENNReal.add_le_add_iff_left ((nar.small.mono le).finite w ⊥).ne).mp
  rw [add_comm,(F.ell w).add le bot_le]
  change _ ≤ _ + 0
  rw [add_zero,← wp_eta i w,(m.narrow.singleRep _).scale]
  refine (nar.le_band ..).trans (mul_le_mul' le_rfl ?_)
  exact (ENNReal.toReal_le_toReal (F.basic.band_finite _ _ nar.small _).ne
    ((nar.small.mono le).finite ..).ne).mp (m.ribbon_le n hx _)

end Model.OneDim

lemma single_of_thin (n : F.NullityFacts) {x} (hx : F.Thin i x) (a : F.Actual x) :
    F.Single i x :=
  ⟨_, (F.free_oneDim i).narrow.singleRep x, by
    rw [(F.free_oneDim i).tight n hx,gen_inf,F.basic.gen_model,top_inf_eq,a.eq]⟩

lemma Straight.inf_thin (n : F.NullityFacts) {u x} (h : F.Straight i u) (hx : F.Thin i x) :
    F.Straight i (u ⊓ F.rep x) := by
  obtain ⟨p,k,l⟩ := h.narrow
  have e := h.inf (k.oneDim.narrow.singleRep x)
  rwa [k.oneDim.tight n hx, ← inf_assoc, inf_eq_left.mpr l] at e

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
