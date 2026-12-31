module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Stage
import OAI.NumberTheory.Langlands.BlochKato.Joint.Units

/-!
# Supplement to S6: rescaled bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} {x y : F.Generic} {P : Page x y}

namespace Page.Stages

variable {W : Sheet (RankIcc P.le)} (e : P.Stages W) {l : ℝ≥0}
include e

private lemma degrees (p : 0 < l) (m : P.square l < ∞) :
    (W.D l (NNReal.coe_pos.mpr p)).call.Finite := by
  rw [Call.Finite,e.square p]
  exact m.ne

private lemma paid (p : 0 < l) (m : P.square l < ∞) (w) : P.hilb w < ∞ := by
  let s := w true / l
  have a := ((W.crosses (NNReal.coe_pos.mpr p) ((w false-s)/2)).finite (e.degrees p m)
    ((w false+s)/2)).lt_top
  rw [Sheet.line,e.seats] at a
  suffices w = wp false ((w false+s)/2+(w false-s)/2) ((l:ℝ)*((w false+s)/2-(w false-s)/2)) from this.symm ▸ a
  symm
  rw [show (w false+s)/2 + (w false-s)/2 = w false by ring,
    show (w false+s)/2 - (w false-s)/2 = s by ring]
  unfold s
  rw [mul_div_cancel₀ _ (NNReal.coe_pos.mpr p).ne']
  exact wp_eta false w

lemma converges (p : 0 < l) (m : P.square l < ∞) :
    ∃ c ≤ (↑((P.square l).toReal / (4*(l:ℝ))) : EReal),
      Tendsto (fun t => P.resid (wp false t (l*t))) atTop (𝓝 c) ∧
        (c ≠ ⊥ → P.mild ∧ P.chi = c) := by
  have r := NNReal.coe_pos.mpr p
  obtain ⟨c,u,v⟩ := (W.crosses r 0).converges (e.degrees p m)
  rw [Call.E,e.square p] at u
  simp [W.residual r] at v
  refine ⟨c,u,v.congr (fun t => (e.residue_of _ (e.paid p m _)).symm), ?_⟩
  intro b
  have exact_c := EReal.coe_toReal ((u.trans_lt (EReal.coe_lt_top _)).ne) b
  rw [← exact_c] at v
  have w := (EReal.tendsto_coe.mp v).comp (tendsto_id.atTop_div_const r)
  obtain ⟨s,_⟩ := W.ray_cost r (e.degrees p m) (x := c.toReal)
    (w.congr fun t => by dsimp; rw [mul_div_cancel₀ _ r.ne'])
  have mi : P.mild := by rw [Page.mild, ← e.G]; exact s.mild.lt_top
  refine ⟨mi,?_⟩
  rw [← exact_c]
  exact (EReal.tendsto_coe.mpr s.limit |>.congr (fun t => (e.diag mi t).symm)).liminf_eq

private lemma cell (p : 0 < l) (h : P.mild) (f : P.chi ≠ ⊥) :
    mass P.M l x y + 65 * (l:ℝ) * P.chi.toReal ≤ 81 * (P.square l).toReal := by
  have r := NNReal.coe_pos.mpr p
  have v := e.sunny h f
  have t : Tendsto (fun s => W.R false (s/l) s) atTop (𝓝 P.chi.toReal) := by
    refine v.limit_box _ (tendsto_id.atTop_div_const r) tendsto_id (max (1/l) (l:ℝ)) ?_
    filter_upwards [eventually_ge_atTop 0] with s pos
    exact ⟨by rw [div_eq_mul_one_div, mul_comm]
              exact mul_le_mul_of_nonneg_right (le_max_left ..) pos,
      calc s = l * (s/l) := (mul_div_cancel₀ _ r.ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)⟩
  have u := (le_div_iff₀ (show 0 < 4 * (l:ℝ) by positivity)).mp (v.polar r)
  have c := (W.ray_cost r (v.mix r) t).2
  change _ ^ 2 * (P.energy false).toReal + (P.energy true).toReal +
     (l:ℝ) * |P.chi.toReal| + _ ≤ _
  rw [← e.energy, ← e.energy, ← e.square p]
  have nn := (W.D _ r).call.E_nonneg
  unfold Call.E at nn u c
  rcases le_total P.chi.toReal 0 with k|k
  · rw [abs_of_nonpos k]
    rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos r.le k))] at c
    linarith only [c,nn]
  · rw [abs_of_nonneg k]
    rw [max_eq_right (neg_nonpos.mpr (mul_nonneg r.le k))] at c
    linarith only [c,u,nn]

end Page.Stages

open Fam Model

private lemma zero (M : F.Model) : M.chiOn x x = 0 := by
  simp [chiOn,resid,poly,polar,chargesOn,hilb]

theorem supplement (rr : F.RRFacts) (recog : ∀ M : F.Model, Raw.Recognition M)
    (stage : ∀ {x y : F.Generic} (P : Page x y), ∃ W, P.Stages W) :
    Supplement F where
  ray P _ p m := by
    obtain ⟨_,e⟩ := stage P
    exact ⟨e.paid p m,e.converges p m⟩
  grid M f n A l p h := by
    have reg := ((recog M).grid A p zero_lt_one).mp h
    let v x := (M.chiOn ⊥ x).toReal
    let E i := ((Raw.polar M l 1).energy (A.lo i) (A.hi i)).toReal
    have b i : mass M l (A.lo i) (A.hi i) +
        65 * (l:ℝ) * (v (A.hi i) - v (A.lo i)) ≤ 81 * E i := by
      have a : F.Cell ⊥ (A.lo i) := ⟨bot_le,rr.regular_bot, reg _⟩
      have g : F.Cell (A.lo i) (A.hi i) := ⟨A.le i, reg _, reg _⟩
      let P : Page (A.lo i) (A.hi i) := ⟨M,g.le,rr.regular_good g.left,rr.regular_good g.right⟩
      obtain ⟨_,e⟩ := stage P
      apply le_trans _ (e.cell p ((recog M).cell_polar g zero_lt_one zero_lt_one).finite
        (rr.chiOn_finite f g))
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [v,P,Page.chi]
      have z {x y} (c : F.Cell x y) := EReal.coe_toReal (rr.chiOn_ne_top M c) (rr.chiOn_finite f c)
      rw [sub_le_iff_le_add', ← EReal.coe_le_coe_iff,EReal.coe_add,z a,z g,z (a.trans g)]
      exact rr.chiOn_subadd M a g
    have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
    have z : v ⊥ = 0 := by simp only [v,zero,EReal.toReal_zero]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,A.sum_sub,z,sub_zero] at s
    rw [mul_neg, ← sub_eq_add_neg]
    exact le_sub_iff_add_le.mpr s

end OAI.NumberTheory.Langlands.BlochKato.Joint
