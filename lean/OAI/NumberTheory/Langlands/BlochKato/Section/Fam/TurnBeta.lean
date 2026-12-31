module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Turn

/-!
# Boundary lengths under turns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

namespace Fam

variable {D : DivSys} (F : Fam D) (i : Bool)

theorem beta_bd_left (x y) : F.beta i (F.bd x) y = F.beta i x y :=
  (F.beta i).congr_left (F.beta_bd ..) ((F.beta i).zero (F.le_bd _))

theorem beta_bd_right (x y) : F.beta i x (F.bd y) = F.beta i x y :=
  (F.beta i).congr_right (F.beta_bd ..) ((F.beta i).zero (F.le_bd _))

variable [F.Sound] {d e : D}

theorem beta_turn_disp (hd : 0 ≤ d) (x) :
    F.beta i (F.turn d x) x ≤ ofReal (D.deg d i * rk (F.gen x)) := by
  obtain ⟨q,hq,l⟩ := D.upperSeq i d
  refine ge_of_tendsto' (ENNReal.tendsto_ofReal (l.mul_const _)) fun n => ?_
  refine ((F.beta i).mono_left (F.turn_mono' (hq n) le_rfl)).trans ?_
  rw [F.turn_pr, ← F.beta_cut i (q n), cut_cut_neg, beta_bd_left]
  exact F.beta_displacement i (hd.trans (hq n)) _

theorem beta_turn_rel (h : d ≤ e) (x) :
    F.beta i (F.turn e x) (F.turn d x) ≤ ofReal ((D.deg e i - D.deg d i) * rk (F.gen x)) := by
  simpa only [← turn_add, sub_add_cancel, gen_turn, map_sub, Pi.sub_apply] using
    F.beta_turn_disp i (sub_nonneg.mpr h) (F.turn d x)

theorem beta_turn_le (d x y) : F.beta i (F.turn d x) (F.turn d y) ≤ F.beta i x y := by
  obtain ⟨q,hq,l⟩ := D.upperSeq i d
  have l' := (ENNReal.tendsto_ofReal
    ((l.sub_const (D.deg d i)).mul_const (rk (F.gen y)))).const_add (F.beta i x y)
  rw [sub_self,zero_mul,ENNReal.ofReal_zero,add_zero] at l'
  refine ge_of_tendsto' l' fun n => ?_
  refine ((F.beta i).triangle _ (F.turn (q n) y) _).trans ?_
  refine add_le_add ?_ (F.beta_turn_rel i (hq n) y)
  refine ((F.beta i).mono_left (F.turn_mono' (hq n) le_rfl)).trans ?_
  rw [turn_pr, turn_pr, beta_cut, beta_bd_left, beta_bd_right]

theorem beta_turn (d x y) : F.beta i (F.turn d x) (F.turn d y) = F.beta i x y := by
  refine le_antisymm (F.beta_turn_le ..) ?_
  simpa only [turn_neg, beta_bd_left, beta_bd_right] using
    F.beta_turn_le i (-d) (F.turn d x) (F.turn d y)

theorem beta_turn_spec (hd : 0 ≤ d) {x} (hx : F.Small x) (hl : F.Large x)
    {y} (hy : F.Actual y) :
    F.beta i (F.turn d x ⊓ F.rep y) x = ofReal (D.deg d i * rk y) := by
  let z := x ⊓ F.rep y
  have g : F.gen z = y := by rw [gen_inf, F.gen_large hl, hy.eq, top_inf_eq]
  have e : F.beta i (F.turn d x ⊓ F.rep y) x = F.beta i (F.turn d z) z := by
    unfold z
    rw [turn_inf, turn_rep, Gap.inf_diag]
  rw [e]
  apply le_antisymm
  · simpa only [g] using F.beta_turn_disp i hd z
  obtain ⟨q,hq⟩ := D.exists_ge d
  let c := (D.deg q i - D.deg d i) * rk y
  have c0 : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (D.deg_mono hq i)) (rk_nonneg _)
  have eq : F.beta i (F.turn q z) z = ofReal (D.deg q i * rk y) := by
    rw [turn_pr, ← F.beta_cut i q, cut_cut_neg, beta_bd_left]
    unfold z
    rw [OrderIso.map_inf, cut_rep, Gap.inf_diag]
    exact F.beta_spec_cut i hx hl (hd.trans hq) hy
  rw [← ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := c))]
  rw [← ENNReal.ofReal_add c0 (mul_nonneg (D.deg_nonneg hd i) (rk_nonneg y)),
    show c + D.deg d i * rk y = D.deg q i * rk y by unfold c; ring, ← eq]
  refine ((F.beta i).triangle ..).trans (add_le_add ?_ le_rfl)
  simpa only [g] using F.beta_turn_rel i hq z

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
