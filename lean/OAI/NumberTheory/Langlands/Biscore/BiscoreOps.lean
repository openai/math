module

public import OAI.NumberTheory.Langlands.Biscore.Biscore
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Operations on opposite pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem add_zero_self : (0 : Score L) + 0 = 0 := add_zero _

theorem opp' (P : Biscore L) : P.neg + P.pos = 0 := (add_comm ..).trans P.opp

instance : Zero (Biscore L) := ⟨⟨0, 0, add_zero_self⟩⟩

instance : Neg (Biscore L) :=
  ⟨fun P => ⟨P.neg, P.pos, P.opp'⟩⟩

@[simp] theorem zero_pos : (0 : Biscore L).pos = 0 := rfl
@[simp] theorem zero_neg : (0 : Biscore L).neg = 0 := rfl

variable (P : Biscore L)

@[simp] theorem flip_pos : (-P).pos = P.neg := rfl
@[simp] theorem flip_neg : (-P).neg = P.pos := rfl

instance : InvolutiveNeg (Biscore L) where
  neg_neg _ := rfl

def scale (t : ℝ) : Biscore L :=
  ⟨P.pos.scale t, P.neg.scale t, by rw [← Score.add_scale, P.opp, Score.zero_scale]⟩

@[simp] theorem scale_pos (t : ℝ) : (P.scale t).pos = P.pos.scale t := rfl
@[simp] theorem scale_neg (t : ℝ) : (P.scale t).neg = P.neg.scale t := rfl

theorem isCompl (t : ℝ) : IsCompl (P.pos.ge t) (P.neg.gt (-t)) := by
  let G := P.pos.pairGrid P.neg
  have p : G.Realizes P.pos Prod.fst := P.pos.realizes_fst P.neg
  have n : G.Realizes P.neg Prod.snd := P.pos.realizes_snd P.neg
  rw [← p.cut_ge, ← n.cut_gt]
  have hp := p.event_ge t
  have hn := n.event_gt (-t)
  have ha := ((p.add n).eq_iff G.realizes_zero).mp P.opp
  constructor
  · rw [disjoint_iff, ← G.cut_inter hp hn, ← G.cut_empty]
    apply G.cut_congr (hp.inter hn) .empty
    filter_upwards [ha] with x hx
    change x.1 + x.2 = 0 at hx
    apply propext
    change (t ≤ x.1 ∧ -t < x.2) ↔ False
    exact ⟨fun ⟨h₁,h₂⟩ => by linarith, False.elim⟩
  · rw [codisjoint_iff, ← G.cut_union hp hn, ← G.cut_univ]
    apply G.cut_congr (hp.union hn) .univ
    filter_upwards [ha] with x hx
    change x.1 + x.2 = 0 at hx
    apply propext
    change (t ≤ x.1 ∨ -t < x.2) ↔ True
    simp only [iff_true]
    exact or_iff_not_imp_left.mpr (fun h => by linarith)

theorem isCompl' (t : ℝ) : IsCompl (P.pos.gt t) (P.neg.ge (-t)) := by
  simpa only [neg_neg, flip_pos, flip_neg] using ((-P).isCompl (-t)).symm

theorem opp_of_cuts {F G : Score L} (h : ∀ t, IsCompl (F.ge t) (G.gt (-t))) :
    F + G = 0 := by
  let B := F.pairGrid G
  have f : B.Realizes F Prod.fst := F.realizes_fst G
  have g : B.Realizes G Prod.snd := F.realizes_snd G
  apply ((f.add g).eq_iff B.realizes_zero).mpr
  have ha (t : ℝ) : ∀ᵐ x ∂B.law, t ≤ x.1 ↔ x.2 ≤ -t := by
    have hd := (B.cut_le_cut_iff ((f.event_ge t).inter (g.event_gt (-t))) .empty).mp (by
      rw [B.cut_inter (f.event_ge _) (g.event_gt _), f.cut_ge, g.cut_gt, (h t).inf_eq_bot, B.cut_empty])
    have hc := (B.cut_le_cut_iff .univ ((f.event_ge t).union (g.event_gt (-t)))).mp (by
      rw [B.cut_union (f.event_ge _) (g.event_gt _), f.cut_ge, g.cut_gt, (h t).sup_eq_top, B.cut_univ])
    filter_upwards [hd,hc] with x hd hc
    change ((t ≤ x.1 ∧ -t < x.2) → False) at hd
    change (True → (t ≤ x.1 ∨ -t < x.2)) at hc
    rw [← not_lt (a := -t)]
    tauto
  filter_upwards [MeasureTheory.ae_all_iff.mpr (fun t : ℚ => ha t)] with x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn (show x.1 < -x.2 by linarith)
    exact h₁.not_ge ((hx t).mpr (by linarith))
  · obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn (show -x.2 < x.1 by linarith)
    linarith [(hx t).mp h₂.le]

end Biscore

end OAI.NumberTheory.Langlands
