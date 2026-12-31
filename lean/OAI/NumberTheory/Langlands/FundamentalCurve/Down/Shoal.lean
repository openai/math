module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Loft
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish

/-! Moving crest certificates through strict embeddings/quotients and into the Studio chart. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac
open Var Spindle

variable {G : Ac.{0}} [Abel G] [Measured G] {Z Y : G}

section

variable {J : Type} {S : Atelier G J} {j : J}
    {x : S.M Z} {y : S.M Y} {P : Sb Z} {t : ℝ}

theorem Crest.sub {f : Mor Z Y} (h : S.Sub j x y f)
    (p : Crest (Set.Icc ⊥ ⊤) (S.d j x) t P) :
    Crest (Set.Icc ⊥ f.range) (S.d j y) t (f.push P) := by
  refine p.push _ 0 0 (fun V => ?_) f.push_mono (fun U _ => ?_) (fun _ _ => ?_)
  · simp only [Set.mem_Icc,bot_le,le_top,true_and]
    constructor
    · exact fun hv => ⟨f.pull V, by rw [Mor.push_pull, inf_of_le_left hv]⟩
    · rintro ⟨U,rfl⟩
      exact f.push_le_range U
  · rw [add_zero]
    exact (len G).sb_push_monic h.monic U
  · rw [h.push,add_zero]

theorem Crest.qu {f : Mor Y Z} (h : S.Qu j y x f)
    (p : Crest (Set.Icc ⊥ ⊤) (S.d j x) t P) :
    Crest (Set.Icc f.ker ⊤) (S.d j y) t (f.pull P) := by
  refine p.push _ (rk f.ker) (S.d j y f.ker) (fun V => ?_) f.pull_mono (fun U _ => ?_) (fun _ _ => ?_)
  · simp only [Set.mem_Icc,bot_le,le_top,and_true,true_and]
    constructor
    · exact fun hv => ⟨f.push V, by rw [Mor.pull_push, sup_of_le_left hv]⟩
    · rintro ⟨U,rfl⟩
      exact f.ker_le_pull U
  · rw [Sb.rk_eq, Length.sb_pull, h.epic.range, inf_top_eq]; rfl
  · rw [h.pull,add_comm]

end

variable {M : ModeAlg} {w : Tree}
    {S : Atelier G (Ticket M w)} {x : S.M Z}
    {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {s : Studio M X}
    {g : AF G C} {i : Lens g Z (w.eval X)}

theorem Atelier.Illustration.crest (h : S.Illustration x s i)
    {j : Ticket M w} (c : Col) {l r t P}
    (p : Crest (Set.Icc l r) (S.d j (S.col c x)) t P) :
    Crest {U | s.reg w c U ∧ (i.col c).cut l ≤ U ∧ U ≤ (i.col c).cut r}
      (j.degree s c) t ((i.col c).cut P) := by
  refine p.push _ 0 0 (fun V => ?_) (Lens.cut_mono _) (fun _ _ => ?_) (fun _ _ => ?_)
  · have eq {V W} : (i.col c).cut V ≤ (i.col c).cut W ↔ V ≤ W :=
      (i.col c).cut_le h.shell.faithful
    simp only [Set.mem_ofPred_eq, h.shell.iff_range]
    exact ⟨by rintro ⟨⟨U,rfl⟩,a,b⟩; exact ⟨U,⟨eq.mp a,eq.mp b⟩,rfl⟩,
      by rintro ⟨U,⟨a,b⟩,rfl⟩; exact ⟨⟨U,rfl⟩,eq.mpr a,eq.mpr b⟩⟩
  · rw [add_zero]; exact h.shell.cut_rk ..
  · rw [add_zero]; exact (h.charge ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
