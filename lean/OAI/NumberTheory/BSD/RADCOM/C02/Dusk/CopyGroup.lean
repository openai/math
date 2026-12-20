module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay

/-! # Digit copying for a p-group -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open Witt

theorem provideAskCopy [DigitAPI] [ResidueAPI] : AskCopyAPI where
  askCopy {S} F {p D} _ _ hd {α} _ _ {Ω} sh x y f := by
    apply le_antisymm
    · refine add_le_token (stamp_le_ask ..) ?_
      obtain ⟨c,hc⟩ := Rows.exists_coords hd
      let g i a := c.toAddEquiv (f a) i
      apply (stamp_le_sum (g:=g) _ _ _ (fun _ _ he =>
        c.toAddEquiv.injective (funext he))).trans
      refine sum_le_token fun i _ => ?_
      have mem :
          (c.row i, arrow Ω (y-x)) ∈ Folio.full p D (arrow Ω (y-x)) := by
        rw [Folio.full,hc]
        exact List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
      apply le_trans _ (digit_le_ask _ _ _ mem)
      let h (a : α) := ((g i a).val : ℤ)
      have e : (fun a => (h a : Ainf p)) = (c.row i).val ∘ f :=
        funext fun a => Int.cast_natCast _
      have : NeZero (p.val ^ c.k i) := ⟨pow_ne_zero _ p.property.ne_zero⟩
      have e' : (fun a => (h a : ZMod (p.val ^ c.k i))) = g i :=
        funext fun _ => by simp [h]
      simpa only [e',e] using! residue F sh x y h (c.k i)
    · refine (ask_le_iff ..).mpr ⟨le_add_of_nonneg_right (token_nn _), ?_⟩
      intro r hr
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
      change digit F x (r.val ∘ f) r.k (arrow Ω (y-x)) ≤ _
      apply ((digitLaw F).move y x _ _ .zero (sh.arrow_ok _) ?_).trans
      · rw [(digitLaw F).zero,add_comm]
        exact add_le_add (stamp_le _ _ _ fun _ _ => congrArg _)
          (stamp_le _ _ _ fun _ _ => congrArg _)
      · refine .of_forall fun u => ?_
        by_cases e : u ∈ Ω
        · rw [arrow,Set.indicator_of_mem e, ← neg_sub y x, inner_neg_left,
            Pi.zero_apply,posPart_zero,zero_sub,neg_neg]
          exact le_posPart _
        · rw [arrow,Set.indicator_of_notMem e]
          exact posPart_nonneg _
