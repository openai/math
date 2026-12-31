module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Paint
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics

/-!
# Paint in a coefficient frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

variable {D : DivSys} {F : Fam D} {ι : Type}

namespace Fam

lemma hasTwists [BasicAPI] (F : Fam D) [F.Sound] : F.HasTwists :=
  ⟨inferInstance, fun d m => (F.basic.turn_model d m).symm⟩

lemma line_twist [BasicAPI] (F : Fam D) [F.Sound] (e d : D) :
    twist e (F.line d) = F.line (d+e) := by rw [add_comm, F.basic.twist_line]

end Fam

namespace Framer

open Fam

variable (A : Framer F ι)

/-- Induced generic frame. -/
def generic : CellFrame F.Generic ι :=
  A.toCellFrame.map ({ toFun := F.gen
                       map_inf' := F.gen_inf
                       map_sup' := F.gen_sup
                       map_bot' := F.gen_bot
                       map_top' := F.gen_top } : BoundedLatticeHom F F.Generic)

lemma generic_actual (s) : F.Actual (A.generic s) := F.actual_gen _

variable [BasicAPI] [F.Sound]

lemma rep_generic (s) : F.rep (A.generic s) = A s := by
  have i : A.generic s ⊓ A.generic sᶜ = ⊥ := by rw [← map_inf, inf_compl_eq_bot, map_bot]
  have j : A s ⊔ A sᶜ = ⊤ := by rw [← map_sup, sup_compl_eq_top, map_top]
  have k : A sᶜ ⊓ F.rep (A.generic s) = ⊥ := by
    refine bot_unique ((inf_le_inf_right _ (le_rep_gen F _)).trans ?_)
    rw [inf_comm, ← rep_inf]
    change F.rep (A.generic s ⊓ A.generic sᶜ) ≤ ⊥
    rw [i, F.basic.rep_bot]
  have h : A s ≤ F.rep (A.generic s) := F.le_rep_gen _
  simpa [j,k] using (sup_inf_assoc_of_le (A sᶜ) h)

variable [Finite ι] {d : D} {M : F.Model}

/-- Paint of a split model by frame-cell scores: mix the twists. -/
lemma paint_score (h : A.Splits M) (hd : 0 ≤ d) (f : ι → ℝ) :
    M.paint d (A.generic.score f) = A.mix (fun i => twist (f i • d) M) := by
  have bk := (A.generic.step f).bounded
  apply le_antisymm
  · refine (Model.paint_le_iff hd bk).mpr fun t => ?_
    change (twist (t • d) M).val ⊓ F.rep (A.generic {i | t ≤ f i}) ≤ _
    rw [rep_generic, val_mix]
    have hf : A.Framed ((twist (t • d) M).val ⊓ A {i | t ≤ f i}) :=
      CellFrame.Framed.inf (h.tw F.hasTwists _) (A.framed_part _)
    refine A.le_blend.mpr fun i => ?_
    rw [hf.proj, inf_assoc, CellFrame.cell, ← map_inf]
    by_cases hi : t ≤ f i
    · exact inf_le_left.trans
        (show twist (t • d) M ≤ twist (f i • d) M from
          twist_mono (smul_le_smul_of_nonneg_right hi hd) _)
    · have e : {j | t ≤ f j} ⊓ ({i} : Set ι) = ⊥ :=
        bot_unique fun j ⟨hj,hj'⟩ => (hi (hj' ▸ hj)).elim
      simp [e]
  · rw [Model.le_def, val_mix]
    refine A.blend_le.mpr fun i => le_trans ?_ (M.inf_rep_le_paint hd bk (f i))
    change _ ≤ _ ⊓ F.rep (A.generic {j | f i ≤ f j})
    rw [rep_generic]
    exact inf_le_inf le_rfl (A.cell_le (le_refl (f i)))

lemma paint_line (hd : 0 ≤ d) (e : D) (f : ι → ℝ) :
    (F.line e).paint d (A.generic.score f) =
      A.panel (fun i => f i • d + e) := by
  simp_rw [A.paint_score (A.splits_line _) hd, F.basic.twist_line]
  rfl

lemma paint_free (hd : 0 ≤ d) (f : ι → ℝ) :
    F.free.paint d (A.generic.score f) =
      A.panel (fun i => f i • d) := by
  simpa using A.paint_line hd 0 f

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
