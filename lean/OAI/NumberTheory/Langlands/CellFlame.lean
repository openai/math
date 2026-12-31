module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Flame
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Cellwise shift of external flame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.CellFrame

variable {E : Type} [CompleteLattice E] {ι : Type} [Finite ι] (A : CellFrame E ι)

lemma map_blend {L : Type} [CompleteLattice L]
    {H : Type*} [FunLike H E L] [BoundedLatticeHomClass H E L] (f : H) (x : ι → E) :
    f (A.blend x) = (A.map f).blend (fun i => f (x i)) := by
  cases nonempty_fintype ι
  simp [blend, ← Finset.sup_univ_eq_iSup, map_finset_sup, Function.comp_def]

lemma blend_part [IsModularLattice E] (p : ι → Prop) [DecidablePred p] :
    A.blend (fun i => if p i then ⊤ else ⊥) = A {i | p i} := by
  conv_rhs => rw [← A.framed_part {i | p i}]
  unfold blend
  refine iSup_congr fun i => ?_
  by_cases h : p i
  · dsimp; rw [ite_eq_left h,top_inf_eq]
    exact (inf_eq_right.mpr (A.cell_le h)).symm
  · simp [h,cell, ← A.inter]
variable [Ranked E] [CutOK E]

lemma blend_add {x : Score E} (h : ∀ t, A.Framed (x.ge t)) (f : ι → ℝ) (t) :
    (x + A.score f).ge t = A.blend (fun i => (x.addConst (f i)).ge t) := by
  let y (i) : Score E := .constant (f i)
  have yf i s : A.Framed ((y i).ge s) := by
    simp only [y,Score.ge_constant]; split
    · exact A.framed_top
    · exact A.framed_bot
  have atp s p : A.blend (fun i => x.ge s ⊓ (y i).ge p) =
      x.ge s ⊓ (A.score f).ge p := by
    have m : A.blend (fun i => (y i).ge p) = (A.score f).ge p :=
      A.blend_part (fun i => p ≤ f i)
    exact (A.blend_inf (fun _ => x.ge s) (fun i => (y i).ge p)).trans
      (congrArg₂ _ (h s) m)
  have ei r : (x + A.score f).gt r = A.blend (fun i => (x + y i).gt r) := by
    simp_rw [Score.gt_add]
    rw [blend_iSup]
    · refine iSup_congr fun p => ?_
      rw [blend_iSup]
      · simp_rw [atp]
      exact fun _ i => (h _).inf (yf ..)
    exact fun p i => framed_iSup (fun _ => (h _).inf (yf ..))
  simp_rw [Score.addConst_eq_add,Score.ge_eq_iInf_gt,ei,
    ← A.blend_gc.u_iInf]
  congr 1
  funext i
  simp [y]

end OAI.NumberTheory.Langlands.CellFrame
namespace OAI.NumberTheory.Langlands.BlochKato.Section.External

open ArithmeticIntersections.Packet Fam

variable {D : DivSys} {F : Fam D} [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]
variable (X : External F E) {ι : Type} [Fintype ι]
variable (A : CellFrame E ι) (H : Standard E)

local notation "R" => X.framer A H

lemma framed_inc {x} (h : A.Framed x) : (R).Framed (X.inc x) := by
  exact (A.map_blend X.inc (fun _ => x)).symm.trans (congrArg X.inc h)
lemma framed_block (d) {x} (h : A.Framed x) : (R).Framed (X.block d x) :=
  CellFrame.Framed.inf ((R).splits_line d) (X.framed_inc A H h)

lemma blend_block (d) (x : ι → E) :
    X.block d (A.blend x) = (R).blend (fun i => X.block d (x i)) := by
  symm
  exact ((R).blend_inf (fun _ => (F.line d).val) (fun i => X.inc (x i))).trans
    (congrArg₂ _ ((R).splits_line d) (A.map_blend X.inc x).symm)

variable [CutOK E] [F.Sound] [BasicAPI] (e : X.Exact)
variable {d : D} (hd : 0 ≤ d) {x : Score E} (hx : x.Bounded) (s : ∀ t, A.Framed (x.ge t))

include hd hx s

lemma splits_flame : (R).Splits (X.flame e d x) := by
  rw [Framer.Splits,(X.flame_glow e H hd hx).val]
  exact (R).framed_bd (CellFrame.framed_iSup fun t => X.framed_block A H _ (s t))

lemma mix_flame (f : ι → ℝ) :
    X.flame e d (x + A.score f) =
      (R).mix (fun i => twist (f i • d) (X.flame e d x)) := by
  have u := X.flame_glow e H hd hx
  apply Fam.Model.ext
  rw [(X.flame_glow e H hd (hx.add (A.step f).bounded)).val]
  simp_rw [Framer.val_mix, (u.shift _).val, A.blend_add s,X.blend_block A H, ← (R).bd_blend]
  congr 1
  refine (CellFrame.blend_iSup ?_).symm
  exact fun j i => X.framed_block A H _ (by simp; exact s _)

end OAI.NumberTheory.Langlands.BlochKato.Section.External
