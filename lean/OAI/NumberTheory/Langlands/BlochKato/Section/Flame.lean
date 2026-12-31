module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Glow
public import OAI.NumberTheory.Langlands.BlochKato.Section.BinGrade
import OAI.NumberTheory.Langlands.GradeCosts
public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScore
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw

/-!
# External thermal activations

Glow after saturation and binary grading compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Descent Fam BinGrade ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D}

theorem Fam.Model.charges_eq [F.Sound] [BasicAPI] [AxisAPI] {m n : F.Model}
    (h : m ≤ n) (e : m.charges = n.charges) : m = n := by
  apply h.antisymm
  change n.val ≤ m.val
  rw [← m.closed, F.basic.le_bd_iff, F.basic.gen_model, F.basic.gen_model]
  refine ⟨le_rfl,fun i => ?_⟩
  rw [← ENNReal.ofReal_toReal (F.basic.beta_finite i n.small m.large).ne,
    ← F.ax.charges_sub h, e, sub_self, ENNReal.ofReal_zero]

variable {E : Type} [CompleteLattice E] [Ranked E] {ι : Type}

namespace BinGrade

def binRank (A : CellFrame E ι) (s : Set ι) : RankMono E E where
  toFun := op (A s) (A sᶜ)
  monotone := mono ..
  map_top := by simp [op,← A.union]
  map_bot := by simp [op,← A.inter]
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := by
    have d : IsCompl (A s) (A sᶜ) := by
      simp [isCompl_iff, disjoint_iff, codisjoint_iff, ← A.union, ← A.inter]
    rw [one_mul]
    apply add_right_cancel (b:=rk (A s))
    rw [← rk_sup_add_rk_inf,inf_high d,sup_high d,rk_sup_add_rk_inf]

@[simp] lemma binRank_scale (A : CellFrame E ι) (s : Set ι) :
    (binRank A s).scale = 1 := rfl

lemma binRank_apply (A : CellFrame E ι) (s : Set ι) (x : E) :
    binRank A s x = op (A s) (A sᶜ) x := rfl

variable [CutOK E]

lemma binRank_finite (A : CellFrame E ι) (s : Set ι) {x} (hx : Score.FiniteStep x) :
    ((binRank A s).mapScore x).FiniteStep := by
  change (Set.range (binRank A s ∘ x.ge)).Finite
  rw [Set.range_comp]
  exact hx.image _

lemma binRank_bounded (A : CellFrame E ι) (s : Set ι) {x} (hx : Score.Bounded x) :
    ((binRank A s).mapScore x).Bounded := by
  obtain ⟨a,b,h,k⟩ := hx
  refine ⟨a,b,?_,?_⟩
  · simpa using (binRank A s).monotone_mapScore h
  · simpa using (binRank A s).monotone_mapScore k

end BinGrade

variable [Scene F] [MulAction Sym E] [CutOK E]

namespace External

variable (X : External F E) (h : X.Exact)

/-- The single-slot activation. -/
def flame (d : D) (x : Score E) : F.Model :=
  F.free.paint d ((X.rankHom h).mapScore x)

variable [F.Sound] {x : Score E} {d : D}

lemma flame_charges [AxisAPI] [PaintAPI] (hd : 0 ≤ d) (hx : x.Bounded) (i) :
    (X.flame h d x).charges i = D.deg d i * x.mean := by
  rw [flame, F.pf.charges hd _ (hx.mapScore _) (fun t => X.actual_rankHom h _),
    F.ax.charges_free, RankHom.mean_mapScore, X.rankHom_scale]
  simp

variable [BasicAPI] (H : Standard E)
include H

lemma flame_glow (hd : 0 ≤ d) (hx : x.Bounded) :
    Glow X d x (X.flame h d x) := by
  intro e
  rw [flame, ← Fam.Model.paint_twist _ hd (hx.mapScore _),
    Fam.Model.val_paint _ hd (hx.mapScore _)]
  apply congrArg
  refine iSup_congr fun t => ?_
  rw [← twist_add, Fam.free, F.basic.twist_line, add_zero,
    RankHom.ge_mapScore, X.rankHom_apply, X.rep_inc (H.focused _)]
  rfl

variable [Fintype ι]
omit [BasicAPI] [F.Sound] [CutOK E] in
lemma bin_block (A : CellFrame E ι) (s) (d p) :
    X.block d (binRank A s p) ≤ (X.framer A H).bin s (X.block d p) := by
  change X.block d (op (A s) (A sᶜ) p) ≤ op (X.inc (A s)) (X.inc (A sᶜ)) _
  rw [op, op, X.block_sup H, X.block_inf,X.block_inf, X.block_sup H]
  exact sup_le_sup (inf_le_inf le_rfl inf_le_right)
    (inf_le_inf (sup_le_sup le_rfl inf_le_right) inf_le_right)

lemma grade_flame [AxisAPI] [PaintAPI]
    (A : CellFrame E ι) (s) (hd : 0 ≤ d) (hx : x.Bounded) :
    (X.framer A H).grade s (X.flame h d x) = X.flame h d ((binRank A s).mapScore x) := by
  symm
  have hy := binRank_bounded A s hx
  apply Fam.Model.charges_eq
  · change (X.flame ..).val ≤ _
    rw [(X.flame_glow h H hd hy).val, Framer.val_grade]
    apply F.bd.monotone
    refine iSup_le fun t => (X.bin_block H A s _ _).trans ((X.framer A H).bin_mono s ?_)
    rw [(X.flame_glow h H hd hx).val]
    exact le_trans (le_iSup (fun r => X.block (r • d) (x.ge r)) t) (F.le_bd _)
  · ext i
    rw [Framer.grade_charges,X.flame_charges h hd hy,X.flame_charges h hd hx,
        RankMono.mean_mapScore,binRank_scale,one_mul]

end External
end Section
end OAI.NumberTheory.Langlands.BlochKato
