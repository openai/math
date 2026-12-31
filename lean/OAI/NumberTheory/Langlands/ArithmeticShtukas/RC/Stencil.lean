module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.STFun.SubFrame
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# A stencil for the coefficient separation argument

A finite grid of cuts whose meet, after joining a fixed cylinder,
approximately isolates a desired cut modulo that cylinder. Two elementary
observations: this property is preserved along changes of category; and
projecting modulo the cylinder gives the approximation directly in the
target. We use `Finset.inf` (works also without completeness).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C]
variable {X Y : C} {ι : Type*} [Fintype ι]

def maskCut (a : ι → Sb X) (b : ι → Sb Y) : Sb (X ⊗ₒ Y) :=
  Finset.univ.inf fun k => (a k).boxPlus (b k)

/-- `L` is the kernel cutting out the battery. -/
def Stencil (p : Sb X) (L : Sb Y) (a : ι → Sb X) (b : ι → Sb Y) (ε : ℝ) : Prop :=
  dist (p.boxPlus L) (maskCut a b ⊔ (tLeft X).sub L) <
    ε * (len C Y - rk L)

variable [TensorMeasured C]
variable {p : Sb X} {L : Sb Y} {a : ι → Sb X} {b : ι → Sb Y} {ε : ℝ}

theorem Stencil.project (h : Stencil p L a b ε) :
    (len C).sbDist ((tRight L.quot).sub p) ((aid X ⊗ₐ L.proj).push (maskCut a b))
    < ε * len C L.quot := by
  have lq : L.proj.push L = ⊥ := by
    simpa only [L.ker_proj] using L.proj.push_ker
  have qt : len C Y - rk L = len C L.quot :=
    (sub_eq_iff_eq_add'.mpr ((len C).sb_add_quot L).symm)
  have d := ((aid X ⊗ₐ L.proj).dist_push_le _ _).trans_lt h
  rw [Sb.boxPlus, Mor.push_sup, Mor.push_sup, ← Sb.tensor_top, ← Sb.top_tensor,
    Sb.push_tensor, Sb.push_tensor, lq, Mor.push_top, L.proj_epic.range,
    Sb.tensor_bot, Mor.aid_push, Sb.tensor_top, sup_bot_eq, sup_bot_eq, Sb.dist_eq,
    qt] at d
  exact d

variable {D : Ac} [Abel D] [Tensor D] [Measured D] [TensorMeasured D]

omit [Tensor C] [TensorMeasured C] [Tensor D] [TensorMeasured D] in
private theorem atSub_rk {E : AF C D} (h : E.Scales 1)
    {Z : C} {Z' : D} (i : IsoA (E Z) Z') (s : Sb Z) :
    rk (E.atSub i s) = rk s := by
  rw [Sb.rk_eq, AF.atSub, (len D).sb_push_monic i.hom_monic, h.sb_eq, Sb.rk_eq]

omit [Tensor C] [TensorMeasured C] [Tensor D] [TensorMeasured D] in
private theorem atSub_dist {E : AF C D} (h : E.Scales 1)
    {Z : C} {Z' : D} (i : IsoA (E Z) Z') (s t : Sb Z) :
    dist (E.atSub i s) (E.atSub i t) = dist s t := by
  simp only [Sb.dist_eq, Length.sbDist, ← Sb.rk_eq, ← h.exact.atSub_sup,
    ← h.exact.atSub_inf, atSub_rk h]


omit [TensorMeasured C] in
theorem stencil_change {E : TFun C D} (h : E.toAF.Scales 1)
    {X' Y' : D} (i : IsoA (E X) X') (j : IsoA (E Y) Y') :
    Stencil (E.atSub i p) (E.atSub j L)
        (fun k => E.atSub i (a k)) (fun k => E.atSub j (b k)) ε ↔
      Stencil p L a b ε := by
  have box (p : Sb X) (L : Sb Y) :
      E.atSub (E.mulFrame i j) (p.boxPlus L) =
        (E.atSub i p).boxPlus (E.atSub j L) := by
    simp only [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor, h.exact.atSub_sup,
      E.atSub_tensor h.exact.rightExact, AF.atSub_top]
  have mask (s : Finset ι) :
      E.atSub (E.mulFrame i j) (s.inf fun k => (a k).boxPlus (b k)) =
        s.inf fun k => (E.atSub i (a k)).boxPlus (E.atSub j (b k)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.inf_empty, AF.atSub_top]
    | insert _ _ _ ih => simp only [Finset.inf_insert, h.exact.atSub_inf, box, ih]
  have cyl :
      E.atSub (E.mulFrame i j) ((tLeft X).sub L) = (tLeft X').sub (E.atSub j L) := by
    simp only [← Sb.top_tensor, E.atSub_tensor h.exact.rightExact, AF.atSub_top]
  have ly := ((len D).iso j).symm.trans (h.len_eq _)
  unfold Stencil maskCut
  rw [← box, ← mask, ← cyl, ← h.exact.atSub_sup, atSub_dist h, atSub_rk h, ly]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
