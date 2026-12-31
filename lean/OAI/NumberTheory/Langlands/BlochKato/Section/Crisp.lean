module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Glow
public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
import OAI.NumberTheory.Langlands.BlochKato.Section.FrameResid
import OAI.NumberTheory.Langlands.NeutralRegular
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.ConstLaw

/-!
# Vanishing saturation defect for external cuts

Apply RR to free slices, then use additivity of the affine twist correction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Descent

namespace Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Fam

variable [AxisAPI] [RRAPI] [F.Sound]

lemma free_resid_nonpos {x y} (h : F.Cell x y)
    (hx : ∀ i, F.free.axis i x = 0) (hy : ∀ i, F.free.axis i y = 0) :
    (F.free.chiOn x y).toReal ≤ 0 := by
  let D := F.free.mix 1 1
  have eq z : D z = F.free.axis false z + F.free.axis true z := by simp [D,Model.mix]
  have n : D.Neutral := by
    constructor
    · intro z; rw [eq]
      exact add_nonpos ((F.neutral _).1 _) ((F.neutral _).1 _)
    · simp only [eq,(F.neutral _).2,add_zero]
  have dx : D x = 0 := by simp only [eq,hx,add_zero]
  have dy : D y = 0 := by simp only [eq,hy,add_zero]
  have hn := (n.slice' h.le dx dy).hn_eq_zero
  have e : D.sliceEnergy h.le = 0 := by
    rw [Degree.sliceEnergy_eq _ _ (by simp [dx]) (by simp [dy]),Degree.energy,hn]
    simp [Score.law_zero]
  have hc := F.rr.center (M:=F.free) (F.ax.finiteChi_line _) h zero_lt_one zero_lt_one 0
  rw [e] at hc
  simp at hc
  linarith

variable (A : F.Affine)
include A

lemma clear_twist_free {x} (hx : F.Regular x) (hn : ∀ i, F.free.axis i x = 0) (d) :
    F.Clear ((twist d F.free).val ⊔ F.rep x) := by
  have h : F.Cell ⊥ x := ⟨bot_le,F.rr.regular_bot,hx⟩
  have k : F.Cell x ⊤ := ⟨le_top,hx,F.rr.regular_top⟩
  have u : F.Cell ⊥ ⊤ := ⟨bot_le,h.left,k.right⟩
  apply Model.clear_quot (A.twist A.free d).finite hx
  apply le_antisymm
  · unfold Model.chi
    rw [A.formula A.free h d,A.formula A.free k d,A.formula A.free u d,
      show F.free.chiOn ⊥ ⊤ = 0 from F.ax.chi_free,EReal.toReal_zero]
    simp only [inner_sub_left, polar,Model.chargesOn]
    linarith only [free_resid_nonpos h (fun _ => Degree.bot _) hn,free_resid_nonpos k hn
      (fun i => (F.neutral i).2)]
  · have hm := (A.twist A.free d).finite
    rw [← EReal.toReal_add (F.rr.chiOn_ne_top _ h) (F.rr.chiOn_finite hm h)
      (F.rr.chiOn_ne_top _ k) (F.rr.chiOn_finite hm k)]
    exact EReal.toReal_le_toReal (F.rr.chiOn_subadd _ h k) (F.rr.chiOn_finite hm u)
      (EReal.add_ne_top (F.rr.chiOn_ne_top _ h) (F.rr.chiOn_ne_top _ k))

end Fam

open Fam

variable [AxisAPI] [RRAPI] [F.Sound] [BasicAPI]
variable [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E] [CutOK E]

lemma External.crisp (X : External F E) (H : External.Standard E) (A : F.Affine) :
    Crisp X where
  toStandard := H
  closed a := by
    rw [← X.rep_inc (H.focused a)]
    exact F.bd_rep _
  clear a d := by
    have ha := H.focused a
    have h := clear_twist_free A (X.regular_inc ha) (X.axis_inc ha) d
    rw [X.rep_inc ha,Fam.free,F.line_twist,zero_add] at h
    exact h

end Section
end OAI.NumberTheory.Langlands.BlochKato
