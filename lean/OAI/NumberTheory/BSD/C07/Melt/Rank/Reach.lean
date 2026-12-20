module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.XP
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.Lex.WidthJoint
import OAI.NumberTheory.BSD.AG.Marks.NoBase

/-! Width pencils and external products supply the local Flow and XP interfaces. -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Rank

open RankCircuits.EC (Geo)
open ShaFiniteness AG LexMod

private lemma unfoldPen (E : Geo) (w : Width) :
    pen E w = fun i => cond i (pen E w true) (pen E w false) := by
  funext i; cases i <;> rfl

variable [stage.GradeAPI] [EncodeAPI] [stage.PDDAPI] [LexSiteAPI]

theorem flow (E : Geo) (J : Scope) (C : Stage) : FreeFlow E J C where
  good h c := h.of_pd c.valid c.pd
  comp F _ _ _ _ _ hu hv hw hx hy := (F.act_mul hu hv hw hy hx).symm
  mono F _ _ w hu hv he h := by
    subst w
    rw [unfoldPen]
    exact F.jointMono_act hu hv (h.1 _) (h.1 _) h.2.symm
  epi F _ _ w hu hv he h hb := by
    subst w
    rw [unfoldPen]
    exact F.jointEpi_act hu hv (h.1 _) (h.1 _) h.2.symm hb.isAcyclic

theorem reach [XPAPI] [XPStageAPI] [LexCogenAPI] (E : Geo) (C : Stage) [C.Tensor] : Reach E C where
  flow J := flow E J C
  compare p x y := ⟨x.compare y (p.boxDense E)⟩
  good p x _ _ ha hb := x.good p ha hb

end OAI.NumberTheory.BSD.C07.Rank
