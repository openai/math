module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Summand
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Project
import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Tail
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# Restricting line actions to label events

Use the canonical inclusion of the cut. Slope additivity by the closed
tail formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Arr Ob Coh OAI.NumberTheory.HeckeWeil.AR

variable {α : Type*} [MeasurableSpace α]

namespace Label
variable {C : Sheet} [C.Reg] [C.Length] [C.Ranked] {X : C.Ob}
  (L : Label X.End α)

/-- Projection complementary to canonical inclusion of event cut. -/
def cutProj (J : Set α) : C.Arr := (L.proj J).into (X.incl (L.cut J))

theorem comp_cutProj (J) : X.incl (L.cut J) ⊚ L.cutProj J = L.proj J :=
  (L.projOn J).comp_into

theorem cut_retract (J) :
    Retract (X.sub (L.cut J)) X (X.incl (L.cut J)) (L.cutProj J) :=
  (L.projOn J).retract

omit [C.Reg] in
theorem inf_cut_union {U : C.Cut} (stab : ∀ J, (L.proj J).map U ≤ U)
    {J K} (hJ : MeasurableSet J) (hK : MeasurableSet K) (d : Disjoint J K) :
    U ⊓ L.cut (J ∪ K) = U ⊓ L.cut J ⊔ U ⊓ L.cut K := by
  apply le_antisymm
  · have e (J) : U ⊓ L.cut J = (L.proj J).map U :=
      ((L.isProj J).map_eq_inf (stab J)).symm
    rw [e, e, e, L.proj_union_disjoint hJ hK d]
    exact map_add_le ..
  · rw [L.cut_union hJ hK]
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

end Label

namespace Coh.LineAction

variable {W : Coh} {X : W.G.Ob} {P : AG.Space KB}

/-- Restriction to a label event. -/
def onEvent (F : W.LineAction P) (L : Label X.End α) (J : Set α) : W.LineAction P :=
  F.retract (X.incl (L.cut J)) (L.cutProj J)

variable [W.Strict] {F : W.LineAction P} {L : Label X.End α}
  {J : Set α} (h : F.Acts (L.proj J))
include h

theorem Acts.onEvent :
    (F.onEvent L J).Retract F (X.incl (L.cut J)) (L.cutProj J) :=
  F.retract_spec (L.cut_retract J) (by rwa [L.comp_cutProj])

theorem Acts.onEvent_obj (l) :
    (F.onEvent L J).obj l = W.pre (F.obj l) (L.cut J) :=
  (h.onEvent.obj l).eq_pre (L.cut_le_full _)

variable [W.Metric]

theorem Acts.onEvent_tail (l t) :
    (W.slope ((F.onEvent L J).obj l)).μ.real (Set.Ici t) =
      len ((W.D (F.obj l)).hi t ⊓ L.cut J) := by
  rw [(h.onEvent.obj l).slope_Ici, im_incl (L.cut_le_full _)]

omit h

private theorem tail_ext {X Y : SLaw}
    (e : ∀ t, X.μ.real (Set.Ici t) = Y.μ.real (Set.Ici t)) : X = Y :=
  SLaw.TailLE.antisymm (fun t => (e t).le) (fun t => (e t).ge)

theorem onEvent_full (hu : F.Acts (L.proj Set.univ)) (l) :
    W.slope ((F.onEvent L Set.univ).obj l) = W.slope (F.obj l) := by
  refine tail_ext fun t => ?_
  rw [hu.onEvent_tail, L.cut_univ, (hu.integral l).left.slope_Ici]
  rw [(L.src_proj Set.univ).symm.trans (hu.integral l).on.src,
    inf_eq_left.mpr ((hu.integral l).left.hi_le_full t)]

theorem onEvent_add (acts : ∀ J, F.Acts (L.proj J))
    {J K} (hJ : MeasurableSet J) (hK : MeasurableSet K) (d : Disjoint J K) (l) :
    W.slope ((F.onEvent L (J ∪ K)).obj l) =
      W.slope ((F.onEvent L J).obj l) + W.slope ((F.onEvent L K).obj l) := by
  refine tail_ext fun t => ?_
  rw [SLaw.μ_add, MeasureTheory.measureReal_add_apply, (acts _).onEvent_tail,
    (acts _).onEvent_tail, (acts _).onEvent_tail,
    L.inf_cut_union (fun E => ((acts E).integral l).map_hi t) hJ hK d]
  exact Cut.len_sup ((L.cut_disjoint d).mono inf_le_right inf_le_right)

end Coh.LineAction
end OAI.NumberTheory.BSD.RADCOM
