module

public import OAI.NumberTheory.BSD.C11.A.Slate.Blue
public import OAI.NumberTheory.BSD.C11.A.Slate.Bounds
public import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
import OAI.NumberTheory.BSD.C11.B.DyeClosed

/-!
# Regular upper semicontinuity and variance bounds for Blue slates
-/

public section

namespace OAI.NumberTheory.BSD.C11.Slate.Blue
open ShaFiniteness Paints

variable {G : Stage} [G.Tensor] [G.Full] [G.TensorFlat] [G.TensorVol]
variable {X : G.Obj} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Slate X ι} {β : Set.Ioc (0:ℝ) 1}
variable (h : S.Blue β)
include h

variable (w : Word X ι) (s : Sheet w.obj)

lemma bonus_base : (S.col w).base.BonusEI β (S.e w) := by
  rw [← S.euler_one]; exact h.bonus w (.one _)

lemma real_closed : (((S.col w).d s).real β).Closed :=
  (h.closed w s).real β

lemma finite (x : QCol w.axis) : (((S.col w).d s).probe x).Finite := by
  have k := (h.bonus w s).ei.finite
    ((qPaint w.axis β).probe_nonneg () (QCol.realEquiv x))
  rwa [QDegree.view_real_probe, LinearEquiv.symm_apply_apply] at k

lemma finite_base (x : QCol w.axis) : ((S.col w).base.probe x).Finite :=
  h.finite w (.one _) x

lemma whole_sq (x : QCol w.axis) : (S.bLaw w x ⊥ ⊤).Sq :=
  h.law_spec.whole_sq w x (h.finite_base w x)

variable [DraftAPI]

lemma real_rusc : (((S.col w).d s).real β).RUSC :=
  (h.bonus w s).ei.rusc (h.real_closed w s)

lemma regularUSC (x : QCol w.axis) : (((S.col w).d s).probe x).RegularUSC := by
  have k := (h.real_rusc w s).view ((qPaint w.axis β).probe_nonneg () (QCol.realEquiv x))
  rwa [QDegree.view_real_probe, LinearEquiv.symm_apply_apply] at k

lemma regularUSC_base (x : QCol w.axis) : ((S.col w).base.probe x).RegularUSC :=
  h.regularUSC w (.one _) x

end OAI.NumberTheory.BSD.C11.Slate.Blue
