module
public import OAI.NumberTheory.BSD.C12.Test.Short
public import OAI.NumberTheory.BSD.C06.Lex.WidthThrough
import OAI.NumberTheory.BSD.Cat.Exact

/-! Volume H for binary sums. -/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open AG

variable {C : Stage}

namespace LexMod

theorem short_prod {S : LexChart} (F G : LexMod S C) : Short (inl F G) (snd F G) := by
  apply Short.of_pointwise
  intro U
  refine ⟨fun _ _ e => congrArg Prod.fst e, ?_, fun y => ⟨(0,y),rfl⟩⟩
  rw [Obj.Hom.exact_iff]
  intro x
  exact ⟨fun ⟨_,e⟩ => e ▸ (show (0 : G.obj U) = 0 from rfl),
    fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩

end LexMod

variable [C.Tensor] {E : Geo} {k : C.KLin Kalg}
variable {s : Scope} {F G : LexMod (widthChart E s) C}

theorem LexMod.Regular.prod [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI]
    (hf : F.Regular k) (hg : G.Regular k) : (F.prod G).Regular k :=
  ⟨hf.linear.prod hg.linear, hf.hasGood.prod hg.hasGood⟩

namespace Probes

variable [C.TensorFlat] [C.TensorVol] [API] [ShortAPI] {P : Probes E C}

theorem Good.H_prod (hp : P.Good k) (h : (F.prod G).Regular k) :
    P.H (F.prod G) = P.H F + P.H G := by
  obtain ⟨_, hw⟩ := h.hasGood
  have lin := (LexMod.isLinear_prod_iff (F := F) (s := k.toScalars)).mp h.linear
  obtain ⟨hf,hg⟩ := LexMod.good_prod_iff.mp hw
  exact hp.H_short (LexMod.short_prod F G) ⟨lin.1,hf.hasGood⟩ h ⟨lin.2,hg.hasGood⟩

end Probes
end OAI.NumberTheory.BSD
