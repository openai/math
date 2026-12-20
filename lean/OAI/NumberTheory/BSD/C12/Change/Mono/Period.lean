module
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
public import OAI.NumberTheory.BSD.C06.LexCut.Short
import OAI.NumberTheory.BSD.C12.Change.Mono.Kernel
import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict

/-!
# The quotient is periodic

Given a short sequence for pencil map f, the other pencil
generator g identifies the cokernel with its shift.
-/

public section
namespace OAI.NumberTheory.BSD.LexMod.Short

open RankCircuits.EC (Geo)
open ShaFiniteness AG Function

variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
variable {E : Geo} {J : Scope} {C : Stage} {F H : LexMod (widthChart E J) C}
variable {d : Width} {hd : GoodWidthIn J d} {f : MarkVal} {hf : f ∈ marks E d}
variable {q : (F.shift hd).Hom H}

theorem shiftMap_eq_zero (h : Short (F.shiftMap hd hf) q) :
    H.shiftMap hd hf = 0 := by
  apply h.cancel
  rw [Hom.zero_comp]
  refine Hom.eval_ext (fun W => ?_)
  rw [Hom.comp_eval, shiftMap_eval, ← q.naturality_act, shift_act,
    ← F.shiftMap_eval hd hf, ← Hom.comp_eval, h.comp_zero]
  rfl

theorem shiftMap_bijective (h : Short (F.shiftMap hd hf) q)
    {g : MarkVal} (hg : g ∈ marks E d) (hn : NoBase f g) (U) :
    Bijective ((H.shiftMap hd hg).app U) := by
  have hh (W : Width) (x) : H.act W (W+d) f x = 0 := by
    rw [← H.shiftMap_eval hd hf, h.shiftMap_eq_zero]
    rfl
  refine (H.shiftMap hd hg).bijective_of_cogen _ (cogen_tags E J) ?_ U
  intro W
  change Bijective ((H.shiftMap hd hg).eval W)
  rw [shiftMap_eval]
  exact H.act_bijective_of_zero W hd hf hg hn (hh W) (hh _)

/-- The period isomorphism induced by g. -/
@[expose] noncomputable def shiftMapIso (h : Short (F.shiftMap hd hf) q)
    {g : MarkVal} (hg : g ∈ marks E d) (hn : NoBase f g) :
    H.Iso (H.shift hd) :=
  (H.shiftMap hd hg).iso (h.shiftMap_bijective hg hn)

end OAI.NumberTheory.BSD.LexMod.Short
