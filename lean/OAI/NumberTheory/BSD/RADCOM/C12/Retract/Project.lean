module

public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Split

/-! # Canonical splitting of projectors -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

namespace Arr.ProjOn
variable {C : Sheet} [C.Reg] {X : C.Ob} {U : C.Cut} {p : C.Arr}
  (h : p.ProjOn X U)
include h

theorem comp_into : X.incl U ⊚ p.into (X.incl U) = p :=
  Arr.comp_into (mono_incl ..) (by wt) (h.im.le.trans (im_incl h.le_full).ge)

theorem retract :
    Retract (X.sub U) X (X.incl U) (p.into (X.incl U)) := by
  refine ⟨by wt, by wt, (mono_incl X U).cancel (by wt) (by wt) ?_⟩
  rwₒ [← comp_assoc, h.comp_into, comp_id]
  exact (h.toProj.comp_eq_iff (by wt)).mpr ((im_incl h.le_full).le.trans h.im.ge)

end Arr.ProjOn
end OAI.NumberTheory.BSD.RADCOM.Sheet

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

theorem IRetract.eq_pre {W : Coh} [W.Strict] {A B : W.C.Ob} {X : W.G.Ob}
    {U : W.G.Cut} {p : W.G.Arr}
    (R : W.IRetract A B (X.incl U) p) (hu : U ≤ X.full) :
    A = W.pre B U := by
  have : X = W.η.ob B := (tgt_incl ..).symm.trans R.inc.on.tgt
  subst X
  have hx : W.η.ob A = (W.η.ob B).sub U := R.inc.on.src.symm
  exact R.unique (((im_incl hu) ▸ R.reg_im).iRetract (hx ▸ R.gen) R.projector)

end OAI.NumberTheory.BSD.RADCOM.Coh
