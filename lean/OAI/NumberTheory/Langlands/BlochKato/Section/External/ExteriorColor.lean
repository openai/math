module

public import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
import OAI.NumberTheory.Langlands.BlochKato.Section.External.CoeffMeet
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.ColorMeet

/-!
# Ordinary free windows see coefficients exactly

Both ordinary and total scopes are covered; the argument only needs
the same strips and good cuts.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.External

open ArithmeticIntersections.Packet Fam

variable {D : DivSys} {F : Fam D} [Scene F] [F.Sound] [BasicAPI]
variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] [MulAction Sym E]
variable (e : External F E) (he : e.Exact)

theorem spec_sup (h : F.Localized) (M : F.Model) (d : D) (x y : E) :
    M.spec (twist d F.free) (e.rankHom he x ⊔ e.rankHom he y) =
    M.spec (twist d F.free) (e.rankHom he x) ⊔ M.spec (twist d F.free) (e.rankHom he y) := by
  rw [Fam.free, F.basic.twist_line, add_zero, ← map_sup]
  have hx (z : E) : Apart (F.line d).val z := by
    obtain ⟨s,hs,hz⟩ := e.supported h z
    exact ⟨∅,s,Local.empty,hs,fun g _ => (F.ren g).scalar _, hz, by simp⟩
  refine eq_of_forall_ge_iff fun N => ?_
  rw [sup_le_iff, Model.spec_le_iff, Model.spec_le_iff, Model.spec_le_iff]
  simp only [rankHom_apply, fun z => e.rep_inc (e.supported h z)]
  rw [e.inf_inc_sup (F.line d).small (hx x) (hx y) (hx _) (hx _), sup_le_iff]
  tauto

variable [Scope.RoomAPI]

theorem ordinary_color_inf (h : F.Localized)
    {d H} (hv : (F.ordinary d F.free H).Valid) (w : PosReal) (x y : E) :
    (F.ordinary d F.free H).color w (e.rankHom he x ⊓ e.rankHom he y) =
      (F.ordinary d F.free H).color w (e.rankHom he x) ⊓
      (F.ordinary d F.free H).color w (e.rankHom he y) :=
  hv.color_inf_of_join _ (F.actual_gen _) (F.actual_gen _)
    (by rw [← map_sup]; exact F.actual_gen _) (e.spec_sup he h ..)

theorem totalScope_color_inf (h : F.Localized)
    {d H} (hv : (F.totalScope d F.free H).Valid) (w : PosReal) (x y : E) :
    (F.totalScope d F.free H).color w (e.rankHom he x ⊓ e.rankHom he y) =
      (F.totalScope d F.free H).color w (e.rankHom he x) ⊓
      (F.totalScope d F.free H).color w (e.rankHom he y) :=
  hv.color_inf_of_join _ (F.actual_gen _) (F.actual_gen _)
    (by rw [← map_sup]; exact F.actual_gen _) (e.spec_sup he h ..)

end OAI.NumberTheory.Langlands.BlochKato.Section.External
