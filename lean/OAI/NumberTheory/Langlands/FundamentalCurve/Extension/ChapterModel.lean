module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Model
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Drifts
public import OAI.NumberTheory.Langlands.WireSys.Sub.CompleteLift
public import OAI.NumberTheory.Langlands.WireSys.Sub.Across

/-!
# Dictionary between horizontal and extension terminology
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith WireSys

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor] {G : Type} [Group G]
  {D : R.wires.SubRightAct (TimeGroup G)} {E : S.wires.SubRightAct (TimeGroup G)}
  {c : Bool} {M : Model D} {N : Model E}

lemma valid_iff_describes : Valid D c M ↔ D.sub.Describes c M :=
  ⟨fun v => ⟨v.full,v.generates,v.complete,v.degree⟩,
    fun v => ⟨v.full,v.generates,v.complete,v.d_eq⟩⟩

alias ⟨Valid.describes,_⟩ := valid_iff_describes

theorem exists_any_valid [ResolutionAPI false] [HaveFormCompletion]
    (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool) :
    ∃ M, Valid D c M :=
  (D.sub.exists_describes c).imp fun _ => valid_iff_describes.mpr

lemma Valid.drifts [BasedLiftAPI c] [BasedUniqueAPI] (h : Valid D c M)
    (sd : D.ScalesDegree) : D.Drifts M (translate D M) where
  lifts z := (h.translated sd z).1
  affine z := by
    obtain ⟨_,hr⟩ := sd.exists_drifts h.describes
    obtain ⟨i⟩ := h.describes.iso (h.translated sd z) (hr.scaled z)
    exact fun X => (M.R.deg_iso (i.c.app X)).trans (hr.affine z X)

lemma lift_iff_across {f : Map R S} {s : f.Strong}
    {car : s.wireEmb.Carries D E} {m : BasedMap M.F (s.neutral.seq N.F)} :
    Lift car M N m ↔ Sub.LiftAcross s M N car.maps m :=
  Iff.rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
