module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.DeskSeries

import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.BareGenerates
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-! # Integral jets via interval presentation -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Vertical AJ
open scoped Ac

private theorem detect_lamp
    {I C E : Ac} [Abel C] [Abel E] {A : AF I C}
    (d : A.SubquotDense) : Detect A E where
  ext h k := d.at_ext h k
  lift h k := d.exists_ai h k

private theorem lamp
    {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {S : Scene y L .bare} (hs : S.Good) :
    Lamp S := by
  have c : Cover S := by
    intro M
    obtain ⟨Z,q,d,e⟩ := S.R.cover' M
    have : IsBundle Z := ⟨d⟩
    obtain ⟨X,h⟩ := hs.formGenerates.interval (Bundle.of Z).form
    obtain ⟨V,i,p,u,v⟩ := (Bundle.interval_iff _ _).mp h
    exact ⟨X,V,i,p ≫ₐ q,u,v.seq e⟩
  refine ⟨c,detect_lamp hs.seat.dense,detect_lamp ?_⟩
  intro M
  obtain ⟨X,V,i,p,u,v⟩ := c M
  exact ⟨X,_,i,p,u.monic,v⟩

public theorem HaveSeries.make [ActiveWindowCore] [HaveVertical]
    [BasedUniqueAPI] [BasedLiftAPI false] [BasedTestAPI] :
    HaveSeries where
  toHaveVertical := inferInstance
  more A _ _ _ _ y L := VerticalMore.make A y L
  series A _ _ _ _ _ q _ hs := make_series A q hs (lamp hs)

end OAI.NumberTheory.Langlands.FundamentalCurve
