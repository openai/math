module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Stone
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LandingExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftableCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.RelA.RelABasic

/-! # Any unit scalar action in the unrestricted limit descends -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac


open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {R S : Arith}

private theorem eventual_graph
    (u : ALim U (fun _ => R) (Map.id S))
    {r : I → RelA R.unit.gen R.unit.gen} {b : Mor S.unit.obj S.unit.obj}
    (h : u.pass.unit.Lifts u.pass.unit r b) :
    ∃ f : I → Mor R.unit.gen R.unit.gen, ∀ᶠ i in U.f, (f i).asRel = r i := by
  have d := h.rel.dom_top_iff.mp (by simp)
  have m := h.rel.mulVal_bot_iff.mp (by simp)
  refine (U.eventually_exists (P := fun i f => Mor.asRel f = r i)).mp ?_
  filter_upwards [d.eventually (gt_mem_nhds zero_lt_one),
    m.eventually (gt_mem_nhds zero_lt_one)] with i di mi
  apply (r i).exists_mor
  · by_cases e : (r i).dom.proj = 0
    · rw [← (r i).dom.ker_proj, e, Mor.ker_zero]
    · have w := Mor.isIso_iff.mpr ⟨Mor.monic_of_tUnit e, Sb.proj_epic _⟩
      exact ((ne_of_lt di) ((R.rank_iso w.iso).symm.trans R.rank_unit)).elim
  · by_cases e : (r i).mulVal.incl = 0
    · rw [← (r i).mulVal.range_incl, e, Mor.range_zero]
    · have w := Mor.isIso_iff.mpr ⟨Sb.incl_monic _, Mor.epic_to_tUnit e⟩
      exact ((ne_of_lt mi) ((R.rank_iso w.iso).trans R.rank_unit)).elim

private theorem stem
    (u : ALim U (fun _ => R) (Map.id S))
    {s : Scalar S} (hs : s.Valid) (a : K0) :
    ∃ x, u.pass.unit.mor u.pass.unit (fun _ => x) = s a := by
  obtain ⟨r,h⟩ := u.pass.unit.exists_lifts_alim u.pass.unit (s a)
  obtain ⟨f,e⟩ := eventual_graph u h
  have e' : ∀ᶠ i in U.f, (r i).sb = (f i).graph := by
    filter_upwards [e] with i hi
    rw [← hi]
    rfl
  have g : u.pass.unit.GenMor u.pass.unit f (S.unit.map S.unit (s a)) :=
    h.recover.cut.congr e'
  obtain ⟨x,hx⟩ := stone u hs g
  have int : R.unit.Integral R.unit x := by
    rw [Bundle.integral_iff_le_d_graph]
    have d := h.recover.degree
    have ib : S.unit.Integral S.unit (S.unit.map S.unit (s a)) := ⟨_,rfl⟩
    rw [ib.d_graph_eq, show S.unit.deg = R.unit.deg from
      S.deg_unit.trans R.deg_unit.symm] at d
    apply le_of_eq
    apply tendsto_nhds_unique d
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx,e'] with i h₁ h₂
    rw [h₂,h₁]
  obtain ⟨y,rfl⟩ := int
  exact ⟨y, S.unit.map_injective S.unit
    ((u.pass.unit.GenMor_mor u.pass.unit (fun _ => y)).unique (g.congr hx))⟩

/-- Descent of any algebraic-closure unit scalar action in an unrestricted
ultrapower, along the diagonal. -/
theorem root
    (u : ALim U (fun _ => R) (Map.id S))
    {φ : Map R S} (diag : Diagonal u.pass φ)
    {s : Scalar S} (hs : s.Valid) :
    ∃ t : Scalar R, t.Valid ∧ ∀ a, φ.cT.mapUnit (t a) = s a := by
  choose t ht using stem u hs
  have e (a) : φ.cT.mapUnit (t a) = s a :=
    (diag.unit_mor (t a)).symm.trans (ht a)
  have inj : Function.Injective φ.cT.mapUnit := by
    intro x y eq
    apply φ.faithfulC
    have := congrArg (fun z => φ.cT.unit.inv ≫ₐ z ≫ₐ φ.cT.unit.hom) eq
    change φ.cT.map x = φ.cT.map y
    simpa [TFun.mapUnit] using this
  refine ⟨t, ⟨?_,?_,?_⟩, e⟩
  · exact fun a b => inj (by rw [TFun.mapUnit_add, e,e,e,hs.add])
  · exact fun a b => inj (by rw [TFun.mapUnit_seq, e,e,e,hs.mul])
  · exact inj (by rw [TFun.mapUnit_aid,e,hs.one])

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
