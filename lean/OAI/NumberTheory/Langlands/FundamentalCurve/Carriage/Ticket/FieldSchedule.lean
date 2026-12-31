module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Platform
import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.RideAction
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
import OAI.NumberTheory.Langlands.PointRestrict

/-! Field schedule over point labels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.Ticket

open Tower Level Set Multiplicative

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    {W : WireClass B.R} {U : B.R.wires.Sub} {D : Carriage T W U}
    [HaveStabCompat] (l : D.Ticket)
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (k : D.H = (KF T.K ι).toSubgroup)

omit [B.R.NeutralTensor] in
theorem label_restrict (x : PlacePt T.K) :
    Place.ratEquiv ((x.place ι).restrict (algebraMap ℚ F)) = x.asCompactPt.label := by
  rw [x.restrict_rational, x.asCompactPt.label_eq_rational]

include l k

theorem meet (x y : PlacePt T.K) (t) :
    D.flow t (D.dispatch x) = D.dispatch y ↔
      ∃ z : ZF T.K ι, ZF.subtype T.K ι z • x = y ∧ z.1.toAdd = t := by
  constructor
  · unfold dispatch
    rw [l.flow_q, D.fiber, k]
    rintro ⟨g,hg,e⟩
    refine ⟨(ofAdd t, ⟨g,hg⟩),?_,rfl⟩
    rw [← T.D.actPoint_mul, Prod.mk_mul_mk, mul_one, one_mul] at e
    exact CompactPt.point_injective e
  · rintro ⟨z,rfl,rfl⟩
    exact l.flow_g _ _ (g := (z.2 : T.K)) (by rw [k]; exact z.2.property)

public theorem fieldSchedule : D.FieldSchedule ι where
  sectors p := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := D.surj x
      obtain ⟨y,rfl,rfl⟩ := l.compact_lift y hx
      let a := y.asPlacePt
      exact ⟨a.place ι, label_restrict a, a, rfl, rfl⟩
    · rintro ⟨v,hv,a,ha,rfl⟩
      obtain rfl : a.place ι = v := ha
      rw [label_restrict] at hv
      exact hv ▸ l.projects _
  descends v x := by
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨z,g,-⟩ := (l.meet k x y 0).mp ((l.flow_zero _).trans e.symm)
      exact ((PlacePt.place_eq_place ..).mpr ⟨z,g⟩).trans hy
    · exact fun h => ⟨x,h,rfl⟩
  inhabited v := (nonempty_placeFiber ..).image _
  compact v := (isCompact_placeFiber ..).image (D.cont.comp CompactPt.continuous_point)
  orbit := by
    rintro v _ ⟨x,hx,rfl⟩
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      let z : ZF T.K ι := (ofAdd t,1)
      exact ⟨_,(x.place_smul ι z).trans hx,((l.meet k _ _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,e⟩ := (x.place_eq_place ι y).mp (Eq.trans hx (Eq.symm hy))
      exact ⟨_, (l.meet k x y _).mpr ⟨z,e,rfl⟩⟩
  period := by
    rintro v _ ⟨x,hx,rfl⟩ t
    obtain rfl : x.place ι = v := hx
    exact (l.meet k _ _ _).trans ((PlacePt.label T.K ι).time x t).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.Ticket
