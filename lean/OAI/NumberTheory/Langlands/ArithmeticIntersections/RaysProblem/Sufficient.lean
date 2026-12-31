module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem.BudgetCenter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SolarMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.LMS.Solar.RayRelation
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.LMS.Rel

/-! Sufficiency for Q:realize from QAPI. -/

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith LMS

namespace RaysProblem
variable [CompletionTheory.{0}] [HaveCanSpec]
  {R S : Arith} [Full R] [BsClosed R]
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place}

public theorem Budget.full [Fintype I] [Nonempty I] [Trimmed R] [QAPI] [JTheory.{0}]
    {P : RaysProblem L v} (hp : P.Budget) (hr : R.Abounds) : P.FullFeasible := by
  let q : QProblem L v := {
    T := P.T, M := P.M, old := P.old, e := P.e, sun := P.sun
    q :=
      { cap := P.cap, zero := P.zero, mul := P.mul
        scale := fun hx r h => ⟨_,P.scale hx r h⟩
        centered := fun hx i => hp.centered hx i }
  }
  have hq : q.Good := {
    weight := P.weight
    coprime := P.coprime
    cone := P.cone
    agrees := P.agrees
    budget i := by
      refine ⟨_,_,_,_,_,(P.sam i).d, (P.sam i).cone, (P.sam i).pure, ?_⟩
      intro A f y hf hf' hy _ s X c hx g
      exact hp f y hf hf' hy hx g i
  }
  obtain ⟨S,fs,ts,m,hm,σ,cov,hσ⟩ := QAPI.all hr hq
  choose loc hloc using fun i =>
    ((σ.isometric i).embedding (fun _ g _ x => g (cov i _ x))).exists
  refine ⟨S,fs,m,ts,hm,⟨{
    F := σ.F
    neutral := σ.neutral
    over := σ.over
    loc := loc
    old i _ x := hloc i (σ.old i x)
    gen i := (P.sun i).rayRel ((m.place (v i)).canSun.pull σ.F) (σ.loc i)
    isometric i := Solar.rayRel_isometric _ _ (σ.isometric i) (P.ratio i)
      (fun x y => (m.place (v i)).canSpec.tendsto_ratio x y)
    rays i _ _ _ h t ht := hloc i (h t ht)
    gen_old i := ?_
    request hx := hσ _ _ _ hx
  }⟩⟩
  intro A f t ht
  change (σ.loc i).has (P.sun i (dilate t (P.e i f)))
    ((m.place (v i)).canSun (dilate t (S.generic.act _ (m.generic f))))
  rw [← S.generic.act_dilate, ← m.generic.map_dilate, ← (P.e i).map_dilate, P.agrees,
    (m.place (v i)).canSun.map_act,
    ← m.loc_solar rfl (v i).canSpec (m.place (v i)).canSpec]
  exact σ.old i _

public theorem FullFeasible.feasible [HaveTiltTrick] {P : RaysProblem L v}
    (h : P.FullFeasible) (hr : R.Abounds) : P.Feasible := by
  obtain ⟨S,fs,m,_,hm,hpr⟩ := h
  obtain ⟨w,hw⟩ := hr
  have inst := HaveTiltTrick.ambient (fun i => m.place (w i)) (fun _ _ h =>
    (m.coprime_iff rfl rfl).mpr (hw h))
  exact ⟨S,inst,m,(fun i => (m.place (v i)).canSpec), inferInstance, hm,hpr⟩
