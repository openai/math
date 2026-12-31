module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HingeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Leak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.TracksApart
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.BeaconProof

/-!
# Assembling tracking lines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

open Tower

variable [HaveContact] [LevelSourceAPI] [TowerCompletionAPI]
    [Base.BallotAPI] [TransitionAPI] [GoodModelAPI] [BaseFormCompleteAPI]
    (hn : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], Needle T)

include hn

private theorem enrich
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {I J : Type} [Finite J] {y : J} {e : T.Active y} [e.Valid]
    {U : UFrame I} [U.CI] {p : Passage U (fun _ => B.R) e.R} [p.T.IsDense]
    {d : Diagonal p e.m} {z : I → J → T.Z}
    (hz : T.Early z U.f (some y)) (h1 : ∀ i j, (z i j).2 = 1)
    (hd : e.Reads z d) : ∃ g : e.Diagonal, g.Good ∧ ∀ v, g.Hinged v := by
  let c (j : {j // j ≠ y}) (i : I) := -(z i j).1.toAdd
  obtain ⟨r,hr,hdj⟩ := Reel.disjoint_family (l := U.f) c
    (fun j => tendsto_neg_atBot_atTop.comp (hz.tendsto j (fun h =>
      j.prop (Option.some.inj h).symm)))
    (fun j k hjk => by
      simpa only [c, neg_sub_neg] using hz.escapes k.val j.val
        (fun h => hjk (Subtype.ext h.symm)))
  obtain ⟨b⟩ := T.exists_beacon
  have := e.base.formComplete
  choose L h using fun j => b.tracks_exists p (r j)
  let g : e.Diagonal := ⟨fun j hj => L ⟨j,hj⟩⟩
  have k v : g.Hinged v := fun j hj A _ x hx =>
    leaks_tracks (hn T) hd (fun i => h1 i j)
      (congrFun (hr ⟨j,hj⟩)) g hj (h _) A x hx v
  refine ⟨g, ⟨?_,?_,?_⟩, k⟩
  · intro j k hjk hj hk
    exact (h ⟨j,hj⟩).cross (h ⟨k,hk⟩) (hdj (fun he => hjk (congrArg Subtype.val he)))
  · intro j hj
    exact (h ⟨j,hj⟩).fresh d
  · intro j hj A _ x hx c hc
    simpa using k 1 j hj A x hx c hc

theorem hinge_of [InsertionAPI] : HingeAPI := by
  constructor
  intro B _ _ T _ _ J _ y
  obtain ⟨z,hz,h1⟩ := T.exists_early_pure y
    (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop)
  obtain ⟨e,r,d,he,_,hd⟩ := hz.active
  obtain ⟨g,h⟩ := enrich hn hz h1 hd
  exact ⟨e,g,he,h⟩

theorem diagonal_of : DiagonalInsertionAPI := by
  constructor
  intro B _ _ T _ _ I J _ y e _ U _ p _ d z hz h1 hd
  obtain ⟨g,h,_⟩ := enrich hn hz h1 hd
  exact ⟨g,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
