module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Parcel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Retarget
public import OAI.NumberTheory.Langlands.Base.RelayPaths
public import OAI.NumberTheory.Langlands.SectorAPI

/-! # Varying tower tests for relay of a run -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Selection Arith Meters Filter

variable [HaveSun] {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    {T : I → PlaceTower} {T' : PlaceTower} {rate : Lab finiteKit → ℝ}

namespace Selection.Run

variable [Full B.R] {T₁ : PlaceTower} {G : Regs finiteKit.groupoid B.R}
    {Q : Run B (Physical.script T₁) G}

lemma Ready.retarget {E k} (h : Q.Ready E rate k) (T') :
    (Q.retarget T').Ready E rate k :=
  ⟨h.toFired.retarget T',h.sample_sq,h.shot_sq⟩

lemma eval_retarget {p L} (e : (B.prime p).Eval)
    (x : (Physical.script T').T p L) :
    ((Q.retarget T').castEval e).eval x = (Q.castEval e).eval x := by
  simp only [Casting.eval]
  induction x with
  | anchor | shot | sample => rfl
  | push | tens => simp only [Play.eval, *]; rfl

end Selection.Run

variable [B.Regular] [∀ i, (A i).Regular]
    [B.R.Grouping] [B.R.GroupingEval] [∀ i, (A i).R.Grouping] [∀ i, (A i).R.GroupingEval]
    {r : Base.Relay U A B}

namespace Meters.Physical

omit [HaveSun] in
lemma request_tower (hr : r.Paths T T') {p e} (s : (r.prime p).Sample e)
    {L c} {x y : (script T').T p L} {b}
    (h : (script T').Request rate c x y b)
    (hc : c.holds (B.sectors e)) :
    ∀ᶠ j in s.V.f, ∃ c', (script (T j.1)).Request rate c' x y b ∧
      c'.holds ((A j.1).sectors j.2) := by
  cases h with
  | sample => exact Eventually.of_forall fun _ => ⟨_,.sample _ _,trivial⟩
  | shot => exact Eventually.of_forall fun _ => ⟨_,.shot ..,trivial⟩
  | test h =>
    cases c with
    | always => exact Eventually.of_forall fun _ => ⟨_,.test (Test.change h _),trivial⟩
    | sector L w =>
      cases h with
      | cat R h D d z g v t hh hm ht =>
        have match' : B.Matches T' e (branchEmb T' g v) :=
          ⟨_,g,v,B.sector_eq_iff.mp hc,rfl⟩
        filter_upwards [hr match' s] with j hj
        obtain ⟨m,g',v',hp,eq⟩ := hj
        rw [eq] at hm
        exact ⟨_,.test (Test.cat R h D d z g' v' t hh hm ht),
          (A j.1).sector_eq_iff.mpr hp⟩

end Meters.Physical

namespace Persistence

lemma parcel [EvalRank] [∀ i, Full (A i).R]
    {F : ∀ i, Regs finiteKit.groupoid (A i).R}
    (hr : r.Paths T T')
    {P : ∀ i, Run (A i) (Physical.script (T i)) (F i)}
    {k : PosReal}
    (hf : ∀ i, (P i).Fired Set.univ rate k)
    (hc : ∀ i, (P i).Correct Set.univ rate k)
    (hl : ∀ i, (P i).Level k) :
    Run.Parcel r (fun i => (P i).retarget T') (fun _ => Set.univ) Set.univ rate k := by
  refine ⟨fun _ _ => Eventually.of_forall fun _ => trivial,
    fun i => (Run.ready (hf i) (hc i) Set.univ_nonempty).retarget _,
    .inl (fun i => (hl i).retarget _), ?_⟩
  intro p hp e s L c x y b h h'
  filter_upwards [Physical.request_tower hr s h h'] with j hj
  obtain ⟨_,hj,hj'⟩ := hj
  rw [Run.eval_retarget, Run.eval_retarget]
  exact hc j.1 trivial _ hj hj'

end Persistence
end OAI.NumberTheory.Langlands.ArithmeticIntersections
