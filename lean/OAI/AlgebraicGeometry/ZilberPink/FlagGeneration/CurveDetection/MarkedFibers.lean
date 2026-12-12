module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology

/-!
# Lifting markings to a fiber
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {T H : Hall} {X : Type} [TopologicalSpace X]

lemma steady_over (f : Pass T H) {s : Set X} (hs : IsPreconnected s)
    {a : X → T.Mark} {b : X → H.Mark} (ca : ContinuousOn a s) (cb : ContinuousOn b s)
    (wet : ∀ x ∈ s, f.pt (T.loc (a x)) = H.loc (b x))
    {x} (hx : x ∈ s) (e : f.lift (a x) = b x) :
    Set.EqOn (f.lift ∘ a) b s :=
  H.covering.eqOn_of_comp_eqOn hs (f.lift.continuous.comp_continuousOn ca) cb
    (fun _ h => (f.loc_lift _).trans (wet _ h)) hx e

lemma lift_fixed (f : Pass T H) {s : Set X} (hs : IsPreconnected s)
    {a : X → T.Mark} (ca : ContinuousOn a s) {b : H.Mark}
    (wet : ∀ x ∈ s, f.pt (T.loc (a x)) = H.loc b)
    {x} (hx : x ∈ s) (e : f.lift (a x) = b) : ∀ y ∈ s, f.lift (a y) = b :=
  fun _ h => steady_over f hs ca continuousOn_const wet hx e h

lemma SimplyConnectedFibers.surj {f : Pass T H} (h : SimplyConnectedFibers f) : Function.Surjective f.lift := by
  intro y
  have := h y
  obtain ⟨x,k⟩ := Classical.arbitrary ↥({x | f.lift x = y} : Set T.Mark)
  exact ⟨x,k⟩

lemma SimplyConnectedFibers.stud
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι} {s : P.Strip}
    {f : Pass s.total.H P.H} (h : SimplyConnectedFibers f) (base : f.toHom = s.base)
    (y : P.H.Mark) (p : s.total.H.Pt) (e : s.base.pt p = P.H.loc y) :
    ∃ x, f.lift x = y ∧ s.total.H.loc x = p := by
  obtain ⟨a,k⟩ := h.surj y
  have eq : s.base.pt (s.total.H.loc a) = P.H.loc y := by rw [← base,← f.loc_lift,k]
  obtain ⟨q,d⟩ := s.fiber_joined (eq.trans e.symm)
  let c := s.total.H.covering.liftPath q a q.source
  have start : c 0 = a := s.total.H.covering.liftPath_zero ..
  have wet i : s.total.H.loc (c i) = q i :=
    congrFun (s.total.H.covering.liftPath_lifts q a q.source) i
  exact ⟨_,lift_fixed f isPreconnected_univ c.continuous.continuousOn
    (fun i _ => by rw [base,wet]; exact Eq.trans (d i) eq)
    (Set.mem_univ 0) (by rw [start]; exact k) 1 trivial,
    (wet 1).trans q.target⟩
