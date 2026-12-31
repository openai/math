module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Ovation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Fuse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Registry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tutti
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained

/-!
# Using burst decoration in harmonic comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.CategoryTheory Sites Standard Standard.Burst Shape Forms

variable {k : Type} [Field k]

namespace Standard.Burst

variable (X : Desk k)

/-- Replace just the desk decoration. -/
private abbrev repaint (d : Deco X.R) : Desk k :=
  { X with d }

private theorem planted (d) (p : X.Planted) : (repaint X d).Planted := by
  intro S
  obtain ⟨o⟩ := p S
  exact ⟨⟨_,o.grove,o.ρ,o.root,o.base,o.rat,o.size,o.ann,o.full,o.heat,o.realize⟩⟩

/-- Transport recovery hypotheses to burst decoration. -/
theorem transplant (M : Markings X.B.stack)
    (b : Prop)
    (e : X.d = (M.native b).dec X.B.origin)
    (v : X.Valid) (q : X.Equipped)
    (p : M.Principal) (bright : Bright X.B.origin) (r : X.Prompt M) :
    let Y := { X with d := (burst M b).dec X.B.origin }
    Y.Valid ∧ Y.Equipped := by
  -- substitute old decoration first
  have plants := q.planted
  change (repaint X X.d).Equipped at q
  rw [e] at q
  intro Y
  constructor
  · refine ⟨v.play,v.regular,v.carries,v.rat,fun u => ?_⟩
    have h := (burst M b).hom (X.B.recordChart.step u)
    rw [X.B.recordChart.base_step] at h
    exact h
  · refine ⟨?_,q.audit,?_,q.pencils,q.diffuse,q.sylvester,q.longView,q.merges,q.close,
      planted _ _ plants⟩
    · have c := q.background
      exact ⟨c.inj,c.rat,c.fromStrict,c.clear,c.closed,c.lsc⟩
    · refine ⟨?_,?_,?_,q.marked.denom⟩
      · intro u
        have h := burst_exact p b (X.B.recordChart.step u)
        rw [X.B.recordChart.base_step] at h
        exact h
      · refine ⟨sparks M X.B.origin, Or.inr ?_,?_⟩
        · intro S f mask
          change (fuel M X.B.origin b).trust _ _ ↔ _
          simp only [fuel,flashes_iff _ bright]
          rfl
        · intro c hc i
          obtain ⟨g,p,w,-,tail⟩ := r i
          exact ⟨g,p,(sparks_ok hc i).trans w.le,tail⟩
      · intro I
        obtain ⟨m,t,l⟩ := q.marked.pack I
        exact ⟨m,(native_fuel M b X.B.origin).trust _ _ t,l⟩

variable {C : Canvas k}

theorem bright {L : C.Card} [GalCompact C.K] [Stabilizers C.K]
    (h : Canvas.Registry L) (i) : Bright (C.stage i).origin := by
  by_cases j : ok i left
  · intro _ _ T
    obtain ⟨s,-⟩ := (h.simple i j).section_exists T
    exact ⟨s _⟩
  match i with
  | .left | .mid _ => exact (j trivial).elim
  | .right S => exact bright_universal (h.universal ⟨right S⟩) _

end Standard.Burst

namespace Tower

open Standard.Canvas

variable {B : Base} [B.R.NeutralTensor]
  (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.score.Gates B.model] [HaveComponent B.k]

private theorem refrain_of_hymn
    {U} (h : T.Hymn U) (m : Canvas.Matched T.prelude) (i) :
    T.canvas.asLeaf U i = refrain T.prelude i := by
  cases i with
  | left => exact (h.left _).trans (T.left_native T.high.numbered).symm
  | mid S =>
    exact (h.middle S S.enumerate).trans
      ((m.mid_song S S.enumerate).symm.trans (m.song _))
  | right S => exact h.rightful.native S S.enumerate

variable [T.high.ExtraScores] [T.low.ExtraScores]
  [T.low.score.Gates B.model]
  [GalCompact T.canvas.K] [Stabilizers T.canvas.K]

theorem concert
    {U} (hymn : T.Hymn U) {L : T.canvas.Card} (h : Registry L)
    (d : Deletion T.canvas.span) (key : T.ProperKey) :
    ∃ V, Ovation T.canvas.span V ∧ T.zones.Placed V := by
  have m := T.matched d key
  have p := T.principals key
  refine ⟨_,ovation m p,?_⟩
  have desks i : let X := T.zones.desk (encore m) i; X.Valid ∧ X.Equipped := by
    have e := congrArg (fun V => Deco.Family.dec V (T.canvas.stage i).origin)
      (T.refrain_of_hymn hymn m i)
    exact transplant (T.zones.desk U i) (partMarks T.prelude i) i.casing e
      (hymn.placed.valid i) (hymn.placed.equipped i)
      (p i) (bright h i) (T.zone_prompt U key i)
  exact ⟨fun i => (desks i).1,fun i => (desks i).2⟩

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
