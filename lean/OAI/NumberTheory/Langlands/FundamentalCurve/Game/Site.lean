module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Double
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Pseudo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.CurveTransport

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

/-- The diagram of stacks. -/
abbrev diagram : Pseudo k (Context G.Z) :=
  g.system.pseudo (Record.transport _ _)

variable {c d : Context G.Z}

/-- Test restriction of Definition fc:topos:tests. -/
def Restricted (X : (g.stack c).Test) : Prop :=
  ∀ s : c ⟶ free G.Z 2,
    ¬ c.part.r (s.label 0).leg (s.label 1).leg →
    (g.double ⊥).Regular ((g.diagram.map s).obj X)

def Playable : Prop := ∀ c, g.Restricted (g.origin c)

@[implicit_reducible] def Admits (res : Bool) (X : (g.stack c).Test) : Prop :=
  cond res (g.Playable → g.Restricted X) True

/-- The curve site data; true for the site with test restriction (usual),
false for the unrestricted. We suppress the restriction also in invalid
models where some chart isn't a restricted test. -/
@[implicit_reducible] def curve (res : Bool) : Frame k G.Z where
  P := g.diagram
  good := g.Admits res
  tube := (g.double ⊥).ord (.single 1 0)

variable (res : Bool)

theorem curve_unrestricted : (g.curve res).unrestricted = g.curve false := rfl

theorem good_chart (c) : (g.curve res).good (g.origin c) := by
  cases res
  · trivial
  · exact fun p => p c


theorem good_close (h : ∀ i j, c.part.r i j) (X : (g.stack c).Test) :
    (g.curve res).good X := by
  cases res
  · trivial
  · exact fun _ _ e => (e (h _ _)).elim

theorem good_iff (p : g.Playable) (X : (g.stack c).Test) :
    (g.curve true).good X ↔ g.Restricted X := ⟨fun h => h p, fun h _ => h⟩

instance : (g.curve res).Vertical where
  prest c := inferInstanceAs (IsPrest (g.stack c))
  stable {c} {X Y} f hf h := by
    cases res
    · trivial
    intro p s e
    exact (h p s e).flat ((g.diagram.map s).map f)
      ((congrArg IsFlatMap ((g.diagram.map s).base_map f)).mpr hf)

/-- Chart as a test of the curve site. -/
abbrev grid (c : Context G.Z) : (g.curve res).site.Test :=
  (g.curve res).test (g.origin c) (g.good_chart res c)

@[simp] theorem idx_grid (c) : (g.curve res).idx (g.grid res c) = c := rfl
@[simp] theorem fiber_grid (c) : (g.curve res).fiber (g.grid res c) = g.origin c := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
