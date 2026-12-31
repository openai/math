module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Unrestricted

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

/-- Relax the test restriction on the core site. -/
@[implicit_reducible] def relax : DisplayMap (g.curve true).site (g.curve false).site :=
  (g.curve true).allow

/-- Relax on a stage. -/
@[implicit_reducible] def relaxStage (sep : Bool) (c : Context G.Z) :
    DisplayMap ((g.curve true).stage sep c) ((g.curve false).stage sep c) :=
  (g.curve true).allowStage sep c

instance : IsSiteMap g.relax :=
  inferInstanceAs (IsSiteMap (g.curve true).allow)

set_option backward.isDefEq.respectTransparency.types false in
instance (sep c) : IsSiteMap (g.relaxStage sep c) :=
  inferInstanceAs (IsSiteMap ((g.curve true).allowStage sep c))

@[simp] theorem relax_grid (c) : g.relax.obj (g.grid true c) = g.grid false c := rfl

@[simp] theorem relaxStage_board (sep c) :
    (g.relaxStage sep c).obj (g.board true sep c) = g.board false sep c := rfl

/-- On a nonempty restricted test, tube-related labels are in the same cluster. -/
theorem part_of_contact (h : g.Playable)
    {X : (g.curve true).site.Test} [Nontrivial X.base.unop]
    {i j} (hc : (g.curve true).Contact X i j) :
    ((g.curve true).idx X).part.r i.leg j.leg := by
  by_contra hn
  obtain ⟨d, hd, hr⟩ := (g.curve true).ok X h (pair i j) hn (.single 1 0)
  change d ∈ (g.curve true).contactIdeal X i j at hd
  rw [hc] at hd
  exact (show IsRegular (R := X.base.unop) d from hr).ne_zero hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
