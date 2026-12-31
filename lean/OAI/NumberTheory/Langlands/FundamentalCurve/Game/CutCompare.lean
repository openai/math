module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.BoardChart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

universe w

namespace Cut

variable {g} {c d : Context G.Z} (Q : g.Cut c)
local notation "F" => g.curve false

/-- A comparison on one cut suffices, whenever a pair factors through its labels. -/
theorem equal_of_cut
    {P : ((F).stage true d).Testᵒᵖ ⥤ Type w}
    {x : SAt P (g.board false true d)}
    (hx : ∀ m, rsec P (g.boardRow m) x = x)
    {u v : c ⟶ d} (h : Q.Meld u v) {p : g.Plan u} {q : g.Plan v}
    (hcut : rsec P (Q.arrow p (Q.refl u)) x = rsec P (Q.arrow q h) x)
    {X : ((F).stage true d).Test}
    (f f' : X ⟶ g.board false true d)
    (r : (F).idx ((F).under X) ⟶ c)
    (h₁ : r ≫ u = (F).stepOf f)
    (h₂ : r ≫ v = (F).stepOf f')
    (hr : ∀ a : (F).under X ⟶ g.grid false c, (F).subst a = r →
      Q.ker ≤ RingHom.ker (coeff (baseMap a))) :
    rsec P f x = rsec P f' x := by
  have hu : (F).Agree true ((F).under X) ((F).label X) (r ≫ u) := by
    rw [h₁]
    exact (F).agree_home f
  obtain ⟨k, hk⟩ := Q.exists_into r hr hu
  rw [g.board_equal hx f (k ≫ Q.arrow p (Q.refl u)),
      g.board_equal hx f' (k ≫ Q.arrow q h), rsec_comp, rsec_comp, hcut]
  · rw [Frame.stepOf_comp, stepOf_arrow, hk, h₂]
  · rw [Frame.stepOf_comp, stepOf_arrow, hk, h₁]

end Cut

variable {res : Bool} {c : Context G.Z}

theorem agree_board {X : ((g.curve res).stage true c).Test}
    (f f' : X ⟶ g.board res true c) :
    (g.curve res).Agree true ((g.curve res).under X)
      ((g.curve res).stepOf f) ((g.curve res).stepOf f') :=
  let e := (g.curve res).agree_equiv (c := c) true ((g.curve res).under X)
  e.trans (e.symm ((g.curve res).agree_home f)) ((g.curve res).agree_home f')

namespace Cut
variable {g}
local notation "F" => g.curve false
local notation "U" => free G.Z 1
local notation "B" => free G.Z 2
local notation "π₀" => Label.toOne (coord (free G.Z 2) 0)
local notation "π₁" => Label.toOne (coord (free G.Z 2) 1)

variable (Q : g.Cut (free G.Z 2))

theorem meld_pair (h : Q.ker = g.seam ((B).coord 0) ((B).coord 1)) :
    Q.Meld π₀ π₁ :=
  Q.meld_of_le fun _ => le_of_eq h.symm

/-- Full unary descent in the unrestricted topos via the (unclustered) tube chart. -/
theorem descends_unary [(g.curve false).TubeLaw]
    (h : Q.ker = g.seam ((B).coord 0) ((B).coord 1))
    {P : ((F).stage true U).Testᵒᵖ ⥤ Type w}
    {x : SAt P (g.board false true U)}
    (hx : ∀ m, rsec P (g.boardRow m) x = x)
    (p : g.Plan π₀) (q : g.Plan π₁)
    (hcut : rsec P (Q.arrow p (Q.refl _)) x = rsec P (Q.arrow q (Q.meld_pair h)) x) :
    Descends P x := by
  apply descends_of_equal (fun X => ⟨g.hit X⟩)
  intro X f f'
  refine Q.equal_of_cut hx (Q.meld_pair h) hcut f f'
    (pair (((F).stepOf f).label 0) (((F).stepOf f').label 0)) ?_ ?_ ?_
  · apply hom_ext
    intro i
    rw [Subsingleton.elim i 0, comp_label, Label.toOne_label, Subst.pull_coord]
    rfl
  · apply hom_ext
    intro i
    rw [Subsingleton.elim i 0, comp_label, Label.toOne_label, Subst.pull_coord]
    rfl
  intro a ha
  rw [h, seam_le_ker_iff, ha, Subst.pull_coord, Subst.pull_coord]
  exact (F).rel_iff.mp (g.agree_board f f' 0)

end Cut
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
