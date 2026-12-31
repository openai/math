module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CutCompare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Hub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Relax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

namespace Cut
open Bunch

universe w
variable {g} {n : ℕ}

local notation "F" => g.curve false
local notation "b" => Bunch.double G.Z n
local notation "L" => Bunch.column (Bunch.double G.Z n) (left G.Z)
local notation "R'" => Bunch.column (Bunch.double G.Z n) (right G.Z)
local notation "U" => free G.Z n

/-- Cluster agreement after doubling, for use with the cluster-kernel criterion. -/
theorem contact_pair [(g.curve false).TubeLaw]
    {X : (F).site.Test} {s t : (F).idx X ⟶ U}
    (ha : (F).Agree true X s t) (h) (i j : Fin (b).c.n) (he : (b).idx i = (b).idx j) :
    (F).Contact X ((Bunch.pair s t h).label i) ((Bunch.pair s t h).label j) := by
  let r := Bunch.pair s t h
  have e := (F).rel_equiv X
  have k (i : Fin (b).c.n) : (F).Rel X (s.label ((b).idx i)) (r.label i) := by
    induction i using double_cases with
    | hleft i =>
      rw [idx_left]
      have hr : r.label (left G.Z i) = s.label i := Fin.append_left ..
      rw [hr]
      exact e.refl _
    | hright i =>
      rw [idx_right]
      have hr : r.label (right G.Z i) = t.label i := Fin.append_right ..
      rw [hr]
      exact ha i
  apply (F).rel_iff.mp
  exact e.trans (e.symm (k i)) (by rw [he]; exact k j)

variable (Q : g.Cut (Bunch.double G.Z n).c)
variable [(g.curve false).TubeLaw]

theorem equal_of_double
    (h : Q.ker = g.clusterIdeal b)
    {P : ((F).stage true U).Testᵒᵖ ⥤ Type w}
    {x : SAt P (g.board false true U)}
    (hx : ∀ m, rsec P (g.boardRow m) x = x)
    (p : g.Plan L) (q : g.Plan R')
    (hcut : rsec P (Q.spoke h idx_left p) x = rsec P (Q.spoke h idx_right q) x)
    {X : ((F).stage true U).Test}
    (f f' : X ⟶ g.board false true U)
    (hs : ∀ i, ((F).idx ((F).under X)).part.r
       (((F).stepOf f).label i).leg (((F).stepOf f').label i).leg) :
    rsec P f x = rsec P f' x := by
  refine Q.equal_of_cut (u := L) hx (Q.meld_column h idx_right) (p := p) (q := q) hcut f f'
    (Bunch.pair _ _ hs) (pair_left ..) (pair_right ..) ?_
  intro a ha
  rw [h, clusterIdeal_le_ker_iff, ha]
  exact contact_pair (g.agree_board f f') hs

/-- To construct a section on the curve in the restricted topos, starting from a
section on the board in the unrestricted topos, it suffices to check equality on
rows and on the one pair of projections (for any placement) from the double clustered
tube chart. For `hempty`, can use `subsingleton_at_empty` if the coefficients form a sheaf. -/
theorem descends_double
    (h : Q.ker = g.clusterIdeal b) (hplay : g.Playable)
    {P : ((F).stage true U).Testᵒᵖ ⥤ Type w}
    (hempty : ∀ X, [Subsingleton X.base.unop] → Subsingleton (SAt P X))
    {x : SAt P (g.board false true U)}
    (hx : ∀ m, rsec P (g.boardRow m) x = x)
    (p : g.Plan L) (q : g.Plan R')
    (hcut : rsec P (Q.spoke h idx_left p) x = rsec P (Q.spoke h idx_right q) x) :
    Descends (X := g.board true true U) ((g.relaxStage true U).functor.op ⋙ P) x := by
  let T := g.relaxStage true U
  apply descends_of_equal (fun X => ⟨g.hit X⟩)
  intro X f f'
  cases subsingleton_or_nontrivial X.base.unop
  · exact (hempty (T.obj X)).allEq _ _
  refine Q.equal_of_double h hx p q hcut (T.map f) (T.map f') ?_
  intro i
  have e := (F).rel_iff.mp (g.agree_board (res := false) (T.map f) (T.map f') i)
  exact g.part_of_contact hplay (X := (g.curve true).under X) e

end Cut
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
