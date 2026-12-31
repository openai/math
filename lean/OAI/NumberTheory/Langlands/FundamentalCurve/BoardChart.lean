module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


universe i w
namespace Frame
variable {k Z : Type} [CommRing k] [Group Z]
variable (F : Frame k Z) {sep : Bool} {c : Context Z} {ι : Type i}
variable {A : (F.P.obj c).Test} {row : ι → (A ⟶ A)}

/-- Lift along a fixed label has connected fiber. -/
theorem relatedLifts_home (H : RowChart row)
    {X : (F.stage sep c).Test} {ha}
    (f g : X ⟶ F.home sep A ha) (h : F.stepOf f = F.stepOf g) :
    RelatedLifts (fun i => F.homeMap (row i)) f g := by
  let s := F.stepOf g
  have hs : F.Agree sep (F.under X) (F.label X) s := F.agree_home g
  obtain ⟨a, ha'⟩ := F.exists_toHome hs f h
  obtain ⟨b, hb'⟩ := F.exists_toHome hs g rfl
  rw [ha', hb']
  clear ha' hb'
  induction H.connected a b with
  | rel _ _ h =>
    obtain ⟨i, rfl⟩ := h
    exact .rel _ _ ⟨i, (F.toHome_comp_homeMap hs ha ha _ (row i)).symm⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem rowChart_home (H : RowChart row) (ha : F.good A) :
    RowChart (fun i => F.homeMap (row i) : ι → (F.home false A ha ⟶ F.home false A ha)) where
  reaches _ := (H.reaches _).map (F.arrive)
  connected f g := F.relatedLifts_home H f g ((F.stepOf_home f).trans (F.stepOf_home g).symm)

theorem final_eval (H : RowChart row) (ha : F.good A) : (F.eval c).functor.Final :=
  let i := asIso (F.evalHome ha)
  H.final _ (S := F.home false A ha) i
    (fun j => ⟨F.homeMap (row j), F.evalHome_nat ha ha (row j)⟩)
    (F.rowChart_home H ha).reaches

end Frame

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Sites CategoryTheory

theorem Record.Chart.rowChart {k : Type} [CommRing k] {κ : Cardinal}
    (X : Record.Chart κ (Aff k)) : RowChart X.step where
  reaches a := ⟨Record.Chart.toChart a⟩
  connected f g := .trans _ _ _ (.symm _ _ (Record.Chart.connected f)) (Record.Chart.connected g)

namespace Game

universe w
variable {k : Type} [Field k] {G : Ground} (g : Game G k)
variable {res sep : Bool} {c : Context G.Z}
local notation "F" => g.curve res

/-- For fixed lift labels, connectedness by row moves. -/
theorem relatedLifts_board
    {X : ((F).stage sep c).Test} (f g' : X ⟶ g.board res sep c)
    (h : (F).stepOf f = (F).stepOf g') :
    RelatedLifts g.boardRow f g' :=
  (F).relatedLifts_home (g.stage c).recordChart.rowChart f g' h

theorem rowChart_board (res : Bool) (c : Context G.Z) :
    RowChart (g.boardRow (c := c) (res := res) (sep := false)) :=
  (g.curve res).rowChart_home (g.stage c).recordChart.rowChart (g.good_chart res c)

/-- Evaluation preserves sections by finality. -/
instance : ((F).eval c).functor.Final :=
  (F).final_eval (g.stage c).recordChart.rowChart (g.good_chart res c)

section
variable {P : ((g.curve res).stage sep c).Testᵒᵖ ⥤ Type w}

theorem injective_board :
    Function.Injective (fun s : P.sections => gsec s (g.board res sep c)) :=
  gsec_injective (fun X => ⟨g.hit X⟩)

variable {x : SAt P (g.board res sep c)}

theorem board_equal (hx : ∀ r, rsec P (g.boardRow r) x = x)
    {X : ((F).stage sep c).Test} (f g' : X ⟶ g.board res sep c)
    (h : (F).stepOf f = (F).stepOf g') :
    rsec P f x = rsec P g' x :=
  (g.relatedLifts_board f g' h).equal hx

end

/-- Unseparated curve: the terminal object in the slice is the colimit of the row action.
Here stated via the universal property, on all presheaves (a fortiori sheaves).
See also `injective_board`. -/
theorem board_descends_iff
    {P : ((F).stage false c).Testᵒᵖ ⥤ Type w} {x : SAt P (g.board res false c)} :
    Descends P x ↔ ∀ r, rsec P (g.boardRow r) x = x :=
  (g.rowChart_board res c).descends_iff

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve
