module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Venue.VenueStable

/-!
# Arithmetic performances: stability

We allow evaluation by **any** additive functor into an abelian category.
Also one may clip to any set of axes `A`, realizing after restriction of support
(provided one has room on a larger infinite halo-stable set `S`). In that case the
guarantee works for any price schedule coming from a zoom on `A`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} (D : Backdrop C) {p : Site} {Y Z W : Primary}
    (y : p.Admits Y) (z : p.Admits Z) (w : p.Admits W)

universe v u
variable {cat : Type u} [Category.{v} cat] [Abelian cat]

/-- Full performance. -/
theorem stable (hd : D.Standard) (F : QA C ⥤ cat) [F.Additive] :
    StableOn ((D.perform y).post F) (D.rate p) C.model.axes := by
  exact (Venue.full y hd F).stable

/-- Clipped performance, after restriction of support.
Uniformity under changing scale on the retained axes. -/
theorem stable_within_zoom (hd : D.Standard)
    {A S : Set ℝ} (inf : S.Infinite) (incl : S ⊆ C.model.axes) (cl : C.halo S ⊆ S)
    (live : D.live ⊆ S) (axes : A ⊆ S)
    {E : Backdrop C} {r : ℝ} (h : E.Zoom D A r)
    (F : Log.RawOver (C.inBlockQ S) ⥤ cat) [F.Additive] :
    StableOn ((D.perform_over y live axes cl).within.post F) (E.rate p) A := by
  exact (Venue.within y hd inf incl cl live axes h F).stable

theorem stable_within (hd : D.Standard)
    {A S : Set ℝ} (inf : S.Infinite) (incl : S ⊆ C.model.axes) (cl : C.halo S ⊆ S)
    (live : D.live ⊆ S) (axes : A ⊆ S)
    (F : Log.RawOver (C.inBlockQ S) ⥤ cat) [F.Additive] :
    StableOn ((D.perform_over y live axes cl).within.post F) (D.rate p) A :=
  D.stable_within_zoom y hd inf incl cl live axes (r := 1)
    ⟨one_pos, fun _ _ => (one_mul _).symm, fun _ _ => (one_mul _).symm⟩ F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
