module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Rails

/-!
Geometry of a grid frame in a complete length category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I]

/-- Reset cell sizes up to equality, leaving cuts unchanged. -/
def Geometry.setC (D : Geometry I X) (c : I → ℝ) (h : D.c = c) : Geometry I X :=
  { D with
    c
    pos := h ▸ D.pos
    cut_cell := h ▸ D.cut_cell
    mass := h ▸ D.mass }

variable [Length.Complete C] {G : Grid (End X)}

lemma exists_geometry (F : G.Frame I) :
    ∃ D : Geometry I X, D.c = (fun i => G.size (F.kind i)) ∧
      ∀ m i a, D.proj m (high (ax i) a) = (F.track i).high (m i) a := by
  exact assemble_frame F

/-- Geometry attached to a frame. The cell widths are by definition the sizes
of the corresponding kinds. -/
def Grid.Frame.geo (F : G.Frame I) : Geometry I X :=
  (exists_geometry F).choose.setC _ (exists_geometry F).choose_spec.1

lemma Grid.Frame.proj_ax (F : G.Frame I) (m i a) :
    F.geo.proj m (BSD.P3.Radial.high (ax i) a) = (F.track i).high (m i) a :=
  (exists_geometry F).choose_spec.2 m i a

lemma Grid.Frame.scale_track (F : G.Frame I) (i) :
    (F.track i).scale = F.geo.c i := G.scale_rail ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
