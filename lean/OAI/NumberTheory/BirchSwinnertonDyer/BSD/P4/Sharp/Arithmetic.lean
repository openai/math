module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stronghold

/-!
# Arithmetic sentinels
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas Env Rect

open _root_.HomologicalComplex HomologicalComplex

variable {p : Site} [fl : Flooring p.cfg] {M : Type}
  {D : Type*} [Category* D] [Abelian D]

section

variable {C : Context} {d : Backdrop C} (h : d.Standard) (w : Swatch p M)

/-- Full arithmetic ink, not clipped. -/
@[instance_reducible]
def whole : Canvas p.cfg M C.model.axes (empty (QA C)) where
  ink := d.ink h w
  sound := ⟨_, d.ready h w _⟩

lemma whole_posts (F : QA C ⥤ D) [F.Additive] :
    Sentinels (((whole h w).apply F).valid .main) C.model.axes :=
  d.sentinels w.main h F

end

variable (B : Basin) (w : Swatch p M) {d : Backdrop B.toContext}
  (h : d.Standard) {A : B.toContext.AxisRegion} {u : Set ℝ}

lemma panel_posts (f : Fits d A u)
    (F : MatP A.ring ⥤ D) [F.Additive] :
    Sentinels ((((w.palette B).panel h f).apply F).valid .main) u := by
  have le := B.toContext.subset_halo A.axes
  exact d.sentinels_within w.main h
    (A.inf.mono le)
    (B.toContext.halo_axes_of A.incl)
    (B.toContext.halo_halo _).le
    (f.live.trans le) (f.axes.trans le) (regionMat A ⋙ F)

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
