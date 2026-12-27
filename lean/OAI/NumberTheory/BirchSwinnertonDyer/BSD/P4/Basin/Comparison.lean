module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Stave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Leaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Inscribe


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Rec Rec.Scribe Rect

variable (B : Basin) {C : Type*} [Category.{1} C] [Abelian C]
  (J : Air B.R ⥤ C) [J.Additive]
  {p : Site} {Y : Primary}

/-- The comparison at any cutoff, including its effect on the marking. -/
theorem compares_leaf (y : p.Admits Y)
    {s : Soundings} (h : B.Bout Y s p.S) :
    ∃ f : (B.bundle J y).cone ⟶ ink h.vert (glaze (Air.lee J)),
      (∀ i : ℤ, 0 < i → QuasiIsoAt f i) ∧
      ∀ (m : Marking Y) (e : p.Admits m.E) (_u : p.Admits .unit),
        ∃ x, x ≫ homologyMap (B.bundleMap J y e m.ι).map 1 = (B.leaf J m e).cl ∧
          Writes (P := h.vert) (glaze (Air.lee J)) (h.paint m) (x ≫ homologyMap f 1) := by
  exact compares B J y h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
