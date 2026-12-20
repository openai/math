module

public import OAI.NumberTheory.BSD.C03.ExtD.Costs
public import OAI.NumberTheory.BSD.C09.Chart.Defs
import OAI.NumberTheory.BSD.Cat.SeedDist

/-!
# Costs give a chart

The pair structure of the palette is provided by products in the seed.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped OAI.NumberTheory.ShaFiniteness.AddSeed

variable {S : AddSeed.{2,_}} {G : Stage}

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model
variable (m : S.Model G)

/-- The palette of a model of a seed. -/
abbrev palette : Palette G where
  Expr := S.Obj
  obj := m.obj
  pair := S.prod
  pairIso := m.prodIso

theorem palette_swap (x y : S.Obj) :
    m.palette.swapIso x y = m.mapIso (S.prodComm x y) := by
  rw [m.mapIso_prodComm]
  rfl

theorem palette_assoc (x y z : S.Obj) :
    m.palette.assocIso x y z = m.mapIso (S.prodAssoc x y z) :=
  (m.mapIso_prodAssoc x y z).symm

theorem palette_graph (x y : S.Obj) (f : x ⟶ₚ y) :
    m.palette.graph x y (m.map f) = (m.mapIso (S.shear f)).cut (m.prodCut ⊤ ⊥) := by
  ext p
  obtain ⟨p,rfl⟩ := (m.mapIso (S.shear f)).surjective p
  change _ ∈ (m.prodIso x y).cut.symm (m.map f).graph ↔ _
  rw [Obj.Iso.cut_symm, Obj.Iso.mem_cut, Obj.Iso.symm_symm, m.mapIso_shear_apply,
      Obj.Hom.mem_graph, Obj.Iso.apply_mem_cut, m.mem_prodCut]
  simp [prodIso_apply]

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

namespace OAI.NumberTheory.BSD.C03.ExtD.Costs
variable [G.Full] {m : S.Model G} (c : Costs m)

theorem graph (x y : S.Obj) (f : x ⟶ₚ y) :
    (c.d (S.prod x y)).extd (m.palette.graph x y (m.map f)) = (c.d x).extd ⊤ := by
  rw [m.palette_graph, Obj.Iso.cut_eq_map, c.iso, c.prod, Degree.extd_bot, add_zero]

/-- The chart associated to costs on a model. -/
def chart : Chart m.palette where
  d := c.d
  add _ _ := c.prod
  diag x := (m.map_id x) ▸ c.graph x x (S.id x)
  swap x y U := by rw [m.palette_swap]; exact c.iso _ U
  assoc x y z U := by rw [m.palette_assoc]; exact c.iso _ U

theorem chart_closed : c.chart.Closed := c.closed

/-- Each seed arrow is integral. -/
theorem integral (x y : S.Obj) (f : x ⟶ₚ y) :
    c.chart.Integral x y (m.map f) := c.graph x y f

end OAI.NumberTheory.BSD.C03.ExtD.Costs
