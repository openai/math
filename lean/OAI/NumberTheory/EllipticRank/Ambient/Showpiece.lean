module

public import OAI.NumberTheory.EllipticRank.Ambient.Rack
public import OAI.NumberTheory.EllipticRank.Rebase.Contract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open scoped OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq

set_option synthInstance.maxSize 4096

instance (v : View) : v.level.Small Quota :=
  Scale.small_hFin (by trop [v.range])
instance : View.high.level.Small Quota :=
  Scale.small_hFin (by trop)
instance : View.mid.level.Small Quota :=
  Scale.small_hFin (by trop)

/-- Grid action estimate. -/
structure ScopeLaw {t : Sheets true} (g : GridMotor t.toChassis) : Prop where
  image_strut {M x y u} :
    t.Scoped u (t.gloss M) → t.Width x → t.Width y → x + u/t.n ≤ₐ[t.sharp.v] y →
    (t.v x).image (g.strut M) ≤ t.v y

abbrev ScopeLaw.action {t : Sheets true} {g : GridMotor t.toChassis} (a : ScopeLaw (t := t) g) :
    GridAction t where
  toGridMotor := g
  den_img _ := by
    change (⊥ : t.C.Zone t.w).image _ ≤ ⊥
    simp
  image_strut := a.image_strut

/-- Raw result, core data for Plates and grid action in both views,
both racks. -/
structure Showpiece (z : Playhouse) where
  liner v r : Liner true (z.chassis v r)
  printing v r : Printing ⟨z.chassis v r, liner v r⟩
  scope v r : ScopeLaw (t := ⟨z.chassis v r, liner v r⟩) (z.gridMotor v r)
  pages' v r : Pages ⟨⟨z.chassis v r, liner v r⟩, printing v r⟩
  plus' v r : PlusPage ⟨⟨z.chassis v r, liner v r⟩, printing v r⟩

namespace Showpiece

variable {z : Playhouse} (b : Showpiece z) (v : View) (r : Rack)

abbrev plates : Plates true :=
  ⟨⟨z.chassis v r, b.liner v r⟩, b.printing v r⟩

-- Prevent discrimination tree from indexing settings projections.
instance pages : Pages ⟨no_index ((b.plates v r).toSheets), b.printing v r⟩ := b.pages' v r

instance plus : PlusPage ⟨no_index ((b.plates v r).toSheets), b.printing v r⟩ := b.plus' v r

abbrev grid : GridAction (b.plates v r).toSheets :=
  (b.scope v r).action

structure Ready : Prop where
  canopy v r : Canopy (b.grid v r) StageSize.rolls
  sale v r : (b.plates v r).Sale
  watered : Watered (b.plates .mid .big)

example : Legal (b.plates v r).v := by legal
example : Legal (b.plates .mid .big).v := by legal
example : Pages (b.plates v r) := inferInstance
example : Pages (b.plates .high .solo) := inferInstance
example : Legal (@Plates.bill _ (b.plates .high .big) Quota inferInstance) := by legal

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
