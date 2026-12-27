module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index

/-!
Encoding a pencil for internal arithmetic. The slot registry
(`Tickets`, or `Ordinary.Album`) sets up a bijection on slots, modulo
`Slot.Same`: it assigns to each slot a geometric encoding (including
point bijection) and an internal repetition index. See `Pencil/Spread.lean`,
`Matchbook` for the construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

abbrev Pencil.Encoding (P : Pencil) := P2.GPencilData P.bar P.line (P.z 0) (P.z 1)

namespace Pencil.Encoding

variable {P : Pencil} (G : P.Encoding)

abbrev model := G.P
theorem geom : G.model.IsGeom := G.isGeom
theorem degree : G.model.deg = P.deg := by
  exact_mod_cast G.deg_eq.trans P.deg_eq.symm

def ticket {s : Slot} (G : s.P.Encoding) (n : ℕ) : P2.PencilSlot :=
  ⟨G.model, G.geom.coded, s.a, s.pos, n⟩

end Pencil.Encoding

namespace Ordinary

structure Album where
  page (s : Slot) : s.P.Encoding
  tag : Slot → ℕ
  exact (s t) : (page s).ticket (tag s) = (page t).ticket (tag t) ↔ s.Same t
  hits (v : P2.PencilSlot) : v.P.IsGeom → ∃ s, (page s).ticket (tag s) = v

namespace Album

variable (M : Album)

abbrev slot (s : Slot) := (M.page s).ticket (M.tag s)
abbrev mark (s : Slot) : s.P.Point ≃ (M.slot s).P.Point := (M.page s).points

theorem aperture (s : Slot) : (M.slot s).a = s.a := rfl

end Album
end Ordinary

abbrev Tickets := Ordinary.Album

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
