module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.Dense.GridOps
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Obj
set_option synthInstance.maxSize 4096

/-- A one-ended commuting symmetry (not necessarily invertible!).
Clean on all widths and intertwining the required arithmetic operations.
We'll build one per scalar and per gate, including invalids. -/
structure Jam (z : Plates true) (g : GridAction z.toSheets) where
  op {x} : z.Width x → z.V x ⟶ₕ z.V x
  legal_op : Legal (@op)
  clean {x} (hx : z.Width x) : z.height (op hx).graph.zone = 0
  strut {x y M} (hx : z.Width x) (hy : z.Width y)
    (h : Descends (z.V x) (z.V y) (g.strut M)) :
    h.hom.Links (op hx) (op hy)
  ev {s x} (hs : z.Live s ∨ z.Extra s) (hx : z.Width x) (hy : z.Width s.mu) :
    (z.ev s x).Links (op hx) (op hy)
  br {s A} (hs : z.Live s) (ha : z.CheapB A) :
    (z.br s A).Links (op hs.mu) (op hs.mu)

attribute [legal] Jam.legal_op

namespace Jam
variable {z : Plates true} {g : GridAction z.toSheets} (j : Jam z g)

abbrev first : z.V 1 ⟶ₕ z.V 1 := j.op (by trop)

theorem live_ev {s x} (hs : z.Live s) (hx : z.Width x) :
    (z.ev s x).Links (j.op hx) (j.op hs.mu) :=
  j.ev (.inl hs) hx _

theorem vx [SectionPage z] {x y A} (h : z.Pass x y A) :
    (z.vx x y A).Links (j.op h.left) (j.op h.right) := by
  have d := z.vx_desc h
  rw [← g.strut_table h.ok] at d
  obtain ⟨p,e⟩ := d
  rw [e]
  exact j.strut _ _ p

end Jam
end OAI.NumberTheory.RankCircuits.Square
