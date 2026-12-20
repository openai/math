module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Block
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stencil
public import OAI.NumberTheory.HeckeWeil.Flats.Sort

/-! Circuit library instances for the planner types. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Circuit

-- choose the canonical Fin representation
scoped instance : Bus (ZMod 2) := inferInstanceAs (Bus (Fin 2))

scoped instance : Finite (Pin (ZMod 2)) := inferInstanceAs (Finite (Pin (Fin 2)))

lemma width_bit : width (ZMod 2) = 1 := by
  change width (Fin 2) = 1
  oom

variable (a : Alphabet)

/-- Bus when working with abstract alphabets as data (site, direction etc.). Not intended to
coincide with other buses that may exist on a concrete realization type. In particular
be careful about using gate bounds across alphabet instantiation; e.g. the socket
alphabet which is changed to an explicit product at a layer transition is used for
indexing, not encoded here. -/
instance : Bus a.ty := .equiv (Finite.equivFin a.ty)

instance : Finite (Pin a.ty) := inferInstanceAs (Finite (Pin (Fin (Nat.card a.ty))))

@[oom_hint] lemma width_alpha : width a.ty = Nat.clog 2 (Nat.card a.ty) := by
  change width (Fin (Nat.card a.ty)) = _
  oom

variable (g : Shape) (k : ℕ) (D D' B X H : Type)
  [Finite D] [Finite D'] [Bus D'] [Finite (Pin D')]
  [Finite B] [Bus B] [Finite (Pin B)]
  [Finite X] [Bus X] [Finite (Pin X)]
  [Bus H] [Finite (Pin H)]

derive_bus Frame D B X only finite
derive_bus Layout g k D only finite
derive_bus Routes g k D D' only finite

set_option synthInstance.maxSize 512 in -- `Finite` for pins
derive_bus Local g k D D' H only finite
derive_bus Plan g k D D' B X only finite
derive_bus Pattern g k D D' B X only finite

end OAI.NumberTheory.HeckeWeil.Flats.Press.Circuit
