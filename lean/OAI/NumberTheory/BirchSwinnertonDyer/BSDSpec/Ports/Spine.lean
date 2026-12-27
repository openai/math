module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Survey

/-!
# Using the same short stars in Laurent expansion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open Laurent

/-- Regard a short star as a shape for Laurent expansion, on any
finite chart containing its face (via the injection `axis`).
We specify this trivial operation by its properties. -/
structure Spine (axis : ℕ ↪ ℝ) where
  shape (a : Test) (I : Finset ℝ) : a.face.map axis ⊆ I → Shape I
  face (a I h) : (shape a I h).face = a.face.map axis
  root (a I h) : (shape a I h).root = axis a.root
  wind (a I h i g t) : (shape a I h).wind (axis i) g t = a.wind i t
  wind_off (a I h) {i} : i ∉ Set.range axis → ∀ g t, (shape a I h).wind i g t = 0
  short (a I h) : (shape a I h).Short (1/2)
  ok (a I h) {S} {W : World S} (m : Mode W) : m.Ok (shape a I h)
  mono {a b I h k} : a ≤ b → shape a I h ≤ shape b I k

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
