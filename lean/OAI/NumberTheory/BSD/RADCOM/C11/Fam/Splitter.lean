module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Edge
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GenInv
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Manifold

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG CategoryTheory C11EC

variable {I : Type}

/-- The rowwise projection onto a column. -/
def pick (w : I → Fin 2 → ℤ) : mp (I × Fin 2) ⟶ mp I :=
  axes fun i => w i 0 • axis (i, 0) + w i 1 • axis (i, 1)

theorem pick_axis (w : I → Fin 2 → ℤ) (i) :
    pick w ≫ axis i = w i 0 • axis (i, 0) + w i 1 • axis (i, 1) := rfl

namespace Spot

namespace Edge
variable {k : Type} [Field k] {X Y : Space k} {P : Spot X} {π : X ⟶ Y}

/-- Units from an edge. -/
def units (e : P.Edge π) : Set P.A :=
  Set.range (fun u : e.spot.Aˣ => e.map.φ u)

theorem units_are {e : P.Edge π} {a} (h : a ∈ e.units) : IsUnit a := by
  obtain ⟨u, rfl⟩ := h
  exact u.isUnit.map _

end Edge

/-- Edge decomposition along pairs of columns.

Edge purity at a probe is expressed by `P.Pure c F (s.edge w)`
for primitive rows w transverse to the probe. We use the generation
law regardless of purity. -/
structure Splitter (P : Spot (mp (I × Fin 2))) where
  edge (w : I → Fin 2 → ℤ) : P.Edge (pick w)
  gen {u v : I → Fin 2 → ℤ} :
    (∀ i, IsUnit (u i 0 * v i 1 - u i 1 * v i 0)) →
    GenInv ((edge u).units ∪ (edge v).units)

end Spot
end OAI.NumberTheory.BSD.RADCOM.C11
