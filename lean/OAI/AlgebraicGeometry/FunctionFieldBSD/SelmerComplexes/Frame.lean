module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-!
# Arithmetic and Weil cochain models

`Frame`: an arithmetic complex `ar`, a geometric one `geo` with
geometric Frobenius endomorphism `Φ`, and a restriction map. Strict
commutation is part of the data.

`Frame.W`: the corresponding Weil complex.
`Frame.Good`: arithmetic → Weil is a quasi-isomorphism derived mod
every positive integer.

`Frame.cupMod`: constant-field Bockstein, normalized via Weil.
`Frame.cup`: its projection (an operation raising degree by two).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence

universe u v

namespace OAI.NumberTheory.Transcendence.Cx

/-- Kummer complex: the fiber of multiplication by `n`. -/
abbrev mf (n : ℕ) (X : Cx) := fiber (n • Hom.id X)

def Hom.mf {X : Cx} {Y : Cx} (n : ℕ) (f : X ⟶ₖ Y) : X.mf n ⟶ₖ Y.mf n :=
  fiber.map f f (by ext; simp)

/-- Quasi-isomorphism derived mod n for all n ≠ 0. -/
def Hom.Qmod {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) : Prop :=
  ∀ (n : ℕ) [NeZero n], (f.mf n).Qiso

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

open Cx

structure Frame where
  ar : Cx.{u}
  geo : Cx.{u}
  Φ : geo ⟶ₖ geo
  res : ar ⟶ₖ geo
  comm : Φ.comp res = res

namespace Frame

abbrev W (F : Frame) := Cx.fiber (Hom.id _ - F.Φ)

def hs (F : Frame) : F.ar ⟶ₖ F.W :=
  Cx.fiber.lift F.res (.ofEq (by change F.res - F.Φ.comp F.res = 0; rw [F.comm, sub_self]))

def Good (F : Frame) : Prop := F.hs.Qmod

variable {F : Frame}

/-- Degree +2 constant-field cup operation on cohomology of arithmetic complex,
landing in the arithmetic *Kummer* complex; `hF` Weil comparison assumption.
Both δ are connecting maps for fibers.
 -/
def cupMod (hF : F.Good) (n : ℕ) [NeZero n] {i j : ℤ} (h : i+2=j) :
    F.ar.H i →+ (F.ar.mf n).H j :=
  (AddEquiv.ofBijective _ (hF n j)).symm.toAddMonoidHom.comp
  ((fiber.δ _ (show i+1+1=j by omega)).comp ((fiber.δ _ rfl).comp (F.res.H i)))

def cup (hF : F.Good) (n : ℕ) [NeZero n] {i j : ℤ} (h : i+2=j) :
    F.ar.H i →+ F.ar.H j :=
  ((fiber.π _).H j).comp (cupMod hF n h)

end Frame

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
