module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Sea

/-!
# Arithmetic compact cohomological bounds and top coinvariants
-/
@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel Sea

structure Coinv (p ℓ : ℕ) [Fact p.Prime] where
  finite {F : Coeff p} : Pulls F → LisseMod ℓ F.U → ∀ i, Finite (F.C.H i)
  vanish {F : Coeff p} : Pulls F → LisseMod ℓ F.U → ∀ i, 3 < i → Subsingleton (F.C.H i)
  q {F : Coeff p} : Pulls F → LisseMod ℓ F.U → ((sea F.U).C.H 2 →+ F.C.H 3)
  surj {F : Coeff p} (h : Pulls F) (t) : Surjective (q h t)
  exact {F : Coeff p} (h : Pulls F) (t) :
    Exact (AddMonoidHom.id ((sea F.U).C.H 2) - (act (φk p) F.U).C.H 2) (q h t)
  nat {F M : Coeff p} (f : F.Hom M) (h : Pulls F) (t) (h' : Pulls M) (t') (x) :
    q h' t' ((Sea.map f.U).C.H 2 x) = f.C.H 3 (q h t x)

class CoinvTheory : Prop where
  coinv {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) :
    Nonempty (Coinv p ℓ)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
