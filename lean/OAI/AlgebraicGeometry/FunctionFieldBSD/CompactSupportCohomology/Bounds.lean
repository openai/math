module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Sea

/-!
# Cohomological bounds on the geometric Laurent line
-/
@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel Sea

structure Bounds (p ℓ : ℕ) [Fact p.Prime] : Prop where
  finite (j : ℕ) {A : AbSh.{1,0} (EtSite (Sp (Gg p)))} :
    LisseMod (ℓ^j) A → ∀ i, Finite (A.H i)
  zero (j : ℕ) {A : AbSh.{1,0} (EtSite (Sp (Gg p)))} :
    LisseMod (ℓ^j) A → ∀ i, i ≠ 0 → i ≠ 1 → Subsingleton (A.H i)
  compact_finite (j : ℕ) {A} :
    LisseMod (ℓ^j) A → ∀ i, Finite (((C p).pack A).C.H i)
  compact_zero (j : ℕ) {A} :
    LisseMod (ℓ^j) A → ∀ i, i ≠ 1 → i ≠ 2 → Subsingleton (((C p).pack A).C.H i)
  right : ((C p).hc 2).Right ℓ

class BoundsTheory : Prop where
  bounds {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) : Bounds p ℓ

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
