module

public import OAI.NumberTheory.Langlands.BlochKato.Section.IntFam
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Family lattice extensions (for corner calculations)

These only need an embedding of *principal divisors*. No compatibility with
nonprincipal scalar cuts required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

variable {D E : DivSys}

/-- Map of fractional families along a principal-divisor inclusion. -/
structure Extension (j : D.pr →+ E.pr) (F : Fam D) (G : Fam E) where
  hom : CompleteLatticeHom F G
  free : hom (F.scalar 0) = G.scalar 0
  cut (p x) : hom (F.cut p x) = G.cut (j p) (hom x)
  ell (w x y) : G.ell w (hom x) (hom y) = F.ell w x y

/-- Integral-family input version. -/
structure IntExtension (j : D.pr →+ E.pr) (A : IntFam D) (B : IntFam E) where
  hom : CompleteLatticeHom A B
  cut {p} (hp : 0 ≤ p) (x) : hom (A.cut p x) = B.cut (j p) (hom x)
  ell (w x y) : B.ell w (hom x) (hom y) = A.ell w x y

/-- Result statement: lift integral extensions to fractions. -/
def HasExtLifts : Prop :=
  ∀ {D E} {A : IntFam D} {B : IntFam E} {F : Fam D} {G : Fam E}
    {j : D.pr →+ E.pr} (I : Hull A F) (J : Hull B G),
    Monotone j → (∀ q, ∃ p, j p ≤ q) → (∀ p, E.deg (j p) = D.deg p) →
    ∀ e : IntExtension j A B, ∃ f : Extension j F G,
      ∀ x, f.hom (I.inc x) = J.inc (e.hom x)

attribute [simp] Extension.free Extension.cut Extension.ell IntExtension.ell

variable {F : Fam D} {G : Fam E} {j : D.pr →+ E.pr} (f : Extension j F G)

@[simp] theorem Extension.le_iff {x y} : f.hom x ≤ f.hom y ↔ x ≤ y :=
  ⟨fun h => F.reflect fun w => by rw [← f.ell]; exact (G.ell w).zero h,
    fun h => OrderHomClass.mono f.hom h⟩

theorem Extension.injective : Function.Injective f.hom :=
  fun _ _ h => le_antisymm (f.le_iff.mp h.le) (f.le_iff.mp h.ge)

end OAI.NumberTheory.Langlands.BlochKato.Section
