module
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

/-!
# Strong morphisms

In addition to being strict morphisms of coherent categories, these
preserve all transforms with tilts. We test on tilts expressed as finite
lists of penalties. No places mentioned.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable (W V : Coh) [W.Strict] [V.Strict]

/-- Strong morphism. -/
structure Strong extends W.Map V where
  P_fin {A} (h : W.Bundle A) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
    (V.D (c.ob A)).P (p.map g.cut) t = (W.D A).P p t

namespace Strong

abbrev changeG {W V : Coh} [W.Strict] [V.Strict] (F : Strong W V) (g : W.G.Map V.G)
    [g.Total] [g.PP] [g.Sym] [g.Strict]
    (h : F.toMap.Over g) : Strong W V where
  toMap := F.toMap.changeG g h
  P_fin {A} ha _ p t nn le :=
    show (V.D (F.c.ob A)).P (p.map g.cut) t = _ from by
      rw [← funext h.cut]
      exact F.P_fin ha p t nn le

/-- Builder criterion. Give a generic functor, and a relation identifying
a supply of old bundles with intended images. It suffices to check the
pressure condition on related bundles. -/
structure Builder (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
    (R : W.C.Ob → V.C.Ob → Prop) : Prop where
  rk (X) : (g.ob X).rk = X.rk
  bundle {A A'} : R A A' → W.Bundle A ∧ V.Bundle A'
  η {A A'} : R A A' → V.η.ob A' = g.ob (W.η.ob A)
  one : R 1 1
  mul {A A' B B'} : R A A' → R B B' → R (A * B) (A' * B')
  plus {A A' B B'} : R A A' → R B B' → R (A ⊞ B) (A' ⊞ B')
  ess {A} : W.Bundle A → ∃ B B' f, R B B' ∧ (f :ₒ B ⟶ A) ∧ f.Iso
  P_fin {A A'} (h : R A A') {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
    (V.D A').P (p.map g.cut) t = (W.D A).P p t

/-- Strong builder theorem (assuming this decouples the abelian-envelope
proof dependency). -/
class BuildTheory : Prop where
  build {W V : Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric]
    {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict] {R} :
    Builder W V g R → ∃ F : Strong W V, F.toMap.Over g ∧
      ∀ ⦃A A'⦄, R A A' → F.c.ob A = A'

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
