module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dusk.Lit

/-!
# An illuminated shelf

Choose a pantry for unary slots with handled geometry; we can do so
using a chronicle endorsed for duty at Twilight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance

open LatticeModifications Moray Filigree Wall FieldSetup

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  (g : Config F) (l : g.setup.Scope p)

namespace Shelf
open AG AG.Space

variable {g l}
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [Orientation l.ground.k]
    [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
    [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
    [TileOrientation p.val l.ground.k g.n g.setup.Emb]
    [WTProgram (l.roster Unit)] [ChartChow l.ground.k]
    [HaveLocale]

structure Illuminated (s : Shelf g l) (r : Reservoir) : Prop extends s.Prepared r where
  lit : Dusk.Lit s.k r

lemma illuminate [HaveRadial] (m : Menu (g.arcRise l)) {r : Reservoir}
    (existsLit : ∃ k : Dusk g l, k.Lit r) :
    ∃ s : Shelf g l, s.Illuminated r := by
  obtain ⟨Y, h⟩ := assortment m
  obtain ⟨k, lit⟩ := existsLit
  exact ⟨⟨k, Y⟩, h k lit.festival.tour lit.festival.ready, lit⟩

end Shelf
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance
