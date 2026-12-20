module

public import OAI.NumberTheory.BSD.C03.ExtD.Costs
public import OAI.NumberTheory.BSD.Cat.SeedRect
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C03.ExtD.Costs

open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed

variable {S : AddSeed} [S.Tensor] {G : Stage} [G.Full] [G.Tensor] [G.TensorFlat]
         [G.TensorVol] {m : S.Model G} [m.Monoidal] (c : Costs m)

/-- Exact grid property on all pairs of expressions. -/
def Grid : Prop :=
  ∀ (x y : S.Obj), (m.rect x y).Grid (c.d x) (c.d y) (c.d (x ⊗ₚ y))

/-- Tilted convolution on all pairs of expressions. -/
def Tilted : Prop :=
  ∀ (x y : S.Obj), (m.rect x y).Tilted (c.d x) (c.d y) (c.d (x ⊗ₚ y))

end OAI.NumberTheory.BSD.C03.ExtD.Costs

open OAI.NumberTheory.ShaFiniteness Stage Function

/-- Helper for passing the characteristic-zero hypothesis along extensions. -/
theorem OAI.NumberTheory.ShaFiniteness.Stage.AddFun.map_unit_injective
    {G D : Stage} [G.Tensor] [D.Tensor] (J : AddFun G D) [J.LExact] [J.Monoidal]
    (h : ∀ n : ℕ, Injective ((n+1) • G.unit.id)) :
    ∀ n : ℕ, Injective ((n+1) • D.unit.id) := by
  intro n
  have : J.unitLink.map J.unitLink ((n+1) • G.unit.id) =
      (n+1) • J.unitLink.map J.unitLink G.unit.id :=
    map_nsmul (AddMonoidHom.mk' _ (J.unitLink.map_add J.unitLink)) _ _
  rw [← J.unitLink.map_id, ← this]
  exact J.unitLink.map_injective J.unitLink (h n)
