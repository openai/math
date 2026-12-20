module

public import OAI.NumberTheory.BSD.C03.ExtD.Costs
public import OAI.NumberTheory.BSD.Cat.SeedWhisker
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed

section
variable {S : AddSeed} [S.Tensor]
         {G : Stage} [G.Full] [G.Tensor] {m : S.Model G} [m.Monoidal]

/-- A variation with the same bound after tensoring on the left by any expression. -/
structure Costs.StableVar (c : Costs m) (x y : S.Obj) (e : m.obj x ≅ₒ m.obj y) (L : ℝ) : Prop
    extends c.Var x y e L where
  tens (z : S.Obj) :
    c.Var (z ⊗ₚ x) (z ⊗ₚ y) (m.tensMapIso (.refl _) e) L

/-- Stability extends to the whiskered variation. -/
theorem Costs.StableVar.whisker {c : Costs m} {x y : S.Obj}
    {e : m.obj x ≅ₒ m.obj y} {L : ℝ} (h : c.StableVar x y e L) (z : S.Obj) :
    c.StableVar (z ⊗ₚ x) (z ⊗ₚ y) (m.tensMapIso (.refl _) e) L := by
  refine ⟨h.tens z, fun w => ?_⟩
  have v := ((c.iso_var (S.associator w z x)).symm).trans
    ((h.tens (w ⊗ₚ z)).trans (c.iso_var (S.associator w z y)))
  rw [zero_add, add_zero, ← m.tensMapIso_refl w z, m.tensMapIso_assoc,
      ← Obj.Iso.trans_assoc, Obj.Iso.symm_trans_self, Obj.Iso.refl_trans] at v
  exact v
end

structure Input where
  S : AddSeed.{2,1}
  G : Stage
  [small : Small.{1} S.Obj]
  [tensorS : S.Tensor]
  [full : G.Full]
  [bounded : G.Bounded]
  [tensor : G.Tensor]
  [flat : G.TensorFlat]
  [tvol : G.TensorVol]
  m : S.Model G
  [monoidal : m.Monoidal]
  cost : Costs m
  gen : m.Generates
  dense (x : S.Obj) : Dense {U | (cost.d x).reg U}
  top_tens (x y : S.Obj) :
    (cost.d (x ⊗ₚ y)).d ⊤ =
      (cost.d x).d ⊤ * (m.obj y).vol + (m.obj x).vol * (cost.d y).d ⊤
  /-- Designated family. -/
  good : S.Obj → Prop
  good_unit : good S.unit
  good_tens {x y} : good x → good y → good (x ⊗ₚ y)
  good_top {x} : good x → (cost.d x).d ⊤ = 0
  good_d {x} : good x → ∀ U, (cost.d x).reg U → (cost.d x).d U ≤ 0
  exists_var (x : S.Obj) :
    ∃ (y : S.Obj) (_ : good y) (e : m.obj x ≅ₒ m.obj y) (L : ℝ), cost.StableVar x y e L
  /-- Arbitrary invertible ranks, for convenient normalization. -/
  inv (r : ℝ) (hr : 0 < r) :
    ∃ X Y : G.Obj, X.vol = r ∧ Nonempty (X ⊗ₒ Y ≅ₒ G.unit)

namespace Input
attribute [instance] small tensorS full bounded tensor flat tvol monoidal

theorem unit_top (I : Input) : (I.cost.d I.S.unit).d ⊤ = 0 :=
  I.good_top I.good_unit

theorem essSmall (I : Input) : I.S.EssSmall := by
  let e := equivShrink.{1} I.S.Obj
  refine ⟨_, e.symm, fun x => ⟨e x, ?_⟩⟩
  rw [e.symm_apply_apply]
  exact ⟨.refl _⟩

end Input
end OAI.NumberTheory.BSD.C03.ExtD
