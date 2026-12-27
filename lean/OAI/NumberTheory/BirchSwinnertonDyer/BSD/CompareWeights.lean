module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-! Weight-zero growth regime as ordinary tameness. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
open CategoryTheory

variable (C : Type*) [Category C] [Preadditive C] [CostCat C]

abbrev tameSys : TameSys C where
  GoodObj _ _ := True
  GoodMap u _ _ f := Weight u 0 f

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.GoodMap.weight {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {I} {u} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : (tameSys C).GoodMap u f) : Weight u 0 f := h

instance : (tameSys C).Law where
  obj_reindex _ _ := trivial
  obj_mono _ _ := trivial
  obj_empty := trivial
  obj_glue _ _ _ := trivial
  reindex h e := ScaledWeight.reindex h e
  mono h d := ScaledWeight.mono h d
  glue p h k := ScaledWeight.cases p h k
  zero := ScaledWeight.zero
  id _ := ScaledWeight.id
  neg h := ScaledWeight.neg h
  add h k := ScaledWeight.add h k
  comp h k := (ScaledWeight.comp h k).of_le (by simp)
  sum hc h := ScaledWeight.sum hc h
  chain_pos hn _ h := by
    exact (ScaledWeight.chain (b := fun _ _ => 0) hn h).of_le (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
