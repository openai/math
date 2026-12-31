module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc

/-! Standard array coordinates through a realization. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
open Arith
open scoped Ac

variable {I : Type} {c : Clock I} {R : I → Arith}
  (J : ∀ i, Ribbon (R i).B)
  (X Y : PureWire c)

abbrev stock := (Coordinates.standard J X).arr

/-- Juxtaposition isomorphism on the generic fiber. -/
def stockZip (i : I) :
    IsoA ((stock J X i).gen ⊗ₒ (stock J Y i).gen)
      (stock J (X.tensor Y) i).gen :=
  (R i).gen.iso (shelfMul (J i) X Y i)

namespace Frame.Realization

variable {J}
  {O : Arith} {p : Passage c.U R O} {F : Frame c O.B}
  (r : F.Realization J p)

def stockBridge (X : PureWire c) : Bridge p (stock J X) (F.bun X) :=
  r.bridge (.standard J _)

theorem stock_map (m : X.Mat Y) : (r.stockBridge X).GenMor (r.stockBridge Y)
    (fun i => (R i).gen.map (shelfMap (J i) X Y i (m i))) (O.gen.map (F.map X Y m)) := by
  rw [← r.map (.standard J _) (.standard J _) (fun i => shelfMap (J i) X Y i (m i))
    m (Filter.Eventually.of_forall (fun i j k => shelfMap_spec ..))]
  exact (r.stockBridge X).GenMor_mor (r.stockBridge Y) _

theorem stock_zip :
    ((r.stockBridge X).tensor (r.stockBridge Y)).GenMor (r.stockBridge (X.tensor Y))
      (fun i => (stockZip J X Y i).hom) (O.gen.map (F.mul X Y).hom) := by
  rw [← r.mul (.standard J X) (.standard J Y) (.standard J _)
    (fun i => (shelfMul (J i) X Y i).hom)
    (Filter.Eventually.of_forall (fun i j k => shelfMul_incl ..))]
  exact ((r.stockBridge X).tensor (r.stockBridge Y)).GenMor_mor (r.stockBridge _) _

end Frame.Realization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
