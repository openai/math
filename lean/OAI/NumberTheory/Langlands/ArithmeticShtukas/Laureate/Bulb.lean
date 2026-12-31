module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lumen

/-!
# Printed passive paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false

/-- The passive ink path. -/
abbrev neutralIso (g : IsoA X Y) : W.wearing X ≅ W.wearing Y :=
  let i := W.on.iso g
  W.wires.mapIso ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩

abbrev neutral (g : IsoA X Y) := sig (neutralIso W g)

lemma neutral_fits (g : IsoA X Y) :
    Fits (neutral W g) (W.wearing X) (W.wearing Y) :=
  Brand.fits _

lemma neutral_across {a : IsoA V X} {b : IsoA Y Z} {f : W.arr V Y} {g : W.arr X Z}
    (h : f ≫ₐ W.F.map b.hom = W.F.map a.hom ≫ₐ g) :
    Across (neutral W a) (neutral W b) (printWire W f) (printWire W g) := by
  rw [neutral, neutral, across]
  exact (print_seq W f (W.F.map b.hom)).symm.trans
    ((congrArg (printWire W) h).trans (print_seq W (W.F.map a.hom) g))


variable [Db.Law] [W.Sound]

/-- Spectator pixel path with associativity. -/
abbrev bulb (V X Y) (u : Brand (Db W.C).Obj) :=
  neutral W (tAssoc V X Y) * lumen W e V (X ⊗ₒ Y) u

lemma bulb_tick {P Q : (Db W.C).Obj} {u v} {f : P ⟶ Q} {g : Mor Y Z}
    (V) (h : Across u v (printWire W (W.F.map (X ◁ₐ g))) f) :
    Across (bulb W e V X Y u) (bulb W e V X Z v)
      (printWire W (W.F.map ((V ⊗ₒ X) ◁ₐ g))) ((beacon W e V).h.map f) := by
  refine Across.trans (neutral_across W ?_) (lumen_across e V h)
  rw [← W.F.map_aid, W.join_passive, ←W.F.map_seq, ←W.F.map_seq]
  apply congrArg
  simpa only [tMap_aid] using tAssoc_nat (aid V) (aid X) g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
