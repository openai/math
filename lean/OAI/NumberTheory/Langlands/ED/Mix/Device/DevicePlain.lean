module

public import OAI.NumberTheory.Langlands.ED.Mix.Deck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Cylinder reduction for the plain case, no rationality needed -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix.Device

open ArithmeticIntersections Arith
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {R S : Arith}

section

variable (F : TFun W R.B)

def unplug (X : R.Bundle) : IsoA (X.inB ⊗ₒ F (tUnit W)) X.inB :=
  R.isoObj (F.dropWire _)

def bare (X : R.Bundle) : IsoA (fore F X (tUnit W)) X.gen :=
  R.gen.iso (unplug F X)

def plug (X X' : R.Bundle) (r : RelA X.gen X'.gen) :=
  (bare F X).hom.asRel ≫ᵣ r ≫ᵣ (bare F X').inv.asRel

variable {F} {G : TFun W S.B} {m : AddMap R S} {M : m.Mover F G} (h : M.Coh)

theorem bare_gate (X : R.Bundle) :
    (gate h.toValid (unplug G (m.bundle X))).hom = m.g.map (bare F X).hom := by
  let Xw := X.tensor (F.bundle (tUnit W))
  let Y := m.bundle X
  let Yw := Y.tensor (G.bundle (tUnit W))
  change (m.bundle Xw).map Yw (M.app X.obj (tUnit W)) ≫ₐ Yw.map Y (G.dropWire _).hom =
    m.g.map (Xw.map X (F.dropWire _).hom)
  rw [Bundle.map_seq_map, ← m.bundle_map, h.unit]
  rfl

theorem bare_plug (X X' : R.Bundle) (r : RelA X.gen X'.gen) :
    Sends m.g (gate h.toValid (unplug G (m.bundle X))) (gate h.toValid (unplug G (m.bundle X')))
      (plug F X X' r) (m.g.relMap r) := by
  rw [Sends, bare_gate h, bare_gate h, ← AF.relMap_asRel, ← AF.relMap_asRel,
    ← m.exactG.relMap_seq, ← m.exactG.relMap_seq]
  rw [plug, RelA.seq_assoc, RelA.seq_assoc, ← RelA.seq_asRel, IsoA.inv_hom,
    RelA.aid_asRel, RelA.seq_refl]

end

variable [Division] {d e : Type} [Fintype d] [Fintype e] {L : Shape d e}
variable (F : TFun W R.B) (G : TFun W S.B) (T : Pattern L)
  (X : RelDiagram d R) (Y : RelDiagram e S)

@[instance_reducible]
def plain : Device F G T.N where
  X0 := X 0
  X := X (up L.left)
  P := tUnit W
  Y := Y 0
  Y1 := Y (up L.right)
  p := (aid _).asRel
  first k j := plug F _ _ (X.rel (T.f k j))
  second i k := (tLeft (S.gen (G (tUnit W)))).relMap (Y.rel (T.g i k))
  c := (0 : Mor _ _).asRel

variable {F G} {m : AddMap R S} {M : m.Mover F G}

theorem plain_match (h : M.Coh) :
    ((plain F G T X Y).cylinder.patch M).Match ((Pipe.plain L (X.post m) Y).patch T) := by
  refine Link.connect (h := h.toValid) {
    a := exitDeck (unplug G (m.bundle (X 0))) (Y 0)
    b := exitDeck (unplug G (m.bundle (X (up L.left)))) (Y 0)
    z := exitDeck (unplug G (m.bundle (X (up L.left)))) (Y (up L.right))
    left := Sends.graph (a := aid _) (b := aid _) (by simp)
    right := Sends.graph (a := 0) (b := 0) (by simp)
    f := fun k j => front_entry h.toValid _ _ (bare_plug h _ _ (X.rel (T.f k j))) _
    g := fun i k => rear_entry _ (Y.rel (T.g i k)) }

end OAI.NumberTheory.Langlands.ED.Mix.Device
