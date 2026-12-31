module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf

/-! Pushforward of wire basis coordinates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
variable {I : Type} {c : Clock I}

variable {C D : Ac} [Tensor C] [Tensor D] (J : Ribbon C) (G : TFun C D)
    (X Y : PureWire c) (i : I)

def shelfPush : IsoA (G (shelf J X i).obj) (shelf (J.push G) X i).obj :=
  (G.mapBipro (shelf J X i)).iso

theorem incl_shelfPush (k) : G.map ((shelf J X i).incl k) ≫ₐ (shelfPush J G X i).hom =
    (shelf (J.push G) X i).incl k :=
  (G.mapBipro (shelf J X i)).incl_iso_hom k

theorem shelfPush_proj (k) : (shelfPush J G X i).hom ≫ₐ (shelf (J.push G) X i).proj k =
    G.map ((shelf J X i).proj k) :=
  (G.mapBipro (shelf J X i)).iso_hom_proj k

theorem shelfPush_map [QLinear C] [QLinear D] (m) :
    G.map (shelfMap J X Y i m) ≫ₐ (shelfPush J G Y i).hom =
    (shelfPush J G X i).hom ≫ₐ shelfMap (J.push G) X Y i m := by
  apply (G.mapBipro (shelf J X i)).ext_out; intro j
  change G.map _ ≫ₐ _ = G.map _ ≫ₐ _
  erw [raₐ% incl_shelfPush]
  apply (shelf (J.push G) Y i).ext_in; intro k
  erw [Mor.seq_assoc, Mor.seq_assoc, shelfPush_proj, ← G.map_seq, ← G.map_seq,
    shelfMap_spec, Mor.seq_assoc, shelfMap_spec, G.map_qsmul]
  rfl

theorem shelfPush_mul :
    (G.mul _ _).hom ≫ₐ G.map (shelfMul J X Y i).hom ≫ₐ (shelfPush J G (X.tensor Y) i).hom =
      (shelfPush J G X i).hom ⊗ₐ (shelfPush J G Y i).hom ≫ₐ
        (shelfMul (J.push G) X Y i).hom := by
  apply ((G.mapBipro (shelf J X i)).tensor (G.mapBipro (shelf J Y i))).ext_out
  rintro ⟨j, k⟩
  change G.map _ ⊗ₐ G.map _ ≫ₐ _ = G.map _ ⊗ₐ G.map _ ≫ₐ _
  erw [raₐ% G.mul_nat, ← raₐ% G.map_seq, shelfMul_incl, G.map_seq, Mor.seq_assoc, incl_shelfPush,
    raₐ% tMap_seq_tMap, incl_shelfPush, incl_shelfPush, shelfMul_incl]
  erw [← Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
