module

public import OAI.CategoryTheory.Langlands.TensorContra

/-! Tensor compatibilities when transporting through a contravariant functor. -/

@[expose] public section

namespace OAI.CategoryTheory.Langlands.Contra

open NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} {A B H K : C} {X Y Z T : D}

section

variable (F : Contra C D)
variable (x : IsoA X (F A)) (y : IsoA Y (F B)) (z : IsoA Z (F H))

/-- Send an arrow through F and conjugate. -/
def send (f : Mor B A) : Mor X Y :=
  x.hom ≫ₐ F.map f ≫ₐ y.inv

theorem send_aid : F.send x x (aid A) = aid _ := by
  rw [send, map_aid, Mor.aid_seq, x.hom_inv]

theorem send_seq (f : Mor H B) (g : Mor B A) :
    F.send x z (f ≫ₐ g) = F.send x y g ≫ₐ F.send y z f := by
  simp [send, map_seq]

theorem send_add (f g : Mor B A) :
    F.send x y (f + g) = F.send x y f + F.send x y g := by
  simp [send, map_add, Mor.add_seq, Mor.seq_add]

theorem send_hom (f : Mor B A) :
    F.send x y f ≫ₐ y.hom = x.hom ≫ₐ F.map f := by
  simp [send]

theorem send_eq {f : Mor B A} {g : Mor X Y}
    (h : x.hom ≫ₐ F.map f = g ≫ₐ y.hom) :
    F.send x y f = g := by
  rw [send, ← Mor.seq_assoc, h, Mor.seq_assoc, y.hom_inv, Mor.seq_aid]

end

namespace Monoidal

variable [Tensor C] [Tensor D] {F : Contra C D}
variable (m : F.Monoidal)
variable (x : IsoA X (F A)) (y : IsoA Y (F B)) (z : IsoA Z (F H)) (t : IsoA T (F K))

/-- Packed comparison iso. -/
def pair : IsoA (X ⊗ₒ Y) (F (A ⊗ₒ B)) :=
  (x.tensor y).trans (m.mul A B)

theorem pair_hom : (m.pair x y).hom = x.hom ⊗ₐ y.hom ≫ₐ (m.mul A B).hom := rfl

theorem send_tensor (f : Mor B A) (g : Mor K H) :
    F.send (m.pair x z) (m.pair y t) (f ⊗ₐ g) = F.send x y f ⊗ₐ F.send z t g := by
  apply F.send_eq
  rw [pair_hom, pair_hom, Mor.seq_assoc, ← m.mul_nat,
    ← Mor.seq_assoc (_ ⊗ₐ _), tMap_seq_tMap, ← Mor.seq_assoc (_ ⊗ₐ _),
    tMap_seq_tMap, F.send_hom, F.send_hom]

theorem send_braid :
    F.send (m.pair x y) (m.pair y x) (tBraid A B).inv = (tBraid X Y).hom := by
  apply F.send_eq
  rw [pair_hom, pair_hom, Mor.seq_assoc, m.braid, ← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc]

theorem send_lunit :
    F.send (m.pair m.unit x) x (tLUnit A).inv = (tLUnit X).hom := by
  apply F.send_eq
  rw [pair_hom, ← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, m.lunit, tLUnit_nat]

theorem send_runit :
    F.send (m.pair x m.unit) x (tRUnit A).inv = (tRUnit X).hom := by
  apply F.send_eq
  rw [pair_hom, ← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, m.runit, tRUnit_nat]

theorem send_assoc :
    F.send (m.pair (m.pair x y) z) (m.pair x (m.pair y z)) (tAssoc A B H).inv =
      (tAssoc X Y Z).hom := by
  apply F.send_eq
  have left :
      (m.pair x y).hom ⊗ₐ z.hom =
        (x.hom ⊗ₐ y.hom) ⊗ₐ z.hom ≫ₐ (m.mul A B).hom ▷ₐ F H := by
    rw [tMap_seq_tMap, Mor.seq_aid, pair_hom]
  have right :
      x.hom ⊗ₐ (m.pair y z).hom =
        x.hom ⊗ₐ y.hom ⊗ₐ z.hom ≫ₐ F A ◁ₐ (m.mul B H).hom := by
    rw [tMap_seq_tMap, Mor.seq_aid, pair_hom]
  rw [pair_hom, pair_hom _ x (m.pair y z), left, right]
  simp only [Mor.seq_assoc]
  rw [m.assoc, ← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc]

end Monoidal
end OAI.CategoryTheory.Langlands.Contra
