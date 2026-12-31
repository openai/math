module

public import OAI.NumberTheory.Langlands.ED.Mix.Cylinder
public import OAI.NumberTheory.Langlands.ED.Mix.Transmit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.MoverRotate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Transporting the left and right matrices into a cylinder
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {R S : Arith}
  {F : TFun W R.B} {G : TFun W S.B}
  {m : AddMap R S} {M : m.Mover F G}

/-- Ambient cylinder, as a functor in the wire. -/
abbrev deck (G : TFun W S.B) (Y Z : S.Bundle) : AF W S.B :=
  (G.toAF.seq (tLeft Y.inB)).seq (tRight Z.inB)

/-- Left raw axis. -/
abbrev fore (F : TFun W R.B) (X : R.Bundle) : AF W R.G :=
  (F.toAF.seq R.gen).seq (tLeft X.gen)

/-- Right raw axis. -/
abbrev aft (G : TFun W S.B) (Y : S.Bundle) : AF W S.G :=
  (G.toAF.seq S.gen).seq (tRight Y.gen)

/-- Carrying the left axis. -/
abbrev sail (m : AddMap R S) (Y : S.Bundle) : AF R.G S.G := m.g.seq (tRight Y.gen)

theorem gen_tensor {X Y Z V : R.B} (f : Mor X Y) (g : Mor Z V) :
    R.gen.map (f ⊗ₐ g) = R.gen.map f ⊗ₐ R.gen.map g :=
  Bundle.map_tensor ..

theorem deck_map (G : TFun W S.B) (Y Z : S.Bundle) {P Q : W} (g : Mor P Q) :
    ((deck G Y Z).seq S.gen).map g =
      (Y.gen ◁ₐ S.gen.map (G.map g)) ▷ₐ Z.gen := by
  change S.gen.map ( (Y.inB ◁ₐ G.map g) ▷ₐ Z.inB) = _
  rw [gen_tensor, gen_tensor, AF.map_aid, AF.map_aid]
  rfl

theorem mover_nat (h : M.Valid) (X X' : R.Bundle)
    {P Q : W} (f : Mor X.obj X'.obj) (g : Mor P Q) :
    m.g.map (X.map X' f ⊗ₐ R.gen.map (F.map g)) ≫ₐ M.gen X' Q =
      M.gen X P ≫ₐ m.g.map (X.map X' f) ⊗ₐ S.gen.map (G.map g) := by
  change m.g.map (X.map X' f ⊗ₐ (F.bundle P).map (F.bundle Q) (R.obj.map (F.map g))) ≫ₐ _ =
    _ ≫ₐ m.g.map (X.map X' f) ⊗ₐ (G.bundle P).map (G.bundle Q) (S.obj.map (G.map g))
  rw [← Bundle.map_tensor, ← m.bundle_map, ← m.bundle_map, ← Bundle.map_tensor,
    AddMap.Mover.gen, AddMap.Mover.gen, Bundle.map_seq_map, Bundle.map_seq_map, h.natural]

theorem mover_wire (h : M.Valid) (X : R.Bundle) {P Q : W} (g : Mor P Q) :
    m.g.map ((fore F X).map g) ≫ₐ M.gen X Q =
      M.gen X P ≫ₐ (fore G (m.bundle X)).map g := by
  have e := mover_nat h X X (aid _) g
  rw [Bundle.map_aid, AF.map_aid] at e
  exact e

def board (h : M.Valid) (X : R.Bundle) (Y : S.Bundle) :
    AI ((fore F X).seq (sail m Y)) ((deck G (m.bundle X) Y).seq S.gen) where
  app P := ((h.iso_gen X P).iso).tensor (.refl _)
  natural {P Q} g := by
    rw [deck_map]
    change (m.g.map ((fore F X).map g) ▷ₐ Y.gen) ≫ₐ M.gen X Q ▷ₐ Y.gen =
      (M.gen X P ▷ₐ Y.gen) ≫ₐ (fore G (m.bundle X)).map g ▷ₐ Y.gen
    rw [← wr_seq, ← wr_seq, mover_wire h]

def embark (G : TFun W S.B) (X Y : S.Bundle) :
    AI ((aft G Y).seq (tLeft X.gen)) ((deck G X Y).seq S.gen) :=
  AI.symm {
    app := fun P => tAssoc X.gen (S.gen (G P)) Y.gen
    natural := fun g => by rw [deck_map]; exact tAssoc_nat _ _ _ }

theorem sail_exact (m : AddMap R S) (Y : S.Bundle) : (sail m Y).Exact :=
  m.exactG.seq (tRight_exact _)

theorem boardAhead (h : M.Valid) (X : R.Bundle) (Y : S.Bundle) {P}
    (a : Sb (fore F X P)) :
    sendsCut (sail m Y) ((board h X Y).app P) a =
      ahead (carry M X P a) Y.gen := by
  rw [ahead, carry, (tRight_exact _).sub_push, sendsCut, m.exactG.seq_sub]
  rfl

theorem embarkBehind (G : TFun W S.B) (X Y : S.Bundle) {P} (b : Sb (aft G Y P)) :
    sendsCut (tLeft X.gen) ((embark G X Y).app P) b = behind X.gen b := rfl

end OAI.NumberTheory.Langlands.ED.Mix
