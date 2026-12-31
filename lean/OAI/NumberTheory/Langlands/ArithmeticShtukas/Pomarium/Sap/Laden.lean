module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Drop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Graft
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Caught

/-! # Braid on active seed images -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications PIT Shuttle Filter

variable {I : Type} {M : Machine I} {H : Hedge M} {V : Viewer M}

structure Yoke (H : Hedge M) (V : Viewer M) where
  d : ∀ i, M.N i
  graft : Graft H d
  hinge : Hinged H V
  here (v : Raw H V) : H.Grown (v.grain.wr d)

variable {v w : Raw H V}

namespace Yoke
variable (Y : Yoke H V)

abbrev L (v : Raw H V) : Raw H V :=
  ⟨_, Y.here v⟩

variable (Y' : Yoke H V)

def spin (v : Raw H V) : Y.L (Y'.L v) ⟶ Y'.L (Y.L v) :=
  catchEdge _ _ (Y.graft.spin Y'.graft v.grain)

lemma twice (v) : Y.spin Y' v ≫ Y'.spin Y v = 𝟙 _ :=
  catch_twice _ _ (Y.graft.spin_twice Y'.graft v.grain)

abbrev twiceDrag (v w : Raw H V) (f : H.Arrow v.grain w.grain) :
    Y.L (Y'.L v) ⟶ Y.L (Y'.L w) :=
  catchEdge _ _ (Y.graft.drag (Y'.graft.drag f))

lemma natural (f : H.Arrow v.grain w.grain) :
    Y.twiceDrag Y' v w f ≫ Y.spin Y' w = Y.spin Y' v ≫ Y'.twiceDrag Y v w f :=
  catch_square _ _ _ _ (Y.graft.spin_natural Y'.graft f)

end Yoke

variable {X : Type} [Category.{0} X]

structure Laden (Y : Yoke H V) (J : Raw H V ⥤ X) (S : X ⥤ X) where
  iso (v : Raw H V) : S.obj (J.obj v) ≅ J.obj (Y.L v)
  natural (v w : Raw H V) (f : H.Arrow v.grain w.grain) :
    S.map (J.map (catchEdge v w f)) ≫ (iso w).hom =
      (iso v).hom ≫ J.map (catchEdge (Y.L v) (Y.L w) (Y.graft.drag f))

namespace Laden
variable {Y : Yoke H V} {J : Raw H V ⥤ X} {S : X ⥤ X}
    (a : Laden Y J S)

def base : Base J S (fun v => v.grain.width) where
  load := Y.L
  same _ := rfl
  iso := a.iso

variable {Y' : Yoke H V} {S' : X ⥤ X} (a' : Laden Y' J S')

def two (v) : S.obj (S'.obj (J.obj v)) ≅ J.obj (Y.L (Y'.L v)) :=
  S.mapIso (a'.iso v) ≪≫ a.iso (Y'.L v)

lemma two_natural (v w : Raw H V) (f : H.Arrow v.grain w.grain) :
    S.map (S'.map (J.map (catchEdge v w f))) ≫ (a.two a' w).hom =
      (a.two a' v).hom ≫ J.map (Y.twiceDrag Y' v w f) := by
  simp only [two, Iso.trans_hom, Functor.mapIso_hom, Yoke.twiceDrag]
  rw [← Category.assoc, ← S.map_comp, a'.natural, S.map_comp,
    Category.assoc, a.natural, Category.assoc]

def b (v) : S.obj (S'.obj (J.obj v)) ⟶ S'.obj (S.obj (J.obj v)) :=
  (a.two a' v).hom ≫ J.map (Y.spin Y' v) ≫ (a'.two a v).inv

lemma b_two (v) :
    a.b a' v ≫ (a'.two a v).hom = (a.two a' v).hom ≫ J.map (Y.spin Y' v) := by
  simp [b]

lemma b_twice (v) : a.b a' v ≫ a'.b a v = 𝟙 _ := by
  rw [← cancel_mono (a.two a' v).hom, Category.assoc, b_two, ← Category.assoc, b_two,
    Category.assoc, ← J.map_comp, Y.twice, J.map_id, Category.comp_id, Category.id_comp]

variable [Preadditive X] [J.Additive] [S.Additive] [S'.Additive]

lemma b_natural {v w} (g : v ⟶ w) :
    S.map (S'.map (J.map g)) ≫ a.b a' w = a.b a' v ≫ S'.map (S.map (J.map g)) := by
  rcases Y.hinge.split g with rfl | ⟨f, rfl⟩
  · simp
  rw [← cancel_mono (a'.two a w).hom, Category.assoc, b_two, ← Category.assoc, two_natural,
    Category.assoc, ← J.map_comp, Y.natural, J.map_comp]
  rw [Category.assoc (a.b a' v), two_natural, ← Category.assoc (a.b a' v), b_two, Category.assoc]

def twist : Twist J S S' where
  b v := ⟨a.b a' v, a'.b a v, a.b_twice a' v, a'.b_twice a v⟩
  natural := a.b_natural a'

end Laden
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
