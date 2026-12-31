module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Laden
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-! # Looking through a Shoot extension -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications PIT Shuttle Filter

variable {I : Type} {M : Machine I} {H : Hedge M} {V : Viewer M}
variable {X : Type} [Category.{0} X] {Y : Yoke H V}
    {J : Raw H V ⥤ X} {S : X ⥤ X}
    {D : Metal} {E : X ⥤ D.C.Obj} {Hot : Raw H V → Prop}

structure Panel (J : Raw H V ⥤ X) (D : Metal) (E : X ⥤ D.C.Obj)
    (Hot : Raw H V → Prop) where
  line {v w} : Hot v → Hot w → Shoot M v.grain w.grain →
    (E.obj (J.obj v) ⟶ E.obj (J.obj w))
  line_seq {v w z} (hv : Hot v) (hw : Hot w) (hz : Hot z) f g :
    line hv hw f ≫ line hw hz g = line hv hz (f.seq g)
  line_add {v w} (hv : Hot v) (hw : Hot w) f g :
    line hv hw (f + g) = line hv hw f + line hv hw g
  line_same {v w} (hv : Hot v) (hw : Hot w) {f g} :
    Shoot.Same H.st.U f g → line hv hw f = line hv hw g
  line_id {v} (hv : Hot v) : line hv hv (.id _ _) = 𝟙 _
  caught {v w} (hv : Hot v) (hw : Hot w) (f : H.Arrow v.grain w.grain) :
    E.map (J.map (catchEdge v w f)) = line hv hw f.shoot

namespace Panel
variable (P : Panel J D E Hot) (a : Laden Y J S)
  (W : ∀ {v}, Hot v → Hot (Y.L v))
  {v w : Raw H V}

def up (hv : Hot v) (k : Fin Y.graft.n) :=
  E.map (a.iso v).hom ≫ P.line (W hv) hv (Y.graft.up v.grain k)

def down (hv : Hot v) (k : Fin Y.graft.n) :=
  P.line hv (W hv) (Y.graft.down v.grain k) ≫ E.map (a.iso v).inv

lemma total (hv : Hot v) :
    ∑ k, P.up a W hv k ≫ P.down a W hv k = 𝟙 _ := by
  simp only [up, down, Category.assoc, ← Preadditive.comp_sum]
  have h k := P.line_seq (W hv) hv (W hv) (Y.graft.up _ k) (Y.graft.down _ k)
  simp_rw [← Category.assoc, h]
  rw [← Preadditive.sum_comp, ← apply_sum_additive _ (P.line_add _ _),
    P.line_same _ _ (Y.graft.total _), P.line_id, Category.id_comp, ← E.map_comp,
    Iso.hom_inv_id, E.map_id]

variable [Preadditive X] [J.Additive] [S.Additive] [E.Additive]

lemma upNatural (hv : Hot v) (hw : Hot w) k (g : v ⟶ w) :
    E.map (S.map (J.map g)) ≫ P.up a W hw k =
      P.up a W hv k ≫ E.map (J.map g) := by
  rcases Y.hinge.split g with rfl | ⟨f, rfl⟩
  · simp
  rw [up, up, ← Category.assoc, ← E.map_comp, a.natural, E.map_comp,
    Category.assoc, Category.assoc, P.caught (W hv) (W hw), P.caught hv hw,
    P.line_seq, P.line_seq]
  exact congrArg (_ ≫ ·) (P.line_same _ _ (Y.graft.up_natural f k))

lemma downNatural (hv : Hot v) (hw : Hot w) k (g : v ⟶ w) :
    E.map (J.map g) ≫ P.down a W hw k =
      P.down a W hv k ≫ E.map (S.map (J.map g)) := by
  rcases Y.hinge.split g with rfl | ⟨f, rfl⟩
  · simp
  rw [← cancel_mono (E.map (a.iso w).hom)]
  simp only [down, Category.assoc]
  rw [← E.map_comp, Iso.inv_hom_id, E.map_id, Category.comp_id,
    ← E.map_comp, a.natural, ← E.map_comp, Iso.inv_hom_id_assoc,
    P.caught hv hw, P.caught (W hv) (W hw), P.line_seq, P.line_seq]
  exact P.line_same _ _ (Y.graft.down_natural f k)

end Panel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
