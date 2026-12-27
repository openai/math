module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Tabletop.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize

/-!
Comparisons on wide rectangles after extension, and as labels increase.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

abbrev Bright (I : Type) := {p : I → Pole // ∀ i, 0 ≤ mass (p i)}

abbrev bright (I : Type) : Bright I ⥤ (I → Pole) := includePred _

def refBright (I : Type) : Bright I :=
  ⟨ref I,fun _ => by change 0 ≤ Pole.H.width; simp⟩

@[instance_reducible]
def brightD (I : Type) : Bright I ⥤ WideD I :=
  @Monotone.functor _ _ _ _ (fun p =>
    ⟨.rectangle p.val, (Twist.wide_rectangle _).mpr p.property⟩)
    (fun _ _ h => ⟨h, le_rfl⟩)

open Test Box Log
namespace Tabletop

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]
variable (t : Tabletop W f A D)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Plate

open _root_.CategoryTheory.Functor CategoryTheory.Functor

variable [Length.Multiplicative C] {t} (p : t.Plate)

variable [Finite I] (k : I ↪ A) (u : I → Label W)

def place : Bright I ⥤ (WideRectLayout A Seam pos_H.le).At (Set.range k) :=
  @Monotone.functor _ _ _ _ (fun b =>
    ⟨_,Twist.on_wideRect pos_H.le k rfl
      (Twist.Wide.width_nonneg ((brightD I).obj b).property)⟩)
    (fun _ _ h => Twist.inflate_mono _ _ ⟨h,le_rfl⟩)

abbrev raw : WideD I ⥤ RawOver (t.S k) := p.X.wide (.of k)

def lift : bright I ⋙ t.board k ≅ brightD I ⋙ p.raw k :=
  isoWhiskerLeft (place k) (p.ribbon.localDiagramIso _)

def fold : t.one k ⟶ (p.raw k).obj (first I) :=
  p.X.hereUnit (Twist.Wide.on (.of k) (first I).2 pos_H.le) (Twist.inflate_base _ k).ge

lemma star_lift :
    (t.star k).hom ≫ (p.lift k).hom.app (refBright I) = p.fold k :=
  p.ribbon.app_unit ((place k).obj (refBright I)).property (Twist.inflate_base _ k).ge

abbrev V := p.raw k ⋙ t.run k u

lemma projective : IsProjectiveFrame 0 0 FrameRule (p.V k u) :=
  (show IsProjectiveFrame 0 0 FrameRule (p.raw k) from p.frame (.of k)).map (t.run k u)

def brightIso : bright I ⋙ mix u ≅ brightD I ⋙ p.V k u :=
  isoWhiskerLeft (bright I) (t.compare k u) ≪≫ isoWhiskerRight (p.lift k) (t.run k u)

lemma at_base :
    (p.brightIso k u).hom.app (refBright I) = (t.unit k u).hom ≫ (t.run k u).map (p.fold k) := by
  change (t.compare k u).hom.app (ref I) ≫ (t.run k u).map ((p.lift k).hom.app (refBright I)) = _
  erw [compare_unit, Category.assoc, ← Functor.map_comp, star_lift]

variable {u} {v : I → Label W}

abbrev grow (h : u ≤ v) : p.V k u ⟶ p.V k v :=
  whiskerLeft (p.raw k) (t.serveMap k h)

lemma bright_grow (h : u ≤ v) (b : Bright I) :
    (p.brightIso k u).hom.app b ≫ (p.grow k h).app ((brightD I).obj b) =
      mixTo h b.val ≫ (p.brightIso k v).hom.app b := by
  change ((t.compare k u).hom.app b.val ≫ (t.run k u).map ((p.lift k).hom.app _)) ≫
    (t.serveMap k h).app _ = _
  erw [Category.assoc, NatTrans.naturality, ← Category.assoc, compare_serve, Category.assoc]
  rfl

end Plate
end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
