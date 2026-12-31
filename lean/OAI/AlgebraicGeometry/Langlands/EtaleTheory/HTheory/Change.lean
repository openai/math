module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pairs

/-!
# Cartesian transitions
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false


variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev apex (R : Type) [CommRing R] : Over (spec R) :=
  Over.mk (𝟙 _)

@[ext] structure Change (φ : R →+* S) (X : Over (spec R)) (Y : Over (spec S)) where
  top : Y.left ⟶ X.left
  sq : IsPullback top Y.hom X.hom (sp φ)

namespace Change

variable {φ : R →+* S} {ψ : S →+* T} {ρ : R →+* T}
  {X X' : Over (spec R)} {Y Y' : Over (spec S)} {Z Z' : Over (spec T)}

def apex (φ : R →+* S) : Change φ (apex R) (apex S) :=
  ⟨_,.of_id_snd⟩

def obj (φ : R →+* S) (X : Over (spec R)) : Over (spec S) :=
  Over.mk (pb.snd X.hom (sp φ))

def std (φ : R →+* S) (X : Over (spec R)) : Change φ X (obj φ X) :=
  ⟨_,pb.isPullback ..⟩

variable (a : Change φ X Y) (b : Change φ X' Y')

def trans (c : Change ψ Y Z) (e : ψ.comp φ = ρ) : Change ρ X Z where
  top := c.top ≫ a.top
  sq := by
    rw [← e]
    exact c.sq.paste_horiz a.sq

lemma factor (d : Change ρ X Z) (e : ψ.comp φ = ρ) :
    ∃ c : Change ψ Y Z, c.top ≫ a.top = d.top := by
  subst ρ
  refine ⟨⟨a.sq.lift d.top (Z.hom ≫ sp ψ) d.sq.w,?_⟩,a.sq.lift_fst ..⟩
  apply IsPullback.of_right _ (a.sq.lift_snd ..) a.sq
  erw [a.sq.lift_fst]
  exact d.sq

def map (f : X ⟶ X') : Y ⟶ Y' :=
  Over.homMk (b.sq.lift (a.top ≫ f.left) Y.hom
    (by rw [Category.assoc,Over.w,a.sq.w])) (b.sq.lift_snd ..)

lemma map_top (f : X ⟶ X') :
    (a.map b f).left ≫ b.top = a.top ≫ f.left :=
  b.sq.lift_fst ..

lemma map_sq (f : X ⟶ X') :
    IsPullback a.top (a.map b f).left f.left b.top :=
  .of_bot (by rw [Over.w,Over.w]; exact a.sq) (a.map_top b f).symm b.sq

lemma hom_ext {f g : Y ⟶ Y'} (h : f.left ≫ b.top = g.left ≫ b.top) :
    f = g :=
  Over.OverMorphism.ext (b.sq.hom_ext h (by rw [Over.w,Over.w]))

def boxTop : (Box Y Y').left ⟶ (Box X X').left :=
  pb.lift (leftProj.left ≫ a.top) (rightProj.left ≫ b.top)
    (by
      rw [Category.assoc,Category.assoc,a.sq.w,b.sq.w,
        ← Category.assoc,← Category.assoc,Over.w,Over.w])

def box : Change φ (Box X X') (Box Y Y') where
  top := a.boxTop b
  sq := by
    refine IsPullback.paste_vert ?_ a.sq
    refine IsPullback.of_right ?_ (by rfl) (boxSq X X').flip
    rw [a.sq.w]
    exact (boxSq Y Y').flip.paste_horiz b.sq

lemma box_comp (c : Change ψ Y Z) (d : Change ψ Y' Z')
    (u : Change ρ X Z) (v : Change ρ X' Z')
    (hu : c.top ≫ a.top = u.top) (hv : d.top ≫ b.top = v.top) :
    (c.box d).top ≫ (a.box b).top = (u.box v).top :=
  (boxSq X X').hom_ext (by
    change leftProj.left ≫ (c.top ≫ a.top) = leftProj.left ≫ _
    rw [hu]) (by
    change rightProj.left ≫ (d.top ≫ b.top) = rightProj.left ≫ _
    rw [hv])

end Change

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
