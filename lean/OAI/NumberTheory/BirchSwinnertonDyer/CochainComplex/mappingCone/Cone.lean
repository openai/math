module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Cone API

* Term projection and inclusion wrappers.
* `mkLift` constructs a map to a cone by the matrix condition.
* `diagram` forms cones pointwise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits BSD.SharedCat

namespace CochainComplex.mappingCone
open _root_.CochainComplex _root_.CochainComplex.mappingCone

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
  {A B A' B' : CochainComplex D ℤ} (f : A ⟶ B)

/-- First projection. -/
def fstX (n) : (mappingCone f).X n ⟶ A.X (n+1) := (fst f).1.v _ _ rfl

/-- Second projection. -/
def sndX (n) : (mappingCone f).X n ⟶ B.X n := (snd f).v _ _ (add_zero _)

/-- First inclusion; for second inclusion use `(inr f).f n`. -/
def inlX (n) : A.X (n+1) ⟶ (mappingCone f).X n := (inl f).v _ _ (by omega)

@[reassoc]
lemma inlX_fstX (n) : inlX f n ≫ fstX f n = 𝟙 _ := inl_v_fst_v f _ n rfl

@[reassoc]
lemma inlX_sndX (n) : inlX f n ≫ sndX f n = 0 := inl_v_snd_v ..

@[reassoc]
lemma inr_f_fstX (n) : (inr f).f n ≫ fstX f n = 0 := inr_f_fst_v ..

@[reassoc]
lemma inr_f_sndX (n) : (inr f).f n ≫ sndX f n = 𝟙 _ := inr_f_snd_v ..

lemma fstX_inlX_add (n) :
    (fstX f n ≫ inlX f n) + (sndX f n ≫ (inr f).f n) = 𝟙 _ := id_X ..

lemma ext_toX (n) {C : D} {x y : C ⟶ (mappingCone f).X n}
    (h : x ≫ fstX f n = y ≫ fstX f n) (k : x ≫ sndX f n = y ≫ sndX f n) : x = y :=
  ext_to f n _ rfl h k

lemma ext_fromX (n) {C : D} {x y : (mappingCone f).X n ⟶ C}
    (h : inlX f n ≫ x = inlX f n ≫ y) (k : (inr f).f n ≫ x = (inr f).f n ≫ y) : x = y :=
  ext_from f _ n rfl h k

@[reassoc]
lemma d_fstX (n) :
    (mappingCone f).d n (n+1) ≫ fstX f (n+1) = -(fstX f n ≫ A.d (n+1) (n+1+1)) := by
  simpa [fstX] using d_fst_v f n _ _ rfl rfl

@[reassoc]
lemma d_sndX (n) :
    (mappingCone f).d n (n+1) ≫ sndX f (n+1) =
      (fstX f n ≫ f.f (n+1)) + (sndX f n ≫ B.d n (n+1)) :=
  d_snd_v f n _ rfl

@[reassoc]
lemma inlX_d (n) :
    inlX f n ≫ (mappingCone f).d n (n+1) =
      (f.f (n+1) ≫ (inr f).f (n+1)) - (A.d (n+1) (n+1+1) ≫ inlX f (n+1)) :=
  inl_v_d f (n+1) n (n+1+1) (by omega) (by omega)

section term

variable (n : ℤ) {C : D} (x : C ⟶ A.X (n+1)) (y : C ⟶ B.X n)

/-- Pair a pair of maps. -/
def liftX : C ⟶ (mappingCone f).X n :=
  (x ≫ inlX f n) + (y ≫ (inr f).f n)

@[reassoc]
lemma liftX_fstX : liftX f n x y ≫ fstX f n = x := by
  simp [liftX, Preadditive.add_comp, inlX_fstX, inr_f_fstX]

@[reassoc]
lemma liftX_sndX : liftX f n x y ≫ sndX f n = y := by
  simp [liftX, Preadditive.add_comp, inlX_sndX, inr_f_sndX]

end term

section

variable (K : CochainComplex D ℤ)
    (p : ∀ n, K.X n ⟶ A.X (n+1)) (q : ∀ n, K.X n ⟶ B.X n)
    (hp : ∀ n, K.d n (n+1) ≫ p (n+1) = -(p n ≫ A.d (n+1) (n+1+1)))
    (hq : ∀ n, K.d n (n+1) ≫ q (n+1) = (p n ≫ f.f (n+1)) + (q n ≫ B.d n (n+1)))

include hp hq in
/-- Map to a cone, given the components. -/
def mkLift : K ⟶ mappingCone f where
  f n := liftX f n (p n) (q n)
  comm' := by
    rintro n _ rfl
    apply ext_toX
    · rw [Category.assoc, d_fstX, Preadditive.comp_neg, liftX_fstX_assoc,
        Category.assoc, liftX_fstX, hp]
    · rw [Category.assoc, d_sndX, Preadditive.comp_add, liftX_fstX_assoc, liftX_sndX_assoc,
        Category.assoc, liftX_sndX, hq]

@[reassoc]
lemma mkLift_fstX (n) : (mkLift f K p q hp hq).f n ≫ fstX f n = p n :=
  liftX_fstX ..

@[reassoc]
lemma mkLift_sndX (n) : (mkLift f K p q hp hq).f n ≫ sndX f n = q n :=
  liftX_sndX ..

end

section

variable (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f')

@[reassoc]
lemma inr_map : inr f ≫ map f f' a b h = b ≫ inr f' :=
  (triangleMap f f' a b h).comm₂

@[reassoc]
lemma inr_f_map (n) :
    (inr f).f n ≫ (map f f' a b h).f n = b.f n ≫ (inr f').f n := by
  rw [← HomologicalComplex.comp_f, inr_map]
  rfl

@[reassoc]
lemma inlX_map (n) :
    inlX f n ≫ (map f f' a b h).f n = a.f (n+1) ≫ inlX f' n := by
  simp [inlX, map]

@[reassoc]
lemma map_fstX (n) :
    (map f f' a b h).f n ≫ fstX f' n = fstX f n ≫ a.f (n+1) := by
  apply ext_fromX
  · rw [inlX_map_assoc, inlX_fstX_assoc, inlX_fstX, Category.comp_id]
  · rw [inr_f_map_assoc, inr_f_fstX_assoc, inr_f_fstX, zero_comp, comp_zero]

@[reassoc]
lemma map_sndX (n) :
    (map f f' a b h).f n ≫ sndX f' n = sndX f n ≫ b.f n := by
  apply ext_fromX
  · rw [inlX_map_assoc, inlX_sndX_assoc, inlX_sndX, zero_comp, comp_zero]
  · rw [inr_f_map_assoc, inr_f_sndX_assoc, inr_f_sndX, Category.comp_id]

end

variable (D) in
/-- Strict cone functor on arrows. -/
def arrowCone : Arrow (CochainComplex D ℤ) ⥤ CochainComplex D ℤ where
  obj v := mappingCone v.hom
  map k := map _ _ k.left k.right (Arrow.w k).symm
  map_id _ := map_id _
  map_comp _ _ := map_comp ..

def iso (f' : A' ⟶ B') (a : A ≅ A') (b : B ≅ B') (h : f ≫ b.hom = a.hom ≫ f') :
    mappingCone f ≅ mappingCone f' :=
  (arrowCone D).mapIso (Arrow.isoMk a b h.symm :
    Arrow.mk f ≅ Arrow.mk f')

lemma iso_hom (f' : A' ⟶ B') (a : A ≅ A') (b : B ≅ B') (h : f ≫ b.hom = a.hom ≫ f') :
    (iso f f' a b h).hom = map f f' a.hom b.hom h := rfl

variable {J : Type*} [Category* J] {X Y : ChDiagram J D} (u : X ⟶ Y)

/-- Diagram of cones. -/
def diagram : ChDiagram J D where
  obj j := mappingCone (u.app j)
  map α := map _ _ (X.map α) (Y.map α) (u.naturality α).symm
  map_id _ := by
    simp [map_id]
  map_comp _ _ := by
    rw [← map_comp]
    congr 1
    · exact X.map_comp ..
    · exact Y.map_comp ..

/-- Diagram cone inclusion. -/
def diagramInr : Y ⟶ diagram u where
  app j := inr (u.app j)
  naturality _ _ α := (inr_map _ _ _ _ (u.naturality α).symm).symm

variable {X' Y' : ChDiagram J D} (v : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y') (h : u ≫ b = a ≫ v)

/-- Map diagrams of cones. -/
def diagramMap : diagram u ⟶ diagram v where
  app j := map _ _ (a.app j) (b.app j) (NatTrans.congr_app h j)
  naturality := by
    intro i j α
    dsimp [diagram]
    rw [← map_comp, ← map_comp]
    congr 1
    · exact a.naturality _
    · exact b.naturality _

end CochainComplex.mappingCone

end OAI.NumberTheory.BirchSwinnertonDyer
