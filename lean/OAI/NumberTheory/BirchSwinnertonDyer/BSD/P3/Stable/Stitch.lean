module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth

/-!
# Core of a marked rail

Generic, in a category of diagrams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]

namespace Mark

variable {I P : Type*} [Category* I] [Category* P] {X Y : I ⥤ C}

def whisker (m : Mark X) (u : P ⥤ I) : Mark (u ⋙ X) :=
  ⟨fun i => m.spot (u.obj i), fun _ _ f => m.maps (u.map f)⟩

variable (m : Mark X) (n : Mark Y)

/-- Restricted map between subdiagrams. -/
def restrict (α : X ⟶ Y) (h : ∀ i, MapsTo (α.app i) (m.spot i) (n.spot i)) :
    m.diagram ⟶ n.diagram where
  app i := (h i).restrict
  naturality i j f := (m.maps f).restrict_sq (h j) (h i) (n.maps f) (α.naturality f)

@[reassoc]
lemma restrict_arrow (α : X ⟶ Y) h :
    m.restrict n α h ≫ n.arrow = m.arrow ≫ α := by
  ext i
  exact (h i).restrict_arrow

def restrictIso (e : X ≅ Y) (h : ∀ i, MapsTo (e.hom.app i) (m.spot i) (n.spot i))
    (k : ∀ i, MapsTo (e.inv.app i) (n.spot i) (m.spot i)) : m.diagram ≅ n.diagram where
  hom := m.restrict n e.hom h
  inv := n.restrict m e.inv k
  hom_inv_id := by rw [← cancel_mono m.arrow]; simp [restrict_arrow, restrict_arrow_assoc]
  inv_hom_id := by rw [← cancel_mono n.arrow]; simp [restrict_arrow, restrict_arrow_assoc]

end Mark

namespace Stitch

variable {I S : Type*} [Category* I] [Category* S] {X : S ⥤ C} {K : I ⥤ C}
variable {n : ℕ} {r : Rail n (I ⥤ S)}

abbrev eval (r : Rail n (I ⥤ S)) (X : S ⥤ C) : Rail n (I ⥤ C) :=
  r.post ((Functor.whiskeringRight ..).obj X)

variable (x : Mark X) (k : Mark K)
  (π : (eval r X).Legs K)

/-- k exactly the mark cut out by the pieces. -/
def Tie : Prop :=
  ∀ (i) {T : C} (f : T ⟶ K.obj i),
    (k.spot i).Factors f ↔ ∀ a, (x.spot ((r.piece a).obj i)).Factors (f ≫ (π.π a).app i)

variable {x k π}

namespace Tie

variable (h : Tie x k π)
include h

lemma maps (a) (i) : MapsTo ((π.π a).app i) (k.spot i) (x.spot ((r.piece a).obj i)) :=
  Subobject.mapsTo_iff_factors.mpr ((h i _).mp ((k.spot i).factors_self) a)

def legs : (eval r x.diagram).Legs k.diagram where
  π a := k.restrict (x.whisker (r.piece a)) (π.π a) (h.maps a)
  eq a := by
    ext i
    exact (h.maps a.castSucc i).restrict_sq (x.maps ((r.left a).app i))
      (h.maps a.succ i) (x.maps ((r.right a).app i))
      (congrArg (fun α => α.app i) (π.eq a))

lemma piece (a i) :
    (h.legs.app i).π a ≫ (x.spot ((r.piece a).obj i)).arrow =
      (k.spot i).arrow ≫ (π.app i).π a :=
  (h.maps a i).restrict_arrow

lemma core (base : ∀ i, Rail.Core (π.app i)) : Rail.Core h.legs := by
  refine Rail.Core.of_app (fun i => ?_)
  constructor
  · intro T f g e
    apply (cancel_mono (k.spot i).arrow).mp
    refine (base i).hom_ext fun a => ?_
    erw [Category.assoc, Category.assoc, ← h.piece, ← Category.assoc, e, Category.assoc]
  · intro T d
    obtain ⟨f,hf⟩ := (base i).lift_exists (d.map ((r.app i).change x.arrow))
    change ∀ a, f ≫ (π.app i).π a = d.π a ≫ (x.spot _).arrow at hf
    have u : (k.spot i).Factors f :=
      (h i f).mpr fun a => (Subobject.factors_iff _ _).mpr ⟨d.π a,(hf a).symm⟩
    let g := (k.spot i).factorThru f u
    have gf : g ≫ (k.spot i).arrow = f := Subobject.factorThru_arrow ..
    refine ⟨g,fun a => (cancel_mono (x.spot ((r.piece a).obj i)).arrow).mp ?_⟩
    erw [Category.assoc, h.piece, ← Category.assoc, gf, hf]

end Tie
end Stitch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
