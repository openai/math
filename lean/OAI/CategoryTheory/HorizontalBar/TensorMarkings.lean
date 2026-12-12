import OAI.CategoryTheory.BigradedDG.HorizontalTruncation
import OAI.Geometry.ExoticSphere.BigradedTrace.JointTensor
import OAI.Geometry.ExoticSphere.HorizontalDescent.BandComparison
import OAI.Geometry.ExoticSphere.HorizontalDescent.RestorationData
import OAI.Geometry.ExoticSphere.RestorationSquare.RestorationDiagram

/-!
Markings identify the maps into individual tensor factors. These identifications are compatible with
tensor products and change of base for horizontal extensions.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.HorizontalBar.BimoduleClass

section

variable {X Y X' Y' : CategoryTheory.BigradedDG.Morita.DGAlgebra}

namespace CategoryTheory.HorizontalBar.rebase

variable (x : Marking X X') (y : Marking Y Y')

lemma target (f : DerivedHom X Y) : rebase x (Iso.refl _) f = x.inv ≫ f := by
  rw [rebase, Iso.refl_hom, comp_id]

lemma source (f : DerivedHom X Y) : rebase (Iso.refl _) y f = f ≫ y.hom := by
  rw [rebase, Iso.refl_inv, id_comp]

end CategoryTheory.HorizontalBar.rebase
end

end

end OAI

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.HorizontalBar.BimoduleClass

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.Geometry.ExoticSphere.RestorationSquare
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.tensorFamily
  Morita.tensorMapFamily Morita.includeFactor

lemma CategoryTheory.HorizontalBar.inLeft_algebraClass (A B : Morita.DGAlgebra) :
    quasiFunctorClass (CategoryTheory.HorizontalBar.inLeft (Ho.of A) (Ho.of B)) =
      (Morita.includeLeft A B).algebraClass := by
  rw [←CategoryTheory.HorizontalBar.ho_inLeft]; exact Geometry.ExoticSphere.BigradedTrace.first_ho A B _

lemma CategoryTheory.HorizontalBar.inRight_algebraClass (A B : Morita.DGAlgebra) :
    quasiFunctorClass (CategoryTheory.HorizontalBar.inRight (Ho.of A) (Ho.of B)) =
      (Morita.includeRight A B).algebraClass := by
  rw [←CategoryTheory.HorizontalBar.ho_inRight]; exact Geometry.ExoticSphere.BigradedTrace.last_ho A B _

lemma CategoryTheory.HorizontalBar.IsComposite.adjacent
    [CategoryTheory.HorizontalBar.HasUniversalBars]
    {A B C : CategoryTheory.HorizontalBar.BarAlgebra} {X Y Z : Morita.DGAlgebra}
    {r : CategoryTheory.HorizontalBar.BimoduleClass A B X}
      {s : CategoryTheory.HorizontalBar.BimoduleClass B.rev C Y}
      {t : CategoryTheory.HorizontalBar.BimoduleClass A C Z}
    {i : DerivedHom X Z} {j : DerivedHom Y Z}
    (g : CategoryTheory.HorizontalBar.IsComposite r s t i j) :
    CommutingImages (quasiFunctorClass i) (quasiFunctorClass j) := by
  obtain ⟨f, rfl, rfl⟩ := g.joint
  rw [quasiFunctorClass_comp, quasiFunctorClass_comp,
      CategoryTheory.HorizontalBar.inLeft_algebraClass,
      CategoryTheory.HorizontalBar.inRight_algebraClass]
  exact (commutingImages_pair X Y).post _

section
variable {A B C D A' B' : Morita.DGAlgebra}

def CategoryTheory.HorizontalBar.HasMarkings (f : DerivedHom A B)
    (g : Morita.AlgebraMorphism A' B') :
    Prop :=
  ∃ (x : CategoryTheory.HorizontalBar.Marking A A') (y : CategoryTheory.HorizontalBar.Marking B B'),
    Represents (CategoryTheory.HorizontalBar.rebase x y f) g

lemma CategoryTheory.HorizontalBar.algebraClass_baseChange [HasCofModel Morita.DGAlgebra]
    {f : DerivedHom A B} {g : DerivedHom A C} {i : DerivedHom B D} {j : DerivedHom C D}
    (h : DerivedBaseChange f g i j) :
    BeckChevalley (quasiFunctorClass f) (quasiFunctorClass g) (quasiFunctorClass i)
      (quasiFunctorClass j) := by
  have l :=
    h.quasiFunctor_square (.representative _) (.representative _) (.representative _)
      (.representative _)
  have p := beckChevalley_iff.mpr l
  unfold DerivedBimodule.representative at p
  simpa only [Morita.AlgebraMorphismClass.ofMorphism_representative] using p

lemma CategoryTheory.HorizontalBar.HasMarkings.compatible [HasCofModel Morita.DGAlgebra]
    {f : DerivedHom A B} {g : DerivedHom A C} {i : DerivedHom B D}
    {j : DerivedHom C D} {t : Morita.AlgebraMorphism A' B'}
    (r : CategoryTheory.HorizontalBar.HasMarkings f t) (p : DerivedBaseChange f g i j) :
      HasBC t.algebraClass (quasiFunctorClass j) := by
  obtain ⟨x, y, h⟩ := r
  refine HasBC.trans ?_ (CategoryTheory.HorizontalBar.algebraClass_baseChange p).hasBC
  refine iso_hasBC (quasiFunctorClass_iso x.hom) (quasiFunctorClass_iso y.hom) ?_
  unfold Represents at h
  rw [h, ←quasiFunctorClass_comp, ←quasiFunctorClass_comp,
      CategoryTheory.HorizontalBar.rebase.enter]

end

end

end OAI

/-! ## Tracking markings through iterated external products -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.Geometry.ExoticSphere.Incidence
open DG hiding HasSlots.Slot
open OAI.Geometry.ExoticSphere.BigradedTrace OAI.Geometry.ExoticSphere.SlotAction
  OAI.Geometry.ExoticSphere.HorizontalDescent.TileDiagram BimoduleClass
open scoped Whiskering DG.Ho

open BigradedDG DG.DerivedBimodule
open scoped BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.includeLeft
  Morita.includeRight Morita.tensorMapFamily Morita.includeFactor

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' U V : Morita.DGAlgebra}

/-- Mark on the tensor product. -/
def Marking.pair (m : Marking X Y) (n : Marking U V) : Marking (X ⊗ U) (Y ⊗ V) :=
  m ⊗ᵢ n

def Marking.last (m : Marking X Y) : Marking X (Y ⊗ Morita.scalarAlgebra) :=
  m.trans (ρ_ _).symm

def derivedInLeft (X Y : Morita.DGAlgebra) : DerivedHom X (X ⊗ Y) :=
  inLeft (Ho.of X) (Ho.of Y)

def derivedInRight (X Y : Morita.DGAlgebra) : DerivedHom Y (X ⊗ Y) :=
  inRight (Ho.of X) (Ho.of Y)

lemma derivedInLeftAlgebraClass (X Y : Morita.DGAlgebra) :
    quasiFunctorClass (derivedInLeft X Y) = (Morita.includeLeft X Y).algebraClass :=
  inLeft_algebraClass ..

lemma derivedInRightAlgebraClass (X Y : Morita.DGAlgebra) :
    quasiFunctorClass (derivedInRight X Y) = (Morita.includeRight X Y).algebraClass :=
  inRight_algebraClass ..

lemma rightUnitor_inv_eq_derivedInLeft (X : Morita.DGAlgebra) :
    (ρ_ (Ho.of X)).inv = derivedInLeft X Morita.scalarAlgebra := by
  unfold derivedInLeft inLeft
  erw [unitMap_one, whiskerLeft_id, _root_.CategoryTheory.Category.comp_id]

def DenotesUnder (x : Marking X X') (y : Marking Y Y') (f : DerivedHom X Y)
    (g : Morita.AlgebraMorphism X' Y') :
    Prop :=
  Represents (rebase x y f) g

namespace DenotesUnder

variable {x : Marking X X'} {y : Marking Y Y'}
    {f : DerivedHom X Y} {g : Morita.AlgebraMorphism X' Y'}

lemma square (h : DenotesUnder x y f g) :
    quasiFunctorClass f ≫ₜ quasiFunctorClass y.hom = quasiFunctorClass x.hom ≫ₜ g.algebraClass := by
  unfold DenotesUnder Represents at h
  rw [h, ←quasiFunctorClass_comp, ←quasiFunctorClass_comp, rebase.enter]

lemma pre (h : DenotesUnder x y f g)
    {f' : DerivedHom U V} (u : Marking U X) (v : Marking V Y)
    (e : f' ≫ v.hom = u.hom ≫ f) :
    DenotesUnder (u.trans x) (v.trans y) f' g := by
  unfold DenotesUnder
  rw [rebase.of_square x y u v e]
  exact h

lemma extTensor {z : Marking Z Z'} {w : Marking W W'} {f' : DerivedHom Z W}
    {g' : Morita.AlgebraMorphism Z' W'}
    (h : DenotesUnder x y f g) (k : DenotesUnder z w f' g') :
    DenotesUnder (Marking.pair x z) (Marking.pair y w) (DerivedHom.tensor f f') (g.prod g') := by
  change Represents (rebase _ _ _) _
  erw [rebase.tensor x y z w f f']
  exact Represents.tensor h k

lemma last (h : DenotesUnder x y f g) :
    DenotesUnder (Marking.last x) (Marking.last y) f (g.prod Morita.scalarAlgebra.identity) := by
  have e : rebase (Marking.last x) (Marking.last y) f =
      rebase x y f ⊗ₘ 𝟙 (𝟙_ (Ho Morita.DGAlgebra)) := by
    change (((ρ_ _).hom ≫ x.inv) ≫ f ≫ y.hom ≫ (ρ_ _).inv) = _
    erw [←cancel_mono (ρ_ _).hom, tensorHom_id, rightUnitor_naturality]
    simp only [rebase, _root_.CategoryTheory.Category.assoc]
    erw [Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id]
  unfold DenotesUnder; rw [e]
  exact Represents.tensor h (Represents.id Morita.scalarAlgebra)

lemma direct {g : Morita.AlgebraMorphism X Y} (h : Represents f g) :
    DenotesUnder (.refl _) (.refl _) f g := by
  change Represents (𝟙 _ ≫ _ ≫ 𝟙 _) _
  rwa [_root_.CategoryTheory.Category.id_comp, _root_.CategoryTheory.Category.comp_id]

lemma via (h : DenotesUnder x y f g) : HasMarkings f g :=
  ⟨x, y, h⟩

end DenotesUnder

variable {I : Type} {family : I → Morita.DGAlgebra} {i : I} {tail : List I}

def MarkedTensorFactors {l : List I} (x : Marking X (Morita.tensorList family l))
    (p : ∀ i, i ∈ l → DerivedHom (family i) X) : Prop :=
  ∀ i h, quasiFunctorClass (p i h) ≫ₜ quasiFunctorClass x.hom =
    (Morita.includeFactorList family i l h).algebraClass

namespace MarkedTensorFactors
open Morita.AlgebraMorphismClass (assoc ofMorphism_comp tensorFamily_includeFactor)

lemma single {x : Marking X (family i)} {p : ∀ j, j ∈ [i] → DerivedHom (family j) X}
    (e : p i List.mem_cons_self = x.inv) :
    MarkedTensorFactors (Marking.last x) p := by

  intro j h
  obtain rfl : j = i := List.mem_singleton.mp h
  rw [e, Morita.TensorFractions.includeFactor_head, ←quasiFunctorClass_comp]
  change quasiFunctorClass (x.inv ≫ x.hom ≫ (ρ_ _).inv) = _
  erw [Iso.inv_hom_id_assoc, rightUnitor_inv_eq_derivedInLeft, derivedInLeftAlgebraClass]
  rfl

lemma enterL (x : Marking X X') (y : Marking Y Y') :
    derivedInLeft X Y ≫ (Marking.pair x y).hom = x.hom ≫ derivedInLeft X' Y' :=
  inLeft_to x.hom y.hom

lemma enterR (x : Marking X X') (y : Marking Y Y') :
    derivedInRight X Y ≫ (Marking.pair x y).hom = y.hom ≫ derivedInRight X' Y' :=
  inRight_to x.hom y.hom

lemma cons {x : Marking X (family i)} {y : Marking Y (Morita.tensorList family tail)}
    {q : ∀ j, j ∈ tail → DerivedHom (family j) Y} (h : MarkedTensorFactors y q)
    {p : ∀ j, j ∈ i::tail → DerivedHom (family j) Z} {z : Marking Z (X ⊗ Y)}
    (k : p i List.mem_cons_self ≫ z.hom = x.inv ≫ derivedInLeft X Y)
    (t : ∀ j (d : j ∈ tail),
      p j (List.mem_cons_of_mem _ d) ≫ z.hom = q j d ≫ derivedInRight X Y) :
    MarkedTensorFactors (family := family) (l := i::tail) (z.trans (Marking.pair x y)) p := by
  intro j d
  rw [←quasiFunctorClass_comp, Iso.trans_hom, ←_root_.CategoryTheory.Category.assoc]
  by_cases g : j = i
  · subst j
    rw [k, _root_.CategoryTheory.Category.assoc, enterL, Iso.inv_hom_id_assoc,
        derivedInLeftAlgebraClass, Morita.TensorFractions.includeFactor_head]

  · have a := (List.mem_cons.mp d).resolve_left g
    rw [t j a, _root_.CategoryTheory.Category.assoc, enterR, quasiFunctorClass_comp,
        quasiFunctorClass_comp, ←assoc, h, derivedInRightAlgebraClass,
      Morita.TensorFractions.includeFactor_tail g d a, ofMorphism_comp]

variable [Fintype I]
    {p : ∀ j, j ∈ Finset.univ.toList → DerivedHom (family j) X}
    {x : Marking X (Morita.tensorFamily family)}

lemma full (h : MarkedTensorFactors (l := Finset.univ.toList) x p) (i : I) :
    quasiFunctorClass (p i (by simp)) ≫ₜ quasiFunctorClass x.hom =
      (Morita.includeFactor family i).algebraClass :=
  by unfold Morita.includeFactor; exact h i _

lemma flow {g k : I → Morita.DGAlgebra}
    {v : Marking Y (Morita.tensorFamily g)} {z : Marking Z (Morita.tensorFamily k)}
    {q : ∀ j, j ∈ Finset.univ.toList → DerivedHom (k j) Z}
    {rise : ∀ j, Morita.AlgebraMorphism (family j) (g j)} {hike : ∀ j, Morita.AlgebraMorphism (g j)
        (k j)}
    {a : DerivedHom X Y} {b : DerivedHom Y Z}
    (px : MarkedTensorFactors (l := Finset.univ.toList) x p)
    (pz : MarkedTensorFactors (l := Finset.univ.toList) z q)
    (f : DenotesUnder x v a (Morita.tensorMapFamily rise)) (h : DenotesUnder v z b
        (Morita.tensorMapFamily hike))
    (i : I) :
    quasiFunctorClass (p i (by simp)) ≫ₜ quasiFunctorClass a ≫ₜ quasiFunctorClass b =
      ((rise i).algebraClass ≫ₜ (hike i).algebraClass) ≫ₜ quasiFunctorClass (q i (by simp)) := by
  apply (quasiFunctorClass_iso z.hom).cancel_right
  rw [assoc, assoc, h.square, ←assoc (quasiFunctorClass a), f.square, assoc,
    ←assoc, px.full, ←assoc, tensorFamily_includeFactor, assoc,
    tensorFamily_includeFactor]
  rw [assoc, pz.full, assoc]

end MarkedTensorFactors

variable [HasUniversalBars]

structure MarkedExtension (a : DerivedHom A C) (b : DerivedHom B D) (r : BimoduleClass A B X)
    (v : BimoduleClass C D Z)
    (x : Marking X X') (z : Marking Z Z') (rise : Morita.AlgebraMorphism X' Y)
      (hike : Morita.AlgebraMorphism Y Z') where
  middle : Morita.DGAlgebra
  marking : Marking middle Y
  firstMap : DerivedHom X middle
  secondMap : DerivedHom middle Z
  factorsThroughExtension : FactorsThroughExtension a b r v firstMap secondMap
  denotes_first : DenotesUnder x marking firstMap rise
  denotes_second : DenotesUnder marking z secondMap hike

namespace MarkedExtension

variable {a : DerivedHom A C} {b : DerivedHom B D}
    {r : BimoduleClass A B X} {v : BimoduleClass C D Z}
    {x : Marking X X'} {z : Marking Z Z'}
    {rise : Morita.AlgebraMorphism X' Y} {hike : Morita.AlgebraMorphism Y Z'}
    {a' : DerivedHom A' C'} {b' : DerivedHom B' D'}

def pre (h : MarkedExtension a b r v x z rise hike)
    (u : Marking U X) (t : Marking V Z) :
    MarkedExtension a b (r.rename u.symm) (v.rename t.symm)
      (u.trans x) (t.trans z) rise hike := by
  obtain ⟨M, y, i, j, c, m, n⟩ := h
  refine ⟨_, (Iso.refl _).trans y, u.hom ≫ i, j ≫ t.inv, c.change _ (.refl _) _ ?_ ?_, ?_, ?_⟩

  · rw [Iso.refl_hom, _root_.CategoryTheory.Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, _root_.CategoryTheory.Category.id_comp, Iso.symm_hom]
  · exact m.pre _ _ (_root_.CategoryTheory.Category.comp_id _)
  · exact n.pre _ _
      (by rw [Iso.refl_hom, _root_.CategoryTheory.Category.id_comp, _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id])

def last (h : MarkedExtension a b r v x z rise hike) :
    MarkedExtension a b r v x.last z.last
      (rise.prod Morita.scalarAlgebra.identity) (hike.prod Morita.scalarAlgebra.identity) := by
  obtain ⟨_, y, _, _, c, m, n⟩ := h
  exact ⟨_, y.last, _, _, c, m.last, n.last⟩

def extTensor {W S T : Morita.DGAlgebra} {r' : BimoduleClass A' B' U} {v' : BimoduleClass C' D' V}
    {u : Marking U S} {t : Marking V T} {rise' : Morita.AlgebraMorphism S W}
      {hike' : Morita.AlgebraMorphism W T}
    (h : MarkedExtension a b r v x z rise hike)
    (h' : MarkedExtension a' b' r' v' u t rise' hike') :
    MarkedExtension (tensorAlgHom a a') (tensorAlgHom b b')
      (r.extTensor r') (v.extTensor v') (x.pair u) (z.pair t)
      (rise.prod rise') (hike.prod hike') := by
  obtain ⟨_, _, _, _, c, m, n⟩ := h
  obtain ⟨_, _, _, _, c', m', n'⟩ := h'
  exact ⟨_, _, _, _, c.extTensor c', m.extTensor m', n.extTensor n'⟩

def raw {i : DerivedHom X' Y} {j : DerivedHom Y Z'}
    (f : Represents i rise) (g : Represents j hike)
    (c : FactorsThroughExtension a b (r.rename x) (v.rename z) i j) :
    MarkedExtension a b r v x z rise hike where
  middle := Y
  marking := .refl _
  firstMap := x.hom ≫ i
  secondMap := j ≫ z.inv
  factorsThroughExtension := by
    rw [←rename_cancel r x, ←rename_cancel v z]
    refine c.change _ (.refl _) _ ?_ ?_
    · rw [Iso.refl_hom, _root_.CategoryTheory.Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
    · rw [Iso.refl_hom, _root_.CategoryTheory.Category.id_comp, Iso.symm_hom]
  denotes_first := by
    unfold DenotesUnder rebase
    rwa [Iso.refl_hom, _root_.CategoryTheory.Category.comp_id, Iso.inv_hom_id_assoc]
  denotes_second := by
    unfold DenotesUnder rebase
    rwa [Iso.refl_inv, _root_.CategoryTheory.Category.id_comp, _root_.CategoryTheory.Category.assoc,
        Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id]

def pull [RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
    (h : MarkedExtension a b r v x z rise hike)
    {aa : AlgebraIso A' A} {bb : AlgebraIso B' B} {cc : AlgebraIso C' C} {dd : AlgebraIso D' D}
    (ka : ZigzagIso aa) (kb : ZigzagIso bb) (kc : ZigzagIso cc) (kd : ZigzagIso dd)
    (i : aa.hom ≫ a = a' ≫ cc.hom)
    (j : bb.hom ≫ b = b' ≫ dd.hom) :
    MarkedExtension a' b' (r.pull aa.hom bb.hom) (v.pull cc.hom dd.hom)
      x z rise hike := by
  obtain ⟨_, _, _, _, c, m, n⟩ := h
  exact ⟨_, _, _, _, c.pull ka kb kc kd i j, m, n⟩

end MarkedExtension

end

end OAI.CategoryTheory.HorizontalBar
