import OAI.CategoryTheory.DG.MarkedDG.TensorArrows
import OAI.CategoryTheory.TwistedComplex.FunctorExtension

/-!
Enhanced isomorphisms between strict functors compose, tensor and invert. Representatives in
cohomology allow the comparison to be tested on generators.
-/

/-! Enhanced isomorphisms on strict functors. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open _root_.CategoryTheory
open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk TwistedComplex DG DG.MarkedDG DG.ArrowUnit

variable {S T U V : Morita.BundledCategory}

/-! Compositional calculus at the strict functor level, targeting enhanced comparisons on named
shadows. -/
section

abbrev BigradedDG.Morita.BundledCategory.toMarked (S : Morita.BundledCategory) : MarkedDG :=
  S.underlying.indexed

/-- A strict functor on the named shadow. -/
abbrev BigradedDG.Morita.BundledCategory.StrictFunctor.toMarked (F : S ⥤₀ T) :
    S.toMarked ⟶ T.toMarked :=
  (Morita.toQuasiFunctor F).markedMap

/-- An H family of isomorphisms comes from an enhanced comparison. -/
def DG.HasEnhancedIso (F G : S ⥤₀ T) (p : ∀ x : S, T.Iso (F.obj x) (G.obj x)) : Prop :=
  MarkedDG.Comparison F.toMarked G.toMarked (fun x => ArrowUnit.ofIso (p x))

namespace DG.HasEnhancedIso

variable {F G H : S ⥤₀ T}
variable {p p' : ∀ x : S, T.Iso (F.obj x) (G.obj x)}
  {q : ∀ x : S, T.Iso (G.obj x) (H.obj x)}

lemma iff_via :
    HasEnhancedIso F G p ↔ Nonempty ((Morita.toQuasiFunctor F).Comparison (Morita.toQuasiFunctor G)
        (fun x => (p x).val)) := by
  unfold HasEnhancedIso Morita.BundledCategory.StrictFunctor.toMarked
  rw [MarkedDG.comparison_marked]
  refine ⟨?_, fun h => ⟨p, fun _ => rfl, h⟩⟩
  rintro ⟨u, he, v⟩
  obtain rfl : u = p := funext fun x => ofIso_inj (he x)
  exact v

lemma natural (h : HasEnhancedIso F G p) {x y : S} (f : S.cohomology x y) :
    Morita.CohomologyIso.Square (p x) (p y) (F.mapCohomology f) (G.mapCohomology f) := by
  obtain ⟨v⟩ := iff_via.mp h
  rw [← Morita.CohomologyIso.mapFunctor_cohomology, ← Morita.CohomologyIso.mapFunctor_cohomology]
  exact (v.nat f).symm

lemma via (h : HasEnhancedIso F G p) :
    MarkedDG.Comparison F.toMarked G.toMarked (fun x => ofIso (p x)) := h

lemma trans (h : HasEnhancedIso F G p) (k : HasEnhancedIso G H q) :
    HasEnhancedIso F H (fun x => (p x).trans (q x)) :=
  (h.via.trans k.via).congr (fun _ => (ofIso_trans ..).symm)

lemma symm (h : HasEnhancedIso F G p) : HasEnhancedIso G F (fun x => (p x).symm) :=
  h.via.symm

lemma named_comp (F : S ⥤₀ T) (G : T ⥤₀ U) :
    (comp G F).toMarked = F.toMarked ≫ G.toMarked :=
  strict_comp (X := S.dgCategory) (Y := T.dgCategory) (Z := U.dgCategory) F G

lemma named_map (F : S ⥤₀ T) {x y : S} (f : S.cohomology x y) :
    F.toMarked.map f = F.mapCohomology f :=
  strict_map (X := S.dgCategory) (Y := T.dgCategory) F f

lemma named_tone (F : S ⥤₀ T) {x y : S} (u : S.Iso x y) :
    F.toMarked.arrowUnit (ofIso u) = ofIso (u.mapFunctor F) := by
  apply Units.ext
  rw [Hom.val_arrowUnit, val_ofIso, val_ofIso, Hom.monoidMap_tag]
  exact congrArg ArrowMonoid.tag (named_map F u.val)

lemma pre (h : HasEnhancedIso F G p) (L : U ⥤₀ S) :
    HasEnhancedIso (comp F L) (comp G L) (fun x => p (L.obj x)) := by
  unfold HasEnhancedIso
  rw [named_comp, named_comp]
  exact h.via.pre L.toMarked

lemma post (h : HasEnhancedIso F G p) (R : T ⥤₀ U) :
    HasEnhancedIso (comp R F) (comp R G) (fun x => (p x).mapFunctor R) := by
  unfold HasEnhancedIso
  rw [named_comp, named_comp]
  exact (h.via.post R.toMarked).congr (fun _ => named_tone ..)

end DG.HasEnhancedIso

end

/-! Strict naturality test. -/
section

namespace DG.HasEnhancedIso

open BigradedDG.Morita.CohomologyIso
variable {F G : S ⥤₀ T}

private def mulHom {x y z : T} (f : T.homComplex y z) (hf : Homogeneous 0 f) (cf : ∂₀ f = 0) :
    BigradedDG.Hom (T.homComplex x y) (T.homComplex x z) where
  map := mul f
  preservesDegree := fun {i _} h => zero_add i ▸ homogeneous_mul hf h
  comm v := by
    change f ⊚₀ ∂₀ v = ∂₀ (f ⊚₀ v)
    rw [d_mul hf, cf]
    simp [sign]

lemma strict (p : ∀ x : S, T.Iso (F.obj x) (G.obj x))
    (l : ∀ x : S, T.homComplex (F.obj x) (G.obj x))
    (gr : ∀ x, Homogeneous 0 (l x))
    (rep : ∀ x, Represents (l x) (p x).val)
    (nat : ∀ {x y : S} (f : S.homComplex x y),
      l y ⊚₀ TwistedComplex.map F f = TwistedComplex.map G f ⊚₀ l x) :
    HasEnhancedIso F G p := by
  let b :
      Morita.BimoduleMap (Morita.toQuasiFunctor F).bimodule (Morita.toQuasiFunctor G).bimodule :=
    ⟨{ f := fun _ x => mulHom (l x) (gr x) (rep x).choose
       right_natural := fun _ _ _ _ _ => (TwistedComplex.assoc ..).symm
       left_natural := fun a i j z t => by
        change l j ⊚₀ TwistedComplex.map F z ⊚₀ t = TwistedComplex.map G z ⊚₀ l i ⊚₀ t
        rw [← TwistedComplex.assoc, nat, TwistedComplex.assoc] }⟩
  have hl (x : S) (a : T) (t : T.cohomology a (F.obj x)) :
      b.mapCohomology (i := x) (j := a) t = (p x).val ⋄ t := by
    obtain ⟨z, cz, rfl⟩ := (T.homComplex ..).surj t
    symm
    apply ((rep x).mul (show Represents z _ from ⟨cz, rfl⟩)).unique
    erw [Morita.BimoduleMap.cl b cz]
    exact ⟨_, rfl⟩
  have q : b.QuasiIso := by
    apply b.quasiIso_of_bij
    intro x a
    constructor
    · intro f g e
      rw [hl, hl] at e
      exact ((p x).cancel_val_left ..).mp e
    · intro g
      exact ⟨(p x).inv ⋄ g, (hl ..).trans (val_inv_mul ..)⟩
  refine iff_via.mpr ⟨⟨b.toDerivedIso q, fun x => ?_⟩⟩
  rw [Morita.BimoduleMap.toDerivedIso_h, hl]
  change (p x).val ⋄ T.underlying.one _ = T.underlying.one _ ⋄ (p x).val
  simp

end DG.HasEnhancedIso

end

/-! Strict functors for routing the inputs. -/
section

namespace BigradedDG.Morita.StrictTensor

open MonoidalCategory BraidedCategory

scoped notation:80 F:81 " ≫₀ " G:80 => comp G F

variable {x y : S}

def idFunctor (S : BundledCategory) : S ⥤₀ S := 𝟙 S.dgCategory

lemma map_idFunctor (f : S.homComplex x y) : map (idFunctor S) f = f := rfl

lemma map_comp (F : S ⥤₀ T) (G : T ⥤₀ U) (f : S.homComplex x y) :
    map (F ≫₀ G) f = map G (map F f) := rfl

lemma cohomology_idFunctor (f : S.cohomology x y) : (idFunctor S).mapCohomology f = f := by
  obtain ⟨_, h⟩ := rep f
  apply (h.map (idFunctor S)).unique
  exact h

lemma cohomology_comp (F : S ⥤₀ T) (G : T ⥤₀ U) (f : S.cohomology x y) :
    (F ≫₀ G).mapCohomology f = G.mapCohomology (F.mapCohomology f) := by
  obtain ⟨_, h⟩ := rep f
  exact (h.map (F ≫₀ G)).unique ((h.map F).map G)

def associatorHom : (S.tensorProduct T).tensorProduct U ⥤₀ S.tensorProduct (T.tensorProduct U) :=
  (α_ S.dgCategory T.dgCategory U.dgCategory).hom

def associatorInv : S.tensorProduct (T.tensorProduct U) ⥤₀ (S.tensorProduct T).tensorProduct U :=
  (α_ S.dgCategory T.dgCategory U.dgCategory).inv

def braiding : S.tensorProduct T ⥤₀ T.tensorProduct S :=
  (β_ S.dgCategory T.dgCategory).hom

def interchange :
    (S.tensorProduct T).tensorProduct (U.tensorProduct V) ⥤₀ (S.tensorProduct U).tensorProduct
      (T.tensorProduct V) :=
  associatorHom ≫₀ tensorFunctor (idFunctor S)
    (associatorInv ≫₀ tensorFunctor braiding (idFunctor V) ≫₀ associatorHom) ≫₀ associatorInv

variable {a b : T} {c d : U} {m n : V}

lemma map_associatorHom (f : S.homComplex x y) (g : T.homComplex a b) (h : U.homComplex c d) :
    map associatorHom ((f ⊗₀ g) ⊗₀ h) = f ⊗₀ g ⊗₀ h :=
  Tensor.assocIso_prod _ _ f g h

lemma map_associatorInv (f : S.homComplex x y) (g : T.homComplex a b) (h : U.homComplex c d) :
    map associatorInv (f ⊗₀ g ⊗₀ h) = (f ⊗₀ g) ⊗₀ h := by
  rw [← map_associatorHom]
  exact (Tensor.assocIso (S.homComplex x y) (T.homComplex a b) (U.homComplex c d)).inv_hom_apply _

lemma map_braiding {f : S.homComplex x y} {g : T.homComplex a b} {p q}
    (hf : TwistedComplex.Homogeneous p f) (hg : TwistedComplex.Homogeneous q g) :
    map braiding (f ⊗₀ g) = koszulSign p q • (g ⊗₀ f) :=
  Tensor.symmH_eq _ _ hf hg

lemma map_comp_of_eq {F : S ⥤₀ T} {G : T ⥤₀ U} {f : S.homComplex x y}
    {g : T.homComplex (F.obj x) (F.obj y)} {h : U.homComplex (G.obj (F.obj x)) (G.obj (F.obj y))}
    (u : map F f = g) (v : map G g = h) : map (F ≫₀ G) f = h := by
  rw [map_comp, u, v]

lemma map_tensor_of_eq {F : S ⥤₀ U} {G : T ⥤₀ V} {f : S.homComplex x y} {g : T.homComplex a b}
    {h : U.homComplex (F.obj x) (F.obj y)} {k : V.homComplex (G.obj a) (G.obj b)}
    (u : map F f = h) (v : map G g = k) :
    map (tensorFunctor F G) (f ⊗₀ g) = h ⊗₀ k := by rw [map_tensorFunctor,u,v]

lemma map_smul_of_eq (z : ℂ) {F : S ⥤₀ U} {f : S.homComplex x y}
    {h : U.homComplex (F.obj x) (F.obj y)}
    (u : map F f = h) : map F (z • f) = z • h := by rw [map_smul,u]

lemma map_interchange (f : S.homComplex x y) {g : T.homComplex a b} {h : U.homComplex c d}
    (k : V.homComplex m n) {p q}
    (hg : TwistedComplex.Homogeneous p g) (hh : TwistedComplex.Homogeneous q h) :
    map interchange ((f ⊗₀ g) ⊗₀ h ⊗₀ k) =
      koszulSign p q • ((f ⊗₀ h) ⊗₀ g ⊗₀ k) := by
  unfold interchange

  have s := map_tensor_of_eq (map_braiding hg hh) (map_idFunctor k)
  rw [map_smul, LinearMap.smul_apply] at s
  have t := map_comp_of_eq s (map_smul_of_eq (koszulSign p q) (map_associatorHom h g k))
  have u := map_tensor_of_eq (map_idFunctor f) (map_comp_of_eq (map_associatorInv g h k) t)
  rw [map_smul] at u
  have v := map_comp_of_eq u (map_smul_of_eq (koszulSign p q) (map_associatorInv f h (g ⊗₀ k)))
  exact map_comp_of_eq (map_associatorHom f g (h ⊗₀ k)) v

abbrev tensorUnit := scalarAlgebra.bundled

def selectObj (x : S) : tensorUnit ⥤₀ S := S.underlying.scalar x

def leftUnitorInv : S ⥤₀ tensorUnit.tensorProduct S := (λ_ S.dgCategory).inv

def rightUnitorInv : S ⥤₀ S.tensorProduct tensorUnit := (ρ_ S.dgCategory).inv

def tensorLeft (x : S) : T ⥤₀ S.tensorProduct T :=
  leftUnitorInv ≫₀ tensorFunctor (selectObj x) (idFunctor T)

def tensorRight (a : T) : S ⥤₀ S.tensorProduct T :=
  rightUnitorInv ≫₀ tensorFunctor (idFunctor S) (selectObj a)

open DGCat.TensorUnit

lemma map_leftUnitorInv (f : S.homComplex x y) :
    map leftUnitorInv f = unit tensorUnit () ⊗₀ f := leftUnitor_inv _ f

lemma map_rightUnitorInv (f : S.homComplex x y) :
    map rightUnitorInv f = f ⊗₀ unit tensorUnit () := rightUnitor_inv _ f

lemma map_tensorLeft (x : S) (g : T.homComplex a b) :
    map (tensorLeft x) g = unit S x ⊗₀ g := by
  have h := map_tensor_of_eq (map_unit (selectObj x) ()) (map_idFunctor g)
  exact map_comp_of_eq (map_leftUnitorInv g) h

lemma map_tensorRight (a : T) (f : S.homComplex x y) :
    map (tensorRight a) f = f ⊗₀ unit T a := by
  have h := map_tensor_of_eq (map_idFunctor f) (map_unit (selectObj a) ())
  exact map_comp_of_eq (map_rightUnitorInv f) h

lemma cohomology_tensorLeft (x : S) (g : T.cohomology a b) :
    (tensorLeft x).mapCohomology g = crossProduct (S.one x) g := by
  obtain ⟨_, h⟩ := rep g
  apply (h.map (tensorLeft x)).unique
  rw [map_tensorLeft]
  exact (Represents.unit S x).outer h

lemma cohomology_tensorRight (a : T) (f : S.cohomology x y) :
    (tensorRight a).mapCohomology f = crossProduct f (T.one a) := by
  obtain ⟨_, h⟩ := rep f
  apply (h.map (tensorRight a)).unique
  rw [map_tensorRight]
  exact h.outer (Represents.unit T a)

@[elab_as_elim]
lemma tensor_induction {P : (S.tensorProduct T).homComplex (x, a) (y, b) → Prop}
    (pair : ∀ f g, P (f ⊗₀ g))
    (add : ∀ u v, P u → P v → P (u+v)) :
    ∀ u, P u := by
  apply Tensor.induction (S.homComplex x y) (T.homComplex a b) P _ pair add
  simpa using pair 0 0

end BigradedDG.Morita.StrictTensor

end

section

namespace DG.HasEnhancedIso

open BigradedDG.Morita.StrictTensor MonoidalCategory

lemma named_self (S : Morita.BundledCategory) : (idFunctor S).toMarked = 𝟙 S.toMarked :=
  strict_id S.dgCategory

lemma named_times (F : S ⥤₀ U) (G : T ⥤₀ V) :
    (tensorFunctor F G).toMarked = F.toMarked ⊗ₘ G.toMarked :=
  strict_tensor (A := S.dgCategory) (B := T.dgCategory) (C := U.dgCategory) (D := V.dgCategory) F G

lemma named_addL (x : S) :
    (tensorLeft (T := T) x).toMarked =
      (λ_ T.toMarked).inv ≫ (S.toMarked.point x ⊗ₘ 𝟙 T.toMarked) := by
  unfold Morita.StrictTensor.tensorLeft
  rw [named_comp, named_times, named_self]
  rfl

lemma named_addR (y : T) :
    (tensorRight (S := S) y).toMarked =
      (ρ_ S.toMarked).inv ≫ (𝟙 S.toMarked ⊗ₘ T.toMarked.point y) := by
  unfold Morita.StrictTensor.tensorRight
  rw [named_comp, named_times, named_self]
  rfl

lemma box {F F' : S ⥤₀ U} {G G' : T ⥤₀ V} {p q}
    (h : HasEnhancedIso F F' p) (k : HasEnhancedIso G G' q) :
    HasEnhancedIso (tensorFunctor F G) (tensorFunctor F' G') (fun x => (p x.1).tensor (q x.2)) := by
  unfold HasEnhancedIso
  rw [named_times, named_times]
  exact (h.via.tensor k.via).congr (fun _ => tensorCode_ofIso ..)

end DG.HasEnhancedIso

end

/-! Strict representative calculus for `BigradedDG.Morita.CohomologyIso`. -/

namespace BigradedDG.Morita.StrictTensor

variable {x x' y y' z z' : S} {a a' b b' : T}

/-- A chain-level representative of a degree-(0,0) isomorphism. -/
structure IsoRepresentative (p : S.Iso x y) where
  val : S.homComplex x y
  homogeneous : TwistedComplex.Homogeneous 0 val
  represents : Represents val p.val

namespace IsoRepresentative

variable {p : S.Iso x y} {q : S.Iso y z} {u : T.Iso a b}

def ofIso (p : S.Iso x y) : IsoRepresentative p where
  val := p.degree.representative.val
  homogeneous := p.degree.representative.degree
  represents := ⟨_, p.degree.representative.class_eq⟩

def refl : IsoRepresentative (CohomologyIso.refl S.underlying x) where
  val := unit S x
  homogeneous := homogeneous_unit ..
  represents := Represents.unit ..

def trans (l : IsoRepresentative p) (m : IsoRepresentative q) : IsoRepresentative (p.trans q) where
  val := m.val ⊚₀ l.val
  homogeneous := zero_add (0 : Degree) ▸ homogeneous_mul m.homogeneous l.homogeneous
  represents := m.represents.mul l.represents

def map (F : S ⥤₀ T) (l : IsoRepresentative p) : IsoRepresentative (p.mapFunctor F) where
  val := TwistedComplex.map F l.val
  homogeneous := homogeneous_map F l.homogeneous
  represents := l.represents.map F

def tensor (l : IsoRepresentative p) (s : IsoRepresentative u) :
    IsoRepresentative (S := S.tensorProduct T) (p.tensor u) where
  val := l.val ⊗₀ s.val
  homogeneous := zero_add (0 : Degree) ▸ homogeneous_tensor l.homogeneous s.homogeneous
  represents := l.represents.outer s.represents

def map₂ (F : S.tensorProduct T ⥤₀ U) (l : IsoRepresentative p) (s : IsoRepresentative u) :
    IsoRepresentative (CohomologyIso.onPair F p u) :=
  (l.tensor s).map F

def ofStrictIso (l : ChainIso S x y) : IsoRepresentative l.iso where
  val := l.val
  homogeneous := l.gr
  represents := Represents.val l

def ofInv (l : ChainIso S x y) : IsoRepresentative l.iso.symm := ofStrictIso l.symm

variable {p' : S.Iso x' y'} {q' : S.Iso y' z'} {u' : T.Iso a' b'}

/-- Commuting square at chain level. -/
def Square (l : IsoRepresentative p) (l' : IsoRepresentative p') (f : S.homComplex x x')
    (g : S.homComplex y y') :
    Prop :=
  l'.val ⊚₀ f = g ⊚₀ l.val

namespace Square

variable {l : IsoRepresentative p} {l' : IsoRepresentative p'} {f : S.homComplex x x'}
  {g : S.homComplex y y'}

lemma refl (f : S.homComplex x x') :
    Square .refl .refl f f :=
  (left f).trans (right f).symm

lemma fixed (l : IsoRepresentative p) :
    Square l l (unit S x) (unit S y) :=
  (right l.val).trans (left l.val).symm

lemma trans {m : IsoRepresentative q} {m' : IsoRepresentative q'} {h : S.homComplex z z'}
    (v : Square l l' f g) (w : Square m m' g h) :
    Square (l.trans m) (l'.trans m') f h := by
  change (m'.val ⊚₀ l'.val) ⊚₀ f = h ⊚₀ m.val ⊚₀ l.val
  unfold Square at v w
  rw [assoc, v, ← assoc, w, assoc]

lemma map (F : S ⥤₀ T) (v : Square l l' f g) :
    Square (l.map F) (l'.map F) (TwistedComplex.map F f) (TwistedComplex.map F g) := by
  change TwistedComplex.map F l'.val ⊚₀ _ = _ ⊚₀ TwistedComplex.map F l.val
  unfold Square at v
  rw [← map_mul, ← map_mul, v]

variable {s : IsoRepresentative u} {s' : IsoRepresentative u'} {h : T.homComplex a a'}
  {k : T.homComplex b b'}

lemma tensor (v : Square l l' f g) (w : Square s s' h k) :
    Square (l.tensor s) (l'.tensor s') (f ⊗₀ h) (g ⊗₀ k) := by
  change (l'.val ⊗₀ s'.val) ⊚₀ _ = _ ⊚₀ (l.val ⊗₀ s.val)
  unfold Square at v w
  rw [zero_tensor_mul s'.homogeneous, mul_tensor_zero l.homogeneous, v, w]

lemma map₂ (F : S.tensorProduct T ⥤₀ U) (v : Square l l' f g) (w : Square s s' h k) :
    Square (IsoRepresentative.map₂ F l s) (IsoRepresentative.map₂ F l' s')
      (TwistedComplex.map F (f ⊗₀ h)) (TwistedComplex.map F (g ⊗₀ k)) :=
  (v.tensor w).map F

lemma inv {m : ChainIso S x y} {m' : ChainIso S x' y'}
    (v : Square (ofStrictIso m) (ofStrictIso m') f g) :
    Square (ofInv m) (ofInv m') g f := by
  change m'.inv ⊚₀ g = f ⊚₀ m.inv
  change m'.val ⊚₀ f = g ⊚₀ m.val at v
  calc
    _ = m'.inv ⊚₀ (g ⊚₀ m.val) ⊚₀ m.inv := by rw [assoc g,m.val_inv,right]
    _ = _ := by rw [← v,assoc,m'.inv_val_assoc]

lemma add {f' : S.homComplex x x'} {g' : S.homComplex y y'}
    (v : Square l l' f g) (w : Square l l' f' g') :
    Square l l' (f + f') (g + g') := by
  unfold Square at *
  rw [map_add, map_add, LinearMap.add_apply, v, w]

end Square
end IsoRepresentative
end BigradedDG.Morita.StrictTensor

open BigradedDG.Morita.StrictTensor

namespace DG.HasEnhancedIso

lemma of_representatives {F G : S ⥤₀ T} {p : ∀ x, T.Iso (F.obj x) (G.obj x)}
    (l : ∀ x, IsoRepresentative (p x))
    (nat : ∀ {x y : S} (f : S.homComplex x y), IsoRepresentative.Square (l x) (l y) (map F f)
        (map G f)) :
    HasEnhancedIso F G p :=
  HasEnhancedIso.strict p (fun x => (l x).val) (fun x => (l x).homogeneous)
    (fun x => (l x).represents) nat

/-- Additive test for chain squares. -/
structure Generators (S : Morita.BundledCategory) where
  contains : ∀ {x y : S}, S.homComplex x y → Prop
  spans : ∀ {x y : S} {P : S.homComplex x y → Prop},
    (∀ f, contains f → P f) → (∀ f g, P f → P g → P (f + g)) → ∀ f, P f

def Generators.all (S : Morita.BundledCategory) : Generators S where
  contains _ := True
  spans h _ f := h f trivial

def Generators.graded (S : Morita.BundledCategory) : Generators S where
  contains f := ∃ d, Homogeneous d f
  spans {x y} _ h a f := by
    induction f using (S.homComplex x y).cx.toGrading.induction with
    | H d f hd => exact h f ⟨d,hd⟩
    | A => exact a _ _ ‹_› ‹_›

def Generators.box (A : Generators S) (B : Generators T) : Generators (S.tensorProduct T) where
  contains {x y} h := ∃ (f : S.homComplex x.1 y.1) (g : T.homComplex x.2 y.2),
    A.contains f ∧ B.contains g ∧ h = f ⊗₀ g
  spans := by
    rintro ⟨x, a⟩ ⟨y, b⟩ P h add
    refine tensor_induction ?_ add
    intro f g
    refine A.spans (P := fun f => P (f ⊗₀ g)) ?_ ?_ f
    · intro f hf
      refine B.spans (P := fun g => P (f ⊗₀ g)) ?_ ?_ g
      · exact fun g hg => h _ ⟨f, g, hf, hg, rfl⟩
      · intros; rw [map_add]; exact add _ _ ‹_› ‹_›
    · intros; rw [map_add, LinearMap.add_apply]; exact add _ _ ‹_› ‹_›

lemma test {F G : S ⥤₀ T} {p : ∀ x, T.Iso (F.obj x) (G.obj x)}
    (A : Generators S) (l : ∀ x, IsoRepresentative (p x))
    (nat : ∀ {x y : S} (f : S.homComplex x y), A.contains f →
      IsoRepresentative.Square (l x) (l y) (map F f) (map G f)) :
    HasEnhancedIso F G p := by
  refine of_representatives l ?_
  intro x y
  refine A.spans nat ?_
  intro f g h k
  rw [map_add, map_add]
  exact h.add k

end DG.HasEnhancedIso

end

end OAI.CategoryTheory
