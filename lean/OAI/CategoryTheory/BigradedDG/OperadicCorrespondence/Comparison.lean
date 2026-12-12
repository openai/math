import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Relabeling
import OAI.CategoryTheory.DG.PointedDiagrams

/-!
A correspondence lifts morphisms in cohomology and compares the induced module operations.
-/

/-! Direct action, comparison with enhanced-op action, coherence, `FullyFaithful`. Arrow by
restriction of a diagonal across strict legs. -/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory DG Morita.BundledCategory OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory.MonoidalCategory

variable {A B C D : DG.DGCat}

abbrev CohomologyArrow (A : DG.DGCat) := BundledHom A.bundled

/-- Action of strict morphism on lines. -/
def mapClass (f : A ⟶ B) (x : CohomologyArrow A) : CohomologyArrow B :=
  ⟨f.obj x.src, f.obj x.tgt, mapH (f.map x.src x.tgt) x.val⟩

def tensorClass (x : CohomologyArrow A) (y : CohomologyArrow B) : CohomologyArrow (A ⊗ B) :=
  ⟨(x.src, y.src), (x.tgt, y.tgt), Morita.crossProduct x.val y.val⟩

/-- Op of strict morphism. -/
abbrev inducedFunctor (f : A ⟶ B) : A.bundled ⥤ₕ B.bundled := StrictFunctor.toQuasiFunctor f

lemma inducedFunctor_over (f : A ⟶ B) (x : CohomologyArrow A) :
    (inducedFunctor f).mapBundledHom x = mapClass f x :=
  congrArg BundledHom.ofHom (Morita.toQuasiFunctor_cohomology
    (show A.bundled ⥤₀ B.bundled from f) x.src x.tgt x.val)

lemma mapClass_id (x : CohomologyArrow A) : mapClass (𝟙 _) x = x := by
  obtain ⟨a, b, x⟩ := x; obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x; rfl

lemma mapClass_comp (f : A ⟶ B) (g : B ⟶ C) (x : CohomologyArrow A) :
    mapClass (f ≫ g) x = mapClass g (mapClass f x) := by
  obtain ⟨a, b, x⟩ := x
  obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x
  rfl

lemma mapClass_one (f : A ⟶ B) (a : A.bundled) :
    mapClass f (.id a) = .id (f.obj a) :=
  (inducedFunctor_over ..).symm.trans (QuasiFunctor.mapBundledHom_id ..)

lemma mapClass_iso (f : A ⟶ B) [IsIso f] :
    Function.Injective (mapClass f) := by
  intro x y e
  have := congrArg (mapClass (CategoryTheory.inv f)) e
  rwa [← mapClass_comp, ← mapClass_comp, IsIso.hom_inv_id, mapClass_id, mapClass_id] at this

lemma mapClass_tensorClass (f : A ⟶ C) (g : B ⟶ D) (x : CohomologyArrow A) (y : CohomologyArrow B) :
    mapClass (f ⊗ₘ g) (tensorClass x y) = tensorClass (mapClass f x) (mapClass g y) := by
  obtain ⟨a, b, x⟩ := x; obtain ⟨c, d, y⟩ := y
  obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x
  obtain ⟨_, _, rfl⟩ := (B.homComplex c d).surj y
  rfl

lemma mapClass_assoc (x : CohomologyArrow A) (y : CohomologyArrow B) (z : CohomologyArrow C) :
    mapClass (α_ _ _ _).hom (tensorClass (tensorClass x y) z) = tensorClass x
      (tensorClass y z) := by
  obtain ⟨a, b, x⟩ := x; obtain ⟨c, d, y⟩ := y; obtain ⟨e, f, z⟩ := z
  obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x
  obtain ⟨_, _, rfl⟩ := (B.homComplex c d).surj y
  obtain ⟨_, _, rfl⟩ := (C.homComplex e f).surj z
  rfl

lemma mapClass_lunit (x : CohomologyArrow A) :
    mapClass (λ_ _).inv x = tensorClass (.id ()) x := by
  obtain ⟨a, b, x⟩ := x; obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x; rfl

lemma mapClass_runit (x : CohomologyArrow A) :
    mapClass (ρ_ _).inv x = tensorClass x (.id ()) := by
  obtain ⟨a, b, x⟩ := x; obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x
  unfold mapClass tensorClass
  congr 1
  exact Cochain.cl_congr _ (TensorUnit.rightUnitor_inv ..)

lemma mapClass_left (f : B ⟶ C) (x : CohomologyArrow A) (y : CohomologyArrow B) :
    mapClass (A ◁ f) (tensorClass x y) = tensorClass x (mapClass f y) := by
  simpa only [mapClass_id, id_tensorHom] using mapClass_tensorClass (𝟙 _) f x y

lemma mapClass_right (f : A ⟶ C) (x : CohomologyArrow A) (y : CohomologyArrow B) :
    mapClass (f ▷ B) (tensorClass x y) = tensorClass (mapClass f x) y := by
  simpa only [mapClass_id, tensorHom_id] using mapClass_tensorClass f (𝟙 _) x y

/-- Fully faithful on complexes up to quasi-isomorphism. -/
abbrev FullyFaithful (f : A ⟶ B) : Prop := ∀ a b, (f.map a b).QuasiIso

namespace FullyFaithful

lemma comp {f : A ⟶ B} {g : B ⟶ C} (hf : FullyFaithful f) (hg : FullyFaithful g) :
    FullyFaithful (f ≫ g) :=
  fun _ _ => CochainMap.quasiIso_comp _ _ (hf _ _) (hg _ _)

lemma id (A : DG.DGCat) : FullyFaithful (𝟙 A) :=
  fun _ _ => CochainMap.quasiIso_id _

lemma tensor {f : A ⟶ C} {g : B ⟶ D} (hf : FullyFaithful f) (hg : FullyFaithful g) :
    FullyFaithful (f ⊗ₘ g) :=
  fun x y => Tensor.quasi _ _ (hf x.1 y.1) (hg x.2 y.2)

lemma cancel {f : A ⟶ B} (hf : FullyFaithful f) {x y : CohomologyArrow A}
    (s : x.src = y.src) (t : x.tgt = y.tgt) (e : mapClass f x = mapClass f y) :
    x = y := by
  obtain ⟨a, b, x⟩ := x; obtain ⟨a', b', y⟩ := y; cases s; cases t
  have he : mapH (f.map a b) x = mapH (f.map a b) y :=
    BundledHom.ofHom_inj (S := B.bundled) (x := f.obj a) (y := f.obj b) e
  have eq : x = y := (mapH_bijective (f.map a b) (hf a b)).injective he
  subst eq; rfl

lemma ff {f : A ⟶ B} (hf : FullyFaithful f) : (inducedFunctor f).underlying.FullyFaithful := by
  intro a b
  change Function.Bijective ((Morita.toQuasiFunctor
    (show A.bundled ⥤₀ B.bundled from f)).mapCohomology (i := a) (i' := b))
  rw [funext (Morita.toQuasiFunctor_cohomology _ _ _)]
  exact mapH_bijective _ (hf a b)

end FullyFaithful

section Link
variable {S : Morita.BundledCategory} {x y : S}

/-- Identity along an equality. -/
def eqHom (e : x = y) : S.cohomology x y := e ▸ S.one x

lemma eqHom_self : eqHom (rfl : x = x) = S.one x := rfl

lemma eqHom_gr (e : x = y) : Morita.Homogeneous 0 (eqHom e) := by
  cases e; exact S.underlying.one_degree _

lemma eqHom_bij (e : x = y) (z : S) :
    Function.Bijective (fun a : S.cohomology z x => eqHom e ⋄ a) := by
  cases e
  simp only [eqHom_self, Morita.id_cohomComp]
  exact Function.bijective_id

lemma eqHom_line {x' y' : S} (e : x = x') (d : y = y')
    {a : S.cohomology x y} {b : S.cohomology x' y'}
    (w : eqHom d ⋄ a = b ⋄ eqHom e) :
    BundledHom.ofHom a = BundledHom.ofHom b := by
  cases e; cases d
  rw [eqHom_self, eqHom_self, Morita.id_cohomComp, Morita.cohomComp_id] at w
  rw [w]

end Link

variable (f : A ⟶ C) (g : B ⟶ C)

/-- Restriction of diagonal by strict morphisms. -/
abbrev comparisonMat : Morita.Bimodule A.bundled.underlying B.bundled.underlying :=
  C.bundled.underlying.diagonal.res f g

lemma comparison_l {a a' : A.bundled} {b : B.bundled} (x : A.bundled.cohomology a a')
    (t : (comparisonMat f g).cohomology a b) :
    (comparisonMat f g).leftAction x t = C.bundled.underlying.mul
      (i := g.obj b) (j := f.obj a) (k := f.obj a') (mapH (f.map a a') x) t := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex _ _).surj x
  obtain ⟨_, _, rfl⟩ := ((comparisonMat f g).c _ _).surj t
  rfl

lemma comparison_r {a : A.bundled} {b b' : B.bundled}
    (t : (comparisonMat f g).cohomology a b') (y : B.bundled.cohomology b b') :
    (comparisonMat f g).rightAction t y = C.bundled.underlying.mul
      (i := g.obj b) (j := g.obj b') (k := f.obj a) t (mapH (g.map b b') y) := by
  obtain ⟨_, _, rfl⟩ := (B.homComplex _ _).surj y
  obtain ⟨_, _, rfl⟩ := ((comparisonMat f g).c _ _).surj t
  rfl

variable (hg : FullyFaithful g) (u : A.bundled → B.bundled)
    (e : ∀ a, g.obj (u a) = f.obj a)

/-- Lift a strict morphism to enhanced along a fully faithful morphism, given target lifts on
objects. -/
def liftHom (hg : FullyFaithful g) (u : A.bundled → B.bundled)
    (e : ∀ a, g.obj (u a) = f.obj a) :
    Morita.QuasiFunctor A.bundled.underlying B.bundled.underlying u where
  bimodule := comparisonMat f g
  mark a := eqHom (S := C.bundled) (e a)
  degree_mark a := eqHom_gr (S := C.bundled) (e a)
  universal a b := by
    erw [funext (comparison_r f g (a := a) (b := b) (b' := u a) (eqHom (S := C.bundled) (e a)))]
    exact (eqHom_bij (S := C.bundled) (e a) (g.obj b)).comp
      (mapH_bijective _ (hg _ _))

lemma liftHom_mapClass (x : CohomologyArrow A) :
    mapClass g (BundledHom.ofHom ((liftHom f g hg u e).mapCohomology x.val)) = mapClass f x := by
  have w := (liftHom f g hg u e).lift_mark x.val
  change (comparisonMat f g).rightAction _ _ = (comparisonMat f g).leftAction _ _ at w
  have w := (comparison_r f g _ _).symm.trans (w.trans (comparison_l f g _ _))
  exact eqHom_line (S := C.bundled) (e _) (e _) w

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open Morita.BundledCategory DG _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG
open Function

section Pal
variable {A B : DG.DGCat}

def mapCohomology (f : A ⟶ B) {x y : A.Obj} :
    Morita.CohomologyMap (A.bundled.homComplex x y) (B.bundled.homComplex (f.obj x) (f.obj y)) :=
  Morita.CohomologyMap.ofMap (f.map x y)

lemma mapCohomology_id (f : A ⟶ B) (x : A.Obj) :
    mapCohomology f (A.bundled.one x) = B.bundled.one (f.obj x) :=
  BundledHom.ofHom_inj (mapClass_one f x)

lemma mapCohomology_h (f : A ⟶ B) {x y : A.Obj} (p : A.bundled.cohomology x y) :
    (inducedFunctor f).underlying.mapCohomology p = mapCohomology f p :=
  BundledHom.ofHom_inj (inducedFunctor_over f (.ofHom p))

lemma mapCohomology_mul (f : A ⟶ B) {x y z : A.Obj} (p : A.bundled.cohomology y z)
    (q : A.bundled.cohomology x y) :
    mapCohomology f (p ⋄ q) = mapCohomology f p ⋄ mapCohomology f q := by
  rw [← mapCohomology_h, ← mapCohomology_h, ← mapCohomology_h]
  exact (inducedFunctor f).underlying.mapCohomology_mul p q

lemma FullyFaithful.mapCohomology_bij {f : A ⟶ B} (h : FullyFaithful f) (x y : A.Obj) :
    Bijective (mapCohomology f (x := x) (y := y)) :=
  mapH_bijective _ (h _ _)

def mapCohomologyIso (f : A ⟶ B) {x y : A.Obj} (p : A.bundled.Iso x y) :
    B.bundled.Iso (f.obj x) (f.obj y) :=
  ⟨mapCohomology f p.val, (mapCohomology f).map_degree p.degree, mapCohomology f p.inv,
      (mapCohomology f).map_degree p.inv_degree,
    by rw [← mapCohomology_mul,p.inverse_laws.1,mapCohomology_id], by rw [← mapCohomology_mul,p.inverse_laws.2,mapCohomology_id]⟩

end Pal

section Bridge
variable {S : Morita.BundledCategory} {x y : S}

lemma iso_source (s : S.Iso x y) (w : S) :
    Bijective (fun t : S.cohomology y w => t ⋄ s.val) :=
  bijective_iff_has_inverse.mpr ⟨fun v => v ⋄ s.inv,
    fun v => by dsimp only; rw [Morita.cohomComp_assoc,s.inverse_laws.1,Morita.cohomComp_id],
    fun v => by dsimp only; rw [Morita.cohomComp_assoc,s.inverse_laws.2,Morita.cohomComp_id]⟩

lemma iso_target (s : S.Iso x y) (w : S) :
    Bijective (fun t : S.cohomology w x => s.val ⋄ t) :=
  bijective_iff_has_inverse.mpr ⟨fun v => s.inv ⋄ v,
    fun v => by dsimp only; rw [← Morita.cohomComp_assoc,s.inverse_laws.2,Morita.id_cohomComp],
    fun v => by dsimp only; rw [← Morita.cohomComp_assoc,s.inverse_laws.1,Morita.id_cohomComp]⟩

def isoOf (e : x = y) : S.Iso x y := e ▸ Morita.CohomologyIso.refl S.underlying x

end Bridge

structure Correspondence (A B : Morita.BundledCategory) where
  ambientCategory : DG.DGCat
  l : A.dgCategory ⟶ ambientCategory
  r : B.dgCategory ⟶ ambientCategory
  fullL : FullyFaithful l
  fullR : FullyFaithful r
  onto : Surjective r.obj

namespace Correspondence
variable {A B : Morita.BundledCategory} (c : Correspondence A B) {x x' x'' : A} {y y' y'' : B}

abbrev Matching (x : A) (y : B) := c.ambientCategory.bundled.Iso (c.l.obj x) (c.r.obj y)

lemma matching (x : A) : ∃ y, Nonempty (c.Matching x y) := by
  obtain ⟨y, e⟩ := c.onto (c.l.obj x)
  exact ⟨y, ⟨isoOf e.symm⟩⟩

def post (s : c.Matching x y) (i : B.Iso y y') : c.Matching x y' :=
  s.trans (mapCohomologyIso c.r i)

def map (s : c.Matching x y) (t : c.Matching x' y') :
    Morita.CohomologyMap (A.homComplex x x') (B.homComplex y y') :=
  ((mapCohomology c.r).inv (c.fullR.mapCohomology_bij y y')).comp <|
    (Morita.CohomologyMap.atRight (c.ambientCategory.bundled.underlying.compPair ..) s.inv_degree).comp <|
    (Morita.CohomologyMap.atLeft (c.ambientCategory.bundled.underlying.compPair ..) t.degree).comp
      (mapCohomology c.l)

private lemma compose {X Y Z : Cochain} {g : Morita.CohomologyMap Y Z}
    {f : Morita.CohomologyMap X Y}
    (hg : Bijective g) (hf : Bijective f) : Bijective (g.comp f) :=
  hg.comp hf

lemma bij (s : c.Matching x y) (t : c.Matching x' y') : Bijective (c.map s t) := by
  unfold map
  apply compose
  · exact Morita.CohomologyMap.inv_bijective ..
  apply compose
  · exact iso_source s.symm _
  apply compose
  · exact iso_target t _
  exact c.fullL.mapCohomology_bij _ _

lemma track (s : c.Matching x y) (t : c.Matching x' y') (f : A.cohomology x x') :
    t.val ⋄ mapCohomology c.l f = mapCohomology c.r (c.map s t f) ⋄ s.val := by
  rw [map, Morita.CohomologyMap.comp_apply, Morita.CohomologyMap.apply_inv]
  change _ = ((t.val ⋄ mapCohomology c.l f) ⋄ s.inv) ⋄ s.val
  rw [Morita.cohomComp_assoc, s.inverse_laws.2, Morita.cohomComp_id]

lemma eq_iff (s : c.Matching x y) (t : c.Matching x' y') (f : A.cohomology x x')
    (g : B.cohomology y y') :
    c.map s t f = g ↔ t.val ⋄ mapCohomology c.l f = mapCohomology c.r g ⋄ s.val := by
  rw [c.track s t]
  exact ((iso_source s _).comp (c.fullR.mapCohomology_bij y y')).injective.eq_iff.symm

lemma one (s : c.Matching x y) : c.map s s (A.one x) = B.one y := by
  rw [c.eq_iff, mapCohomology_id, mapCohomology_id, Morita.cohomComp_id, Morita.id_cohomComp]

lemma mul (s : c.Matching x y) (t : c.Matching x' y') (u : c.Matching x'' y'')
    (f : A.cohomology x' x'') (g : A.cohomology x x') :
    c.map s u (f ⋄ g) = c.map t u f ⋄ c.map s t g := by
  rw [c.eq_iff, mapCohomology_mul, mapCohomology_mul, ← Morita.cohomComp_assoc, c.track t u,
      Morita.cohomComp_assoc, c.track s t, Morita.cohomComp_assoc]

def mapIso (s : c.Matching x y) (t : c.Matching x' y') (i : A.Iso x x') : B.Iso y y' :=
  ⟨c.map s t i.val, (c.map s t).map_degree i.degree, c.map t s i.inv,
      (c.map t s).map_degree i.inv_degree,
    by rw [← c.mul,i.inverse_laws.1,c.one], by rw [← c.mul,i.inverse_laws.2,c.one]⟩

def cross (s : c.Matching x y) (t : c.Matching x y') : B.Iso y y' :=
  c.mapIso s t (Morita.CohomologyIso.refl ..)

variable (p : A → B) (s : ∀ a, c.Matching a (p a))

def arrow (s : ∀ a, c.Matching a (p a)) : Morita.QuasiFunctor A.underlying B.underlying p where
  bimodule := comparisonMat c.l c.r
  mark a := (s a).inv
  degree_mark a := (s a).inv_degree
  universal a b := by
    erw [funext (comparison_r c.l c.r (a := a) (b := b) (b' := p a) (s a).inv)]
    exact (iso_target (s a).symm _).comp (c.fullR.mapCohomology_bij b (p a))

lemma arrow_h (f : A.cohomology x x') : (c.arrow p s).mapCohomology f = c.map (s x) (s x') f := by
  have e : (s x').inv ⋄ mapCohomology c.r ((c.arrow p s).mapCohomology f) =
      mapCohomology c.l f ⋄ (s x).inv :=
    (comparison_r c.l c.r (a:=x') (s x').inv ((c.arrow p s).mapCohomology f)).symm.trans <|
      ((c.arrow p s).lift_mark f).trans (comparison_l c.l c.r (b := p x) f (s x).inv)
  symm
  rw [c.eq_iff]
  apply (iso_target (s x').symm (c.l.obj x)).injective
  change (s x').inv ⋄ _ = (s x').inv ⋄ _
  rw [← Morita.cohomComp_assoc, (s x').inverse_laws.2, Morita.id_cohomComp,
      ← Morita.cohomComp_assoc, e, Morita.cohomComp_assoc, (s x).inverse_laws.2,
      Morita.cohomComp_id]

lemma arrow_ff : (c.arrow p s).FullyFaithful := by
  intro i j
  rw [funext (c.arrow_h p s (x := i) (x' := j))]
  exact c.bij _ _

abbrev operation (s : ∀ a, c.Matching a (p a)) : A ⥤ₕ B := ⟨p, c.arrow p s⟩

end Correspondence

structure CompatiblePairing {A B C D E F : Morita.BundledCategory}
    (P : Correspondence A D) (Q : Correspondence B E) (R : Correspondence C F)
    (l : Binary A B C) (r : Binary D E F) where
  pairLift {x : A} {y : D} {u : B} {v : E} :
    P.Matching x y → Q.Matching u v → R.Matching (l x u) (r y v)
  map {x x' : A} {y y' : D} {u u' : B} {v v' : E}
    (s : P.Matching x y) (s' : P.Matching x' y') (t : Q.Matching u v) (t' : Q.Matching u' v')
    (f : A.cohomology x x') (g : B.cohomology u u') :
    R.map (pairLift s t) (pairLift s' t') (l.map f g) = r.map (P.map s s' f) (Q.map t t' g)

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open DG Morita.BundledCategory _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {A B : DG.DGCat} {x y : A.Obj} {u v : B.Obj}

abbrev isoClass (s : A.bundled.Iso x y) : CohomologyArrow A := BundledHom.ofHom s.val

lemma isoClass_inj {s t : A.bundled.Iso x y} (e : isoClass s = isoClass t) : s = t :=
  Morita.CohomologyIso.unique (BundledHom.ofHom_inj e)

lemma isoClass_of (e : x = y) : isoClass (isoOf (S := A.bundled) e) = BundledHom.id x := by
  cases e; rfl

lemma isoClass_mapClass (f : A ⟶ B) (s : A.bundled.Iso x y)
    (l : f.obj x = u) (r : f.obj y = v) :
    ∃ t : B.bundled.Iso u v, isoClass t = mapClass f (isoClass s) := by
  subst u; subst v
  exact ⟨mapCohomologyIso f s, rfl⟩

lemma isoClass_lift (f : A ⟶ B) (h : FullyFaithful f) (t : B.bundled.Iso u v)
    (l : f.obj x = u) (r : f.obj y = v) :
    ∃ s : A.bundled.Iso x y, mapClass f (isoClass s) = isoClass t := by
  subst u; subst v
  let s : A.bundled.Iso x y := t.lift h.ff
  refine ⟨s, congrArg BundledHom.ofHom (?_ : mapCohomology f s.val = t.val)⟩
  rw [← mapCohomology_h]
  exact Morita.CohomologyMap.apply_inv _ (h.ff x y) t.val

def CommutesUpToIso (l r s t : CohomologyArrow A) : Prop :=
  ∃ (a b c d : A.Obj) (p : A.bundled.Iso a c) (q : A.bundled.Iso b d)
    (f : A.bundled.cohomology a b) (g : A.bundled.cohomology c d),
    l = isoClass p ∧ r = isoClass q ∧ s = .ofHom f ∧ t = .ofHom g ∧
      Morita.CohomologyIso.Square p q f g

lemma commutesUpToIso_iff {z w : A.Obj}
    (l : A.bundled.Iso x z) (r : A.bundled.Iso y w) (s : A.bundled.cohomology x y)
      (t : A.bundled.cohomology z w) :
    CommutesUpToIso (isoClass l) (isoClass r) (.ofHom s) (.ofHom t) ↔ r.val ⋄ s = t ⋄ l.val := by
  constructor
  · rintro ⟨a, b, c, d, p, q, f, g, h, k, e, e', square⟩
    cases e; cases e'
    rw [isoClass_inj h, isoClass_inj k]
    exact square
  · exact fun sq => ⟨_, _, _, _, l, r, s, t, rfl, rfl, rfl, rfl, sq⟩

lemma CommutesUpToIso.apply {l r s t : CohomologyArrow A} (sq : CommutesUpToIso l r s t)
    (h : A ⟶ B) :
    CommutesUpToIso (mapClass h l) (mapClass h r) (mapClass h s) (mapClass h t) := by
  obtain ⟨a, b, c, d, p, q, f, g, rfl, rfl, rfl, rfl, sq⟩ := sq
  apply (commutesUpToIso_iff (mapCohomologyIso h p) (mapCohomologyIso h q) (mapCohomology h f)
      (mapCohomology h g)).mpr
  change mapCohomology h q.val ⋄ _ = _ ⋄ mapCohomology h p.val
  rw [← mapCohomology_mul, ← mapCohomology_mul, sq.eqn]

lemma CommutesUpToIso.reflect {z w : A.Obj}
    (l : A.bundled.Iso x z) (r : A.bundled.Iso y w) (s : A.bundled.cohomology x y)
      (t : A.bundled.cohomology z w)
    (h : A ⟶ B) (rich : FullyFaithful h)
    (sq : CommutesUpToIso (mapClass h (isoClass l)) (mapClass h (isoClass r))
      (mapClass h (.ofHom s)) (mapClass h (.ofHom t))) :
    CommutesUpToIso (isoClass l) (isoClass r) (.ofHom s) (.ofHom t) := by
  apply (commutesUpToIso_iff ..).mpr
  apply (rich.mapCohomology_bij x w).injective
  rw [mapCohomology_mul, mapCohomology_mul]
  exact (commutesUpToIso_iff (mapCohomologyIso h l) (mapCohomologyIso h r) (mapCohomology h s)
      (mapCohomology h t)).mp sq

lemma Correspondence.commutesUpToIso {S T : Morita.BundledCategory} (c : Correspondence S T)
    {a b : S} {d e : T} (p : c.Matching a d) (q : c.Matching b e)
    (f : S.cohomology a b) (g : T.cohomology d e) :
    CommutesUpToIso (isoClass p) (isoClass q) (mapClass c.l (.ofHom f)) (mapClass c.r (.ofHom g))
      ↔ c.map p q f = g :=
  (commutesUpToIso_iff p q (mapCohomology c.l f) (mapCohomology c.r g)).trans
    (c.eq_iff p q f g).symm

open MonoidalCategory

def crossIso (s : A.bundled.Iso x y) (t : B.bundled.Iso u v) :
    (A ⊗ B).bundled.Iso (x, u) (y, v) :=
  let i := s.tensor t
  ⟨i.val, i.degree, i.inv, i.inv_degree, i.inverse_laws⟩

lemma CommutesUpToIso.pair {l r s t : CohomologyArrow A} {l' r' s' t' : CohomologyArrow B}
    (sq : CommutesUpToIso l r s t) (sq' : CommutesUpToIso l' r' s' t') :
    CommutesUpToIso (tensorClass l l') (tensorClass r r') (tensorClass s s')
      (tensorClass t t') := by
  obtain ⟨a, b, c, d, p, q, f, g, rfl, rfl, rfl, rfl, sq⟩ := sq
  obtain ⟨a', b', c', d', p', q', f', g', rfl, rfl, rfl, rfl, sq'⟩ := sq'
  exact ⟨(a, a'), (b, b'), (c, c'), (d, d'), crossIso p p', crossIso q q',
    Morita.crossProduct f f', Morita.crossProduct g g', rfl, rfl, rfl, rfl, (sq.tensor sq').eqn⟩

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

/-! ## `ModuleComparison` -/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

variable {P Q : Type} {T : Composition P} {U : Composition Q}

structure ModuleComparison (W : LeftAction T) (V : LeftAction U) (p : P) (q : Q) where
  A : Correspondence (T.hom p p) (U.hom q q)
  E : Correspondence (W.module p) (V.module q)
  unit : A.Matching (T.unit p) (U.unit q)
  Compose : CompatiblePairing A A A T.compose U.compose
  ActLeft : CompatiblePairing A E E W.actLeft V.actLeft
  assoc {a a' b b' c c'} (s : A.Matching a a') (t : A.Matching b b') (v : A.Matching c c') :
    Compose.pairLift (Compose.pairLift s t) v = Compose.pairLift s (Compose.pairLift t v)
  left {a a'} (s : A.Matching a a') : Compose.pairLift unit s = s
  right {a a'} (s : A.Matching a a') : Compose.pairLift s unit = s
  mix {a a' b b' c c'} (s : A.Matching a a') (t : A.Matching b b') (v : E.Matching c c') :
    ActLeft.pairLift (Compose.pairLift s t) v = ActLeft.pairLift s (ActLeft.pairLift t v)
  start {a a'} (s : E.Matching a a') : ActLeft.pairLift unit s = s

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
