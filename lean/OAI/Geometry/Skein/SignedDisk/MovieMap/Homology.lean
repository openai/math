import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.Skein.SignedDisk.MovieMap.Juxtaposition
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.Coherence

/-!
The gluing operations and their coherence maps descend to total homology and commute with
specialization.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso
variable {a b c d g h i j k : BoundaryDegree} {t : Base}
variable {S T : Morita.BundledCategory}

abbrev HomologyMap (u v : WebComplexes t a b) := (WebComplexes t a b).cohomology u v

abbrev HomologyIso (u v : WebComplexes t a b) := (WebComplexes t a b).Iso u v

abbrev identityIso (u : WebComplexes t a b) : HomologyIso u u := .refl _ _

abbrev identityMap (u : WebComplexes t a b) : HomologyMap u u := (WebComplexes t a b).one _

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

section
variable {u u' u'' : WebComplexes t a b}

def RespectsFrame (A : LabeledFrame u) (B : LabeledFrame u') (p : HomologyIso u u') :=
  ∃ F, ResolutionCube.RespectsFrame A B F ∧ p = F.iso

section Layout

open OAI.CategoryTheory.TwistedComplex
variable {x y z : S} {x' y' : T}

lemma iso_trans (p : ChainIso S x y) (q : ChainIso S y z) :
    (p.trans q).iso = p.iso.trans q.iso :=
  unique ((Represents.val _).unique ((Represents.val q).mul (Represents.val p)))

lemma iso_map (F : S ⥤₀ T) (p : ChainIso S x y) :
    (p.map F).iso = p.iso.mapFunctor F :=
  unique ((Represents.val _).unique ((Represents.val p).map F))

lemma iso_outer (p : ChainIso S x y) (q : ChainIso T x' y') :
    (p.outer q).iso = p.iso.tensor q.iso :=
  unique ((Represents.val _).unique ((Represents.val p).outer (Represents.val q)))

end Layout

section
variable {A : LabeledFrame u} {B : LabeledFrame u'} {C : LabeledFrame u''}

lemma respectsFrame {F} (h : ResolutionCube.RespectsFrame A B F) :
    MovieMap.RespectsFrame A B F.iso := ⟨_, h, rfl⟩

lemma RespectsFrame.refl (A : LabeledFrame u) : MovieMap.RespectsFrame A A (identityIso u) :=
  respectsFrame (.refl A)

lemma RespectsFrame.trans {p q} (h : MovieMap.RespectsFrame A B p)
    (g : MovieMap.RespectsFrame B C q) :
    MovieMap.RespectsFrame A C (p.trans q) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, g, rfl⟩ := g
  exact ⟨_, h.trans g, (iso_trans ..).symm⟩

lemma RespectsFrame.symm {p} (h : MovieMap.RespectsFrame A B p) :
    MovieMap.RespectsFrame B A p.symm := by
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨_, h.symm, rfl⟩

lemma RespectsFrame.names {p} (h : MovieMap.RespectsFrame A B p) : A.names.Perm B.names :=
  h.choose_spec.1.names

lemma RespectsFrame.unique {p q} (h : MovieMap.RespectsFrame A B p)
    (g : MovieMap.RespectsFrame A B q)
    (d : A.names.Nodup) : p = q := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, g, rfl⟩ := g
  rw [h.unique g d]

end

section
variable {v v' v'' : WebComplexes t b c}
variable {u₁ u₂ : WebComplexes t a b} {v₁ v₂ : WebComplexes t b c}

def stackMaps (f : HomologyMap u u') (g : HomologyMap v v') :
    HomologyMap (ResolutionCube.stack u v) (ResolutionCube.stack u' v') :=
  StrictFunctor.mapCohomology₂ (stackFunctor t) f g

def stackIsos (p : HomologyIso u u') (q : HomologyIso v v') :
    HomologyIso (ResolutionCube.stack u v) (ResolutionCube.stack u' v') :=
  onPair (stackFunctor t) p q

lemma stackMaps_gr {s t₀} {f : HomologyMap u u'} {g : HomologyMap v v'}
    (hs : Morita.Homogeneous s f) (ht : Morita.Homogeneous t₀ g) : Morita.Homogeneous (s+t₀)
      (stackMaps f g) :=
  h₂_gr _ hs ht

lemma stackMaps_identityMap (u : WebComplexes t a b) (v : WebComplexes t b c) :
    stackMaps (identityMap u) (identityMap v) = identityMap (ResolutionCube.stack u v) := h₂_one ..

lemma stackMaps_mul (f' : HomologyMap u' u'') (f : HomologyMap u u')
    (g' : HomologyMap v' v'') (g : HomologyMap v v')
    (e : HomogeneousInDegreeZero g' ∨ HomogeneousInDegreeZero f) :
    stackMaps (f' ⋄ f) (g' ⋄ g) = stackMaps f' g' ⋄ stackMaps f g :=
  h₂_mul _ _ _ _ _ e

lemma stackMaps_square {p : HomologyIso u u₁} {p' : HomologyIso u' u₂}
    {q : HomologyIso v v₁} {q' : HomologyIso v' v₂}
    {f f' g g'} (a : Square p p' f f') (b : Square q q' g g') :
    Square (stackIsos p q) (stackIsos p' q') (stackMaps f g) (stackMaps f' g') :=
  a.onPair _ b

lemma stackIsos_identityIso (u : WebComplexes t a b) (v : WebComplexes t b c) :
    stackIsos (identityIso u) (identityIso v) = identityIso (ResolutionCube.stack u v) :=
  onPair_refl ..

variable (p : HomologyIso u u') (q : HomologyIso v v')

lemma stackIsos_symm : stackIsos p.symm q.symm = (stackIsos p q).symm := rfl

lemma stackIsos_trans (p' : HomologyIso u' u'') (q' : HomologyIso v' v'') :
    stackIsos (p.trans p') (q.trans q') = (stackIsos p q).trans (stackIsos p' q') :=
  onPair_trans ..

variable {p q}

lemma RespectsFrame.stack {A A' B B'}
    (h : MovieMap.RespectsFrame A A' p) (g : MovieMap.RespectsFrame B B' q) :
    MovieMap.RespectsFrame (A.stack B) (A'.stack B') (stackIsos p q) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, g, rfl⟩ := g
  refine ⟨_, h.stack g, ?_⟩
  unfold stackMap
  rw [iso_map, iso_outer]
  rfl

end

variable (l : i = a+c) (r : j = b+d)
variable {v v' v'' : WebComplexes t c d}
variable {u₁ u₂ : WebComplexes t a b} {v₁ v₂ : WebComplexes t c d}

def sideMaps (f : HomologyMap u u') (g : HomologyMap v v') :
    HomologyMap (juxtapose l r u v) (juxtapose l r u' v') :=
  StrictFunctor.mapCohomology₂ (sideFunctor l r t) f g

def sideIsos (p : HomologyIso u u') (q : HomologyIso v v') :
    HomologyIso (juxtapose l r u v) (juxtapose l r u' v') :=
  onPair (sideFunctor l r t) p q

lemma sideMaps_gr {s t₀} {f : HomologyMap u u'} {g : HomologyMap v v'}
    (hs : Morita.Homogeneous s f) (ht : Morita.Homogeneous t₀ g) : Morita.Homogeneous (s+t₀)
      (sideMaps l r f g) :=
  h₂_gr _ hs ht

lemma sideMaps_identityMap (u : WebComplexes t a b) (v : WebComplexes t c d) :
    sideMaps l r (identityMap u) (identityMap v) = identityMap (juxtapose l r u v) := h₂_one ..

lemma sideMaps_mul (f' : HomologyMap u' u'') (f : HomologyMap u u')
    (g' : HomologyMap v' v'') (g : HomologyMap v v')
    (e : HomogeneousInDegreeZero g' ∨ HomogeneousInDegreeZero f) :
    sideMaps l r (f' ⋄ f) (g' ⋄ g) = sideMaps l r f' g' ⋄ sideMaps l r f g :=
  h₂_mul _ _ _ _ _ e

lemma sideMaps_square {p : HomologyIso u u₁} {p' : HomologyIso u' u₂}
    {q : HomologyIso v v₁} {q' : HomologyIso v' v₂}
    {f f' g g'} (a : Square p p' f f') (b : Square q q' g g') :
    Square (sideIsos l r p q) (sideIsos l r p' q') (sideMaps l r f g) (sideMaps l r f' g') :=
  a.onPair _ b

lemma sideIsos_identityIso (u : WebComplexes t a b) (v : WebComplexes t c d) :
    sideIsos l r (identityIso u) (identityIso v) = identityIso (juxtapose l r u v) :=
  onPair_refl ..

variable (p : HomologyIso u u') (q : HomologyIso v v')

lemma sideIsos_symm : sideIsos l r p.symm q.symm = (sideIsos l r p q).symm := rfl

lemma sideIsos_trans (p' : HomologyIso u' u'') (q' : HomologyIso v' v'') :
    sideIsos l r (p.trans p') (q.trans q') = (sideIsos l r p q).trans (sideIsos l r p' q') :=
  onPair_trans ..

variable {p q}

lemma RespectsFrame.side {A A' B B'}
    (h : MovieMap.RespectsFrame A A' p) (g : MovieMap.RespectsFrame B B' q) :
    MovieMap.RespectsFrame (A.side B l r) (A'.side B' l r) (sideIsos l r p q) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, g, rfl⟩ := g
  refine ⟨_, h.side l r g, ?_⟩
  unfold sideMap
  rw [iso_map, iso_outer]
  rfl

end

variable {u u' u'' u₁ u₂ : WebComplexes .formal a b}

def reduceMap (f : HomologyMap u u') :
    HomologyMap (ResolutionCube.reduce u) (ResolutionCube.reduce u') :=
  StrictFunctor.mapCohomology reductionFunctor f

def reduceIso (p : HomologyIso u u') :
    HomologyIso (ResolutionCube.reduce u) (ResolutionCube.reduce u') :=
  p.mapFunctor reductionFunctor

lemma reduceMap_gr {s} {f : HomologyMap u u'} (hs : Morita.Homogeneous s f) :
    Morita.Homogeneous s (reduceMap f) :=
  (StrictFunctor.mapCohomology reductionFunctor).map_degree hs

lemma reduceMap_identityMap (u : WebComplexes .formal a b) :
    reduceMap (identityMap u) = identityMap (ResolutionCube.reduce u) := map_one_h ..

lemma reduceMap_mul (f' : HomologyMap u' u'') (f : HomologyMap u u') :
    reduceMap (f' ⋄ f) = reduceMap f' ⋄ reduceMap f :=
  map_mul_h ..

lemma reduceMap_square {p : HomologyIso u u₁} {p' : HomologyIso u' u₂}
    {f f'} (a : Square p p' f f') :
    Square (reduceIso p) (reduceIso p') (reduceMap f) (reduceMap f') :=
  a.mapFunctor _

lemma reduceIso_identityIso (u : WebComplexes .formal a b) :
    reduceIso (identityIso u) = identityIso (ResolutionCube.reduce u) :=
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.mapFunctor_refl ..

variable (p : HomologyIso u u')

lemma reduceIso_trans (p' : HomologyIso u' u'') :
    reduceIso (p.trans p') = (reduceIso p).trans (reduceIso p') :=
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.mapFunctor_trans ..

variable {p}

lemma RespectsFrame.reduce {A B} (h : MovieMap.RespectsFrame A B p) :
    MovieMap.RespectsFrame A.specialize B.specialize (reduceIso p) := by
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨_, h.specialize, (iso_map ..).symm⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso
variable {a b c d g h i j k : BoundaryDegree} {t : Base}
variable {S T : Morita.BundledCategory}

open OAI.CategoryTheory.TwistedComplex

section
variable {u u' : WebComplexes t a b}

lemma wire_holds (u : WebComplexes t a b) : Represents (unit _ u) (identityMap u) := .unit _ u

lemma stackMaps_holds {v v' : WebComplexes t b c}
    {x : HomologyMap u u'} {y : HomologyMap v v'} {p q}
    (s : Represents p x) (t' : Represents q y) :
    Represents (CategoryTheory.TwistedComplex.map (stackFunctor t) (p ⊗₀ q)) (stackMaps x y) :=
  s.binary _ t'

lemma sideMaps_holds (l : i = a+c) (r : j = b+d)
    {v v' : WebComplexes t c d}
    {x : HomologyMap u u'} {y : HomologyMap v v'} {p q}
    (s : Represents p x) (t' : Represents q y) :
    Represents (CategoryTheory.TwistedComplex.map (sideFunctor l r t) (p ⊗₀ q))
      (sideMaps l r x y) :=
  s.binary _ t'

end

lemma reduceMap_holds {u u' : WebComplexes .formal a b} {x : HomologyMap u u'} {p}
    (s : Represents p x) : Represents (CategoryTheory.TwistedComplex.map reductionFunctor p)
      (reduceMap x) :=
  s.map _

lemma wire_square {x y x' y' : S}
    (p : ChainIso S x x') (q : ChainIso S y y')
    {a : S.cohomology x y} {b : S.cohomology x' y'} {f g}
    (s : Represents f a) (t : Represents g b)
    (h : q.val ⊚₀ f = g ⊚₀ p.val) :
    Square p.iso q.iso a b := by
  apply Represents.unique ((Represents.val q).mul s)
  rw [h]
  exact t.mul (.val p)

private lemma crossing {A B : Cochain} (x : Morita.Cohomology A) (y : Morita.Cohomology B)
    (h : HomogeneousInDegreeZero x ∨ HomogeneousInDegreeZero y) :
    ∃ p q, Represents p x ∧ Represents q y ∧
      ((∃ i, Homogeneous (0, i) p) ∨ ∃ i, Homogeneous (0, i) q) := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · obtain ⟨_, l, s⟩ := rep_homogeneous h
    obtain ⟨_, t⟩ := rep y
    exact ⟨_, _, s, t, .inl ⟨_, l⟩⟩
  · obtain ⟨_, l, t⟩ := rep_homogeneous h
    obtain ⟨_, s⟩ := rep x
    exact ⟨_, _, s, t, .inr ⟨_, l⟩⟩

private lemma crossXY_even (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {u₁ v₁ : WebComplexes t a b} {u₂ v₂ : WebComplexes t b c}
    {u₃ v₃ : WebComplexes t d g} {u₄ v₄ : WebComplexes t g h}
    (f₁ : (WebComplexes t a b).homComplex u₁ v₁) (f₂ : (WebComplexes t b c).homComplex u₂ v₂)
    (f₃ : (WebComplexes t d g).homComplex u₃ v₃) (f₄ : (WebComplexes t g h).homComplex u₄ v₄)
    (e : (∃ i, Homogeneous (0, i) f₂) ∨ ∃ i, Homogeneous (0, i) f₃) :
    (ResolutionCube.interchange l m r v₁ v₂ v₃ v₄).val ⊚₀
      CategoryTheory.TwistedComplex.map (sideFunctor l r t) (CategoryTheory.TwistedComplex.map
          (stackFunctor t) (f₁ ⊗₀ f₂) ⊗₀ CategoryTheory.TwistedComplex.map (stackFunctor t)
          (f₃ ⊗₀ f₄)) =
    CategoryTheory.TwistedComplex.map (stackFunctor t) (CategoryTheory.TwistedComplex.map
        (sideFunctor l m t) (f₁ ⊗₀ f₃) ⊗₀ CategoryTheory.TwistedComplex.map (sideFunctor m r t)
        (f₂ ⊗₀ f₄)) ⊚₀
      (ResolutionCube.interchange l m r u₁ u₂ u₃ u₄).val := by
  rcases e with ⟨_,l₂⟩|⟨_,l₃⟩
  · induction f₃ using ((WebComplexes t d g).homComplex u₃ v₃).cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [ResolutionCube.interchange_nat _ _ _ _ _ _ _ l₂ h]; simp [koszulSign]
  · induction f₂ using ((WebComplexes t b c).homComplex u₂ v₂).cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [ResolutionCube.interchange_nat _ _ _ _ _ _ _ h l₃]; simp [koszulSign]

abbrev stackLeftUnitIso
    (u1 : WebComplexes t a b) :
    HomologyIso (ResolutionCube.stack (unitComplex t a) u1) u1 :=
  (ResolutionCube.stackLeftUnitor u1).iso

lemma RespectsFrame.xLeft {u1 : WebComplexes t a b}
    (A1 : LabeledFrame u1) :
    MovieMap.RespectsFrame (LabeledFrame.stack (LabeledFrame.through t a) A1)
      A1 (stackLeftUnitIso u1) :=
  respectsFrame (RespectsFrame.stackLeftUnitor A1)

lemma xLeft_square {u1 v1 : WebComplexes t a b}
    (f1 : HomologyMap u1 v1) :
    Square (stackLeftUnitIso u1) (stackLeftUnitIso v1)
      (stackMaps (identityMap (unitComplex t a)) f1) f1 := by
  obtain ⟨x1, h1⟩ := rep f1
  exact wire_square _ _
    (stackMaps_holds (wire_holds (unitComplex t a)) h1)
    h1
    (ResolutionCube.stackLeftUnitor_nat  x1)

lemma xLeft_homologyIso {u1 v1 : WebComplexes t a b}
    (p1 : HomologyIso u1 v1) :
    (stackIsos (identityIso (unitComplex t a)) p1).trans (stackLeftUnitIso v1) =
    (stackLeftUnitIso u1).trans p1 :=
  (square_val ..).mp
    (xLeft_square  p1.val)

abbrev stackRightUnitIso
    (u1 : WebComplexes t a b) :
    HomologyIso (ResolutionCube.stack u1 (unitComplex t b)) u1 :=
  (ResolutionCube.stackRightUnitor u1).iso

lemma RespectsFrame.xRight {u1 : WebComplexes t a b}
    (A1 : LabeledFrame u1) :
    MovieMap.RespectsFrame (LabeledFrame.stack A1 (LabeledFrame.through t b))
      A1 (stackRightUnitIso u1) :=
  respectsFrame (RespectsFrame.stackRightUnitor A1)

lemma xRight_square {u1 v1 : WebComplexes t a b}
    (f1 : HomologyMap u1 v1) :
    Square (stackRightUnitIso u1) (stackRightUnitIso v1)
      (stackMaps f1 (identityMap (unitComplex t b))) f1 := by
  obtain ⟨x1, h1⟩ := rep f1
  exact wire_square _ _
    (stackMaps_holds h1 (wire_holds (unitComplex t b)))
    h1
    (ResolutionCube.stackRightUnitor_nat  x1)

lemma xRight_homologyIso {u1 v1 : WebComplexes t a b}
    (p1 : HomologyIso u1 v1) :
    (stackIsos p1 (identityIso (unitComplex t b))).trans (stackRightUnitIso v1) =
    (stackRightUnitIso u1).trans p1 :=
  (square_val ..).mp
    (xRight_square  p1.val)

abbrev sideLeftUnitIso
    (u1 : WebComplexes t a b) :
    HomologyIso (juxtapose (zeroAddSymm _) (zeroAddSymm _) (unitComplex t 0) u1) u1 :=
  (ResolutionCube.sideLeftUnitor u1).iso

lemma RespectsFrame.yLeft {u1 : WebComplexes t a b}
    (A1 : LabeledFrame u1) :
    MovieMap.RespectsFrame (LabeledFrame.side (LabeledFrame.through t 0) A1 (zeroAddSymm _)
        (zeroAddSymm _))
      A1 (sideLeftUnitIso u1) :=
  respectsFrame (RespectsFrame.sideLeftUnitor A1)

lemma yLeft_square {u1 v1 : WebComplexes t a b}
    (f1 : HomologyMap u1 v1) :
    Square (sideLeftUnitIso u1) (sideLeftUnitIso v1)
      (sideMaps (zeroAddSymm _) (zeroAddSymm _) (identityMap (unitComplex t 0)) f1) f1 := by
  obtain ⟨x1, h1⟩ := rep f1
  exact wire_square _ _
    (sideMaps_holds (zeroAddSymm _) (zeroAddSymm _) (wire_holds (unitComplex t 0)) h1)
    h1
    (ResolutionCube.sideLeftUnitor_nat  x1)

lemma yLeft_homologyIso {u1 v1 : WebComplexes t a b}
    (p1 : HomologyIso u1 v1) :
    (sideIsos (zeroAddSymm _) (zeroAddSymm _) (identityIso (unitComplex t 0)) p1).trans
      (sideLeftUnitIso v1) =
    (sideLeftUnitIso u1).trans p1 :=
  (square_val ..).mp
    (yLeft_square  p1.val)

abbrev sideRightUnitIso
    (u1 : WebComplexes t a b) :
    HomologyIso (juxtapose (addZeroSymm _) (addZeroSymm _) u1 (unitComplex t 0)) u1 :=
  (ResolutionCube.sideRightUnitor u1).iso

lemma RespectsFrame.yRight {u1 : WebComplexes t a b}
    (A1 : LabeledFrame u1) :
    MovieMap.RespectsFrame (LabeledFrame.side A1 (LabeledFrame.through t 0) (addZeroSymm _)
        (addZeroSymm _))
      A1 (sideRightUnitIso u1) :=
  respectsFrame (RespectsFrame.sideRightUnitor A1)

lemma yRight_square {u1 v1 : WebComplexes t a b}
    (f1 : HomologyMap u1 v1) :
    Square (sideRightUnitIso u1) (sideRightUnitIso v1)
      (sideMaps (addZeroSymm _) (addZeroSymm _) f1 (identityMap (unitComplex t 0))) f1 := by
  obtain ⟨x1, h1⟩ := rep f1
  exact wire_square _ _
    (sideMaps_holds (addZeroSymm _) (addZeroSymm _) h1 (wire_holds (unitComplex t 0)))
    h1
    (ResolutionCube.sideRightUnitor_nat  x1)

lemma yRight_homologyIso {u1 v1 : WebComplexes t a b}
    (p1 : HomologyIso u1 v1) :
    (sideIsos (addZeroSymm _) (addZeroSymm _) p1 (identityIso (unitComplex t 0))).trans
      (sideRightUnitIso v1) =
    (sideRightUnitIso u1).trans p1 :=
  (square_val ..).mp
    (yRight_square  p1.val)

abbrev stackAssocIso
    (u1 : WebComplexes t a b) (u2 : WebComplexes t b c) (u3 : WebComplexes t c d) :
    HomologyIso (ResolutionCube.stack (ResolutionCube.stack u1 u2) u3)
      (ResolutionCube.stack u1 (ResolutionCube.stack u2 u3)) :=
  (ResolutionCube.stackAssoc u1 u2 u3).iso

lemma RespectsFrame.xAssoc {u1 : WebComplexes t a b} {u2 : WebComplexes t b c}
    {u3 : WebComplexes t c d}
    (A1 : LabeledFrame u1) (A2 : LabeledFrame u2) (A3 : LabeledFrame u3) :
    MovieMap.RespectsFrame (LabeledFrame.stack (LabeledFrame.stack A1 A2) A3)
      (LabeledFrame.stack A1 (LabeledFrame.stack A2 A3)) (stackAssocIso u1 u2 u3) :=
  respectsFrame (RespectsFrame.stackAssoc A1 A2 A3)

lemma xAssoc_square {u1 v1 : WebComplexes t a b} {u2 v2 : WebComplexes t b c}
    {u3 v3 : WebComplexes t c d}
    (f1 : HomologyMap u1 v1) (f2 : HomologyMap u2 v2) (f3 : HomologyMap u3 v3) :
    Square (stackAssocIso u1 u2 u3) (stackAssocIso v1 v2 v3)
      (stackMaps (stackMaps f1 f2) f3) (stackMaps f1 (stackMaps f2 f3)) := by
  obtain ⟨x1, h1⟩ := rep f1
  obtain ⟨x2, h2⟩ := rep f2
  obtain ⟨x3, h3⟩ := rep f3
  exact wire_square _ _
    (stackMaps_holds (stackMaps_holds h1 h2) h3)
    (stackMaps_holds h1 (stackMaps_holds h2 h3))
    (ResolutionCube.stackAssoc_nat  x1 x2 x3)

lemma xAssoc_homologyIso {u1 v1 : WebComplexes t a b} {u2 v2 : WebComplexes t b c}
    {u3 v3 : WebComplexes t c d}
    (p1 : HomologyIso u1 v1) (p2 : HomologyIso u2 v2) (p3 : HomologyIso u3 v3) :
    (stackIsos (stackIsos p1 p2) p3).trans (stackAssocIso v1 v2 v3) =
    (stackAssocIso u1 u2 u3).trans (stackIsos p1 (stackIsos p2 p3)) :=
  (square_val ..).mp
    (xAssoc_square  p1.val p2.val p3.val)

abbrev sideAssocIso (l : TripleSum a c g i) (r : TripleSum b d h j)
    (u1 : WebComplexes t a b) (u2 : WebComplexes t c d) (u3 : WebComplexes t g h) :
    HomologyIso (juxtapose l.left r.left (juxtapose l.ab r.ab u1 u2) u3)
      (juxtapose l.right r.right u1 (juxtapose l.bc r.bc u2 u3)) :=
  (ResolutionCube.sideAssoc l r u1 u2 u3).iso

lemma RespectsFrame.yAssoc (l : TripleSum a c g i) (r : TripleSum b d h j)
    {u1 : WebComplexes t a b} {u2 : WebComplexes t c d} {u3 : WebComplexes t g h}
    (A1 : LabeledFrame u1) (A2 : LabeledFrame u2) (A3 : LabeledFrame u3) :
    MovieMap.RespectsFrame (LabeledFrame.side (LabeledFrame.side A1 A2 l.ab r.ab) A3 l.left r.left)
      (LabeledFrame.side A1 (LabeledFrame.side A2 A3 l.bc r.bc) l.right r.right)
        (sideAssocIso l r u1 u2 u3) :=
  respectsFrame (RespectsFrame.sideAssoc l r A1 A2 A3)

lemma yAssoc_square (l : TripleSum a c g i) (r : TripleSum b d h j)
    {u1 v1 : WebComplexes t a b} {u2 v2 : WebComplexes t c d} {u3 v3 : WebComplexes t g h}
    (f1 : HomologyMap u1 v1) (f2 : HomologyMap u2 v2) (f3 : HomologyMap u3 v3) :
    Square (sideAssocIso l r u1 u2 u3) (sideAssocIso l r v1 v2 v3)
      (sideMaps l.left r.left (sideMaps l.ab r.ab f1 f2) f3) (sideMaps l.right r.right f1
          (sideMaps l.bc r.bc f2 f3)) := by
  obtain ⟨x1, h1⟩ := rep f1
  obtain ⟨x2, h2⟩ := rep f2
  obtain ⟨x3, h3⟩ := rep f3
  exact wire_square _ _
    (sideMaps_holds l.left r.left (sideMaps_holds l.ab r.ab h1 h2) h3)
    (sideMaps_holds l.right r.right h1 (sideMaps_holds l.bc r.bc h2 h3))
    (ResolutionCube.sideAssoc_nat l r x1 x2 x3)

lemma yAssoc_homologyIso (l : TripleSum a c g i) (r : TripleSum b d h j)
    {u1 v1 : WebComplexes t a b} {u2 v2 : WebComplexes t c d} {u3 v3 : WebComplexes t g h}
    (p1 : HomologyIso u1 v1) (p2 : HomologyIso u2 v2) (p3 : HomologyIso u3 v3) :
    (sideIsos l.left r.left (sideIsos l.ab r.ab p1 p2) p3).trans (sideAssocIso l r v1 v2 v3) =
    (sideAssocIso l r u1 u2 u3).trans (sideIsos l.right r.right p1 (sideIsos l.bc r.bc p2 p3)) :=
  (square_val ..).mp
    (yAssoc_square l r p1.val p2.val p3.val)

abbrev interchangeIso (l : i = a+d) (m : k = b+g) (r : j = c+h)
    (u1 : WebComplexes t a b) (u2 : WebComplexes t b c) (u3 : WebComplexes t d g)
      (u4 : WebComplexes t g h) :
    HomologyIso (juxtapose l r (ResolutionCube.stack u1 u2) (ResolutionCube.stack u3 u4))
      (ResolutionCube.stack (juxtapose l m u1 u3) (juxtapose m r u2 u4)) :=
  (ResolutionCube.interchange l m r u1 u2 u3 u4).iso

lemma RespectsFrame.crossXY (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {u1 : WebComplexes t a b} {u2 : WebComplexes t b c} {u3 : WebComplexes t d g}
      {u4 : WebComplexes t g h}
    (A1 : LabeledFrame u1) (A2 : LabeledFrame u2) (A3 : LabeledFrame u3) (A4 : LabeledFrame u4) :
    MovieMap.RespectsFrame (LabeledFrame.side (LabeledFrame.stack A1 A2)
        (LabeledFrame.stack A3 A4) l r)
      (LabeledFrame.stack (LabeledFrame.side A1 A3 l m) (LabeledFrame.side A2 A4 m r))
        (interchangeIso l m r u1 u2 u3 u4) :=
  respectsFrame (RespectsFrame.interchange l m r A1 A2 A3 A4)

lemma crossXY_square (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {u1 v1 : WebComplexes t a b} {u2 v2 : WebComplexes t b c} {u3 v3 : WebComplexes t d g}
      {u4 v4 : WebComplexes t g h}
    (f1 : HomologyMap u1 v1) (f2 : HomologyMap u2 v2) (f3 : HomologyMap u3 v3)
      (f4 : HomologyMap u4 v4)
    (e : HomogeneousInDegreeZero f2 ∨ HomogeneousInDegreeZero f3) :
    Square (interchangeIso l m r u1 u2 u3 u4) (interchangeIso l m r v1 v2 v3 v4)
      (sideMaps l r (stackMaps f1 f2) (stackMaps f3 f4)) (stackMaps (sideMaps l m f1 f3)
          (sideMaps m r f2 f4)) := by
  obtain ⟨x1, h1⟩ := rep f1
  obtain ⟨x4, h4⟩ := rep f4
  obtain ⟨x2, x3, h2, h3, e⟩ := crossing f2 f3 e
  exact wire_square _ _
    (sideMaps_holds l r (stackMaps_holds h1 h2) (stackMaps_holds h3 h4))
    (stackMaps_holds (sideMaps_holds l m h1 h3) (sideMaps_holds m r h2 h4))
    (crossXY_even l m r x1 x2 x3 x4 e)

lemma crossXY_homologyIso (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {u1 v1 : WebComplexes t a b} {u2 v2 : WebComplexes t b c} {u3 v3 : WebComplexes t d g}
      {u4 v4 : WebComplexes t g h}
    (p1 : HomologyIso u1 v1) (p2 : HomologyIso u2 v2) (p3 : HomologyIso u3 v3)
      (p4 : HomologyIso u4 v4) :
    (sideIsos l r (stackIsos p1 p2) (stackIsos p3 p4)).trans (interchangeIso l m r v1 v2 v3 v4) =
    (interchangeIso l m r u1 u2 u3 u4).trans (stackIsos (sideIsos l m p1 p3)
        (sideIsos m r p2 p4)) :=
  (square_val ..).mp
    (crossXY_square l m r p1.val p2.val p3.val p4.val (.inl ⟨0, p2.degree⟩))

abbrev reduceStackIso
    (u1 : WebComplexes .formal a b) (u2 : WebComplexes .formal b c) :
    HomologyIso (ResolutionCube.stack (ResolutionCube.reduce u1) (ResolutionCube.reduce u2))
      (ResolutionCube.reduce (ResolutionCube.stack u1 u2)) :=
  (reduceStack u1 u2).iso

lemma RespectsFrame.reduceX {u1 : WebComplexes .formal a b} {u2 : WebComplexes .formal b c}
    (A1 : LabeledFrame u1) (A2 : LabeledFrame u2) :
    MovieMap.RespectsFrame (LabeledFrame.stack (LabeledFrame.specialize A1)
        (LabeledFrame.specialize A2))
      (LabeledFrame.specialize (LabeledFrame.stack A1 A2)) (reduceStackIso u1 u2) :=
  respectsFrame (RespectsFrame.reduceStack A1 A2)

lemma reduceX_square {u1 v1 : WebComplexes .formal a b} {u2 v2 : WebComplexes .formal b c}
    (f1 : HomologyMap u1 v1) (f2 : HomologyMap u2 v2) :
    Square (reduceStackIso u1 u2) (reduceStackIso v1 v2)
      (stackMaps (reduceMap f1) (reduceMap f2)) (reduceMap (stackMaps f1 f2)) := by
  obtain ⟨x1, h1⟩ := rep f1
  obtain ⟨x2, h2⟩ := rep f2
  exact wire_square _ _
    (stackMaps_holds (reduceMap_holds h1) (reduceMap_holds h2))
    (reduceMap_holds (stackMaps_holds h1 h2))
    (reduceStack_nat  x1 x2)

lemma reduceX_homologyIso {u1 v1 : WebComplexes .formal a b} {u2 v2 : WebComplexes .formal b c}
    (p1 : HomologyIso u1 v1) (p2 : HomologyIso u2 v2) :
    (stackIsos (reduceIso p1) (reduceIso p2)).trans (reduceStackIso v1 v2) =
    (reduceStackIso u1 u2).trans (reduceIso (stackIsos p1 p2)) :=
  (square_val ..).mp
    (reduceX_square  p1.val p2.val)

abbrev reduceSideIso (l : i = a+c) (r : j = b+d)
    (u1 : WebComplexes .formal a b) (u2 : WebComplexes .formal c d) :
    HomologyIso (juxtapose l r (ResolutionCube.reduce u1) (ResolutionCube.reduce u2))
      (ResolutionCube.reduce (juxtapose l r u1 u2)) :=
  (reduceSide l r u1 u2).iso

lemma RespectsFrame.reduceY (l : i = a+c) (r : j = b+d) {u1 : WebComplexes .formal a b}
    {u2 : WebComplexes .formal c d}
    (A1 : LabeledFrame u1) (A2 : LabeledFrame u2) :
    MovieMap.RespectsFrame (LabeledFrame.side (LabeledFrame.specialize A1)
        (LabeledFrame.specialize A2) l r)
      (LabeledFrame.specialize (LabeledFrame.side A1 A2 l r)) (reduceSideIso l r u1 u2) :=
  respectsFrame (RespectsFrame.reduceSide l r A1 A2)

lemma reduceY_square (l : i = a+c) (r : j = b+d) {u1 v1 : WebComplexes .formal a b}
    {u2 v2 : WebComplexes .formal c d}
    (f1 : HomologyMap u1 v1) (f2 : HomologyMap u2 v2) :
    Square (reduceSideIso l r u1 u2) (reduceSideIso l r v1 v2)
      (sideMaps l r (reduceMap f1) (reduceMap f2)) (reduceMap (sideMaps l r f1 f2)) := by
  obtain ⟨x1, h1⟩ := rep f1
  obtain ⟨x2, h2⟩ := rep f2
  exact wire_square _ _
    (sideMaps_holds l r (reduceMap_holds h1) (reduceMap_holds h2))
    (reduceMap_holds (sideMaps_holds l r h1 h2))
    (reduceSide_nat l r x1 x2)

lemma reduceY_homologyIso (l : i = a+c) (r : j = b+d) {u1 v1 : WebComplexes .formal a b}
    {u2 v2 : WebComplexes .formal c d}
    (p1 : HomologyIso u1 v1) (p2 : HomologyIso u2 v2) :
    (sideIsos l r (reduceIso p1) (reduceIso p2)).trans (reduceSideIso l r v1 v2) =
    (reduceSideIso l r u1 u2).trans (reduceIso (sideIsos l r p1 p2)) :=
  (square_val ..).mp
    (reduceY_square l r p1.val p2.val)

abbrev sideUnitIso (l : c = a+b) (t : Base)
     :
    HomologyIso (juxtapose l l (unitComplex t a) (unitComplex t b)) (unitComplex t c) :=
  (sideThrough l t).iso

lemma RespectsFrame.yProductRegion (l : c = a+b) (t : Base)
     :
    MovieMap.RespectsFrame (LabeledFrame.side (LabeledFrame.through t a)
        (LabeledFrame.through t b) l l)
      (LabeledFrame.through t c) (sideUnitIso l t) :=
  respectsFrame (RespectsFrame.sideThrough l t)

abbrev reduceUnitIso (a : BoundaryDegree)
     :
    HomologyIso (unitComplex .special a) (ResolutionCube.reduce (unitComplex .formal a)) :=
  (reduceUnit a).iso

lemma RespectsFrame.reduceI (a : BoundaryDegree)
     :
    MovieMap.RespectsFrame (LabeledFrame.through .special a)
      (LabeledFrame.specialize (LabeledFrame.through .formal a)) (reduceUnitIso a) :=
  respectsFrame (RespectsFrame.reduceUnit a)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
