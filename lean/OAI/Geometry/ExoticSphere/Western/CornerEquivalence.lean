import OAI.Geometry.ExoticSphere.VacuumGluing

/-!
Pointed maps that are isomorphisms on the generating objects induce equivalences on the restricted
corner.
-/

/-! ## Null equivalences -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Compression
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Function

variable {X Y Z : PointedCategory}

def IsoOnRows (U : X → Prop) (v w : KernelClass X Y) : Prop :=
  ∃ V W : Morita.PointedBimodule X.A Y.A X.basepoint Y.basepoint,
    V.kernelClass = v ∧ W.kernelClass = w ∧
      ∃ p : Morita.PointedMap V W, ∀ i, U i → ∀ j, Bijective (p.map.cohomMap (i := i) (j := j))

lemma isoOnRows_iff
    {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i j}
    {U : I → Prop} {V W : Morita.PointedBimodule A B i j} :
    IsoOnRows U V.kernelClass W.kernelClass ↔
      ∃ p : Morita.PointedMap V W, ∀ i, U i → ∀ j, Bijective (p.map.cohomMap (i := i)
          (j := j)) := by
  refine ⟨?_, fun h => ⟨_, _, rfl, rfl, h⟩⟩
  rintro ⟨_, _, a, b, p, d⟩
  obtain ⟨l⟩ := KernelClass.eq_iff.mp a.symm
  obtain ⟨r⟩ := KernelClass.eq_iff.mp b
  refine ⟨l.toPointedMap.trans (p.trans r.toPointedMap), fun i h j => ?_⟩
  have k := (r.map.bijective ..).comp ((d i h j).comp (l.map.bijective ..))
  have e (x : V.bimodule.cohomology i j) :
      (l.toPointedMap.trans (p.trans r.toPointedMap)).map.cohomMap x = r.map.cohomMap (p.map.cohomMap (l.map.cohomMap x)) := by
    simp only [Morita.PointedZigzag.trans, Morita.PointedZigzag.toPointedMap,
        Morita.Zigzag.trans_cohomMap, Morita.Zigzag.toDerivedMap_cohomMap]
  rw [show ⇑((l.toPointedMap.trans (p.trans r.toPointedMap)).map.cohomMap) =
    (r.map.cohomMap ∘ p.map.cohomMap ∘ (l.map.cohomMap : V.bimodule.cohomology i j → _)) from funext e]
  exact k

lemma IsoOnRows.cut (f : PointedFunctor X Y)
    {U : Y → Prop} {v w : KernelClass Y Z} (h : IsoOnRows U v w)
    (hU : ∀ x, ∃ y, f.Represents x y ∧ Y.category.BuiltFrom U y) :
    f.kernel ≫ᶜ v = f.kernel ≫ᶜ w := by
  induction f using PointedFunctor.ind with
  | ofPointedQuasiFunctor T a F =>
  obtain ⟨V, W, rfl, rfl, p, hp⟩ := h
  rw [PointedFunctor.kernel_pointedFunctor, ← KernelClass.comp_eq, ← KernelClass.comp_eq]
  refine KernelClass.eq_of_DerivedHom_raw ((F.degree_mark _).barPairing_zero V.point_degree)
    ((F.degree_mark _).barPairing_zero W.point_degree) _
    ?_ (p.prepend (F.pointedAt _)).map_point
  intro i j
  obtain ⟨y, s, k⟩ := hU i
  have b : Bijective (p.map.cohomMap (i := a i) (j := j)) :=
    (k.isomorphic (s.iso (PointedFunctor.represents_pointedFunctor F _ _))).testLeft p.map j (fun x h => hp x h j)
  change Bijective ((p.map.prepend F.bimodule).cohomMap (i := i) (j := j))
  apply (Bijective.of_comp_iff _ (F.barPairing_bij V.bimodule i j)).mp
  simp only [comp_def, Morita.Zigzag.prepend_barPairing]
  exact (F.barPairing_bij ..).comp b

lemma isoOnRows_project (f : PointedFunctor X Y) (w : KernelClass Y Z)
    (ff : f.FullyFaithful) {U : Y → Prop}
    (hU : ∀ y, U y → Y.category.BuiltFrom f.Range y) :
    IsoOnRows U (f.rightAdjoint ≫ᶜ f.kernel ≫ᶜ w) w := by
  induction f using PointedFunctor.ind with
  | ofPointedQuasiFunctor T a F =>
  induction w using KernelClass.ind with | _ W =>
  have r : Morita.RightAdjoint F := F.rightAdjointData
  rw [PointedFunctor.rightAdjoint_pointedFunctor r, PointedFunctor.kernel_pointedFunctor,
      ← KernelClass.comp_eq, ← KernelClass.comp_eq]
  refine isoOnRows_iff.mpr ⟨⟨_, r.applyCounitLeft_h W.point⟩, fun i hi j => ?_⟩
  have k : T.BuiltFrom (Set.range a) i := by
    refine (hU i hi).bind ?_
    rintro z ⟨x, e⟩
    exact (Morita.BundledCategory.BuiltFrom.of (P := Set.range a) ⟨x, rfl⟩).isomorphic
      ((PointedFunctor.represents_pointedFunctor F _ x).iso e)
  refine k.testLeft (r.applyCounitLeft W.bimodule) j ?_
  rintro _ ⟨x, rfl⟩
  exact r.applyCounitLeft_bij ((PointedFunctor.fullyFaithful_pointedFunctor ..).mp ff) _ x j

open OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable Skein.EnhancedSewing Manifold.Gluing
  Manifold.Cutting
variable {b : OpenManifold 2} {M : Manifold.Collars.OrientedManifold 3}

def region (R : PhasedCategories) (c : Gluing) {L N : Manifold.Collars.OrientedBody b}
    (s : Manifold.Collars.OrientedCut M L N) : EnhancedSewing.Corner.ambientCategory R .lifted M →
      Prop :=
  fun x => ∃ y z, x = c.join s 0 y z

variable {R : PhasedCategories} {c : Gluing} {L N : Manifold.Collars.OrientedBody b}
    {s : Manifold.Collars.OrientedCut M L.neg N} {P : EnhancedSewing.Corner.PieceLabels R .lifted L
        X}
    {Q : EnhancedSewing.Corner.PieceLabels R .lifted N Y}

lemma IsoOnRows.corner {v w : KernelClass (EnhancedSewing.Corner.ambientCategory R .lifted M) Z}
    (h : IsoOnRows (region R c s) v w)
    (t : EnhancedSewing.Corner.Presentation c s P Q) :
    t.inclusion.kernel ≫ᶜ v = t.inclusion.kernel ≫ᶜ w :=
  h.cut _ (fun x => ⟨_, t.inclusion_obj x, .of ⟨_, _, rfl⟩⟩)

lemma isoOnRows_corner (t : EnhancedSewing.Corner.Presentation c s P Q)
    (p : P.inclusion.Generates) (q : Q.inclusion.Generates)
    (w : KernelClass (EnhancedSewing.Corner.ambientCategory R .lifted M) Z) :
    IsoOnRows (region R c s) (t.inclusion.rightAdjoint ≫ᶜ t.inclusion.kernel ≫ᶜ w) w :=
  isoOnRows_project _ _ t.fullyFaithful (by rintro _ ⟨x, y, rfl⟩; exact t.builds_gluedLabel p q x y)

end Western.Compression

namespace Western.Compression
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory hiding Arrow

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {i : I} {j : J} {k : K}

def RepresentsClass (M : Morita.Bimodule A B) (x : M.grassmannH i j)
    (p : KernelClass (atObject A i) (atObject B j)) :=
  ∃ (t : M.cohomology i j) (g : Morita.Homogeneous 0 t),
    GrassmannH.pure t = x ∧ (Morita.PointedBimodule.mk M t g).kernelClass = p

namespace RepresentsClass
variable {M N : Morita.Bimodule A B} {x : M.grassmannH i j} {y : N.grassmannH i j}
    {p q : KernelClass (atObject A i) (atObject B j)}

lemma of (P : Morita.PointedBimodule A B i j) :
    RepresentsClass P.bimodule (GrassmannH.pure P.point) P.kernelClass :=
      ⟨_, P.point_degree, rfl, rfl⟩

lemma degree_zero (h : RepresentsClass M x p) : IsPure 0 x := by
  obtain ⟨_, g, rfl, _⟩ := h
  exact pure_spec g

lemma exists_of (h : IsPure 0 x) : ∃ p, RepresentsClass M x p :=
  ⟨_, _, h.1, h.rest, rfl⟩

private lemma cohomology_injective {X : Cochain} {t u : Morita.Cohomology X}
    (g : Morita.Homogeneous 0 t) (h : Morita.Homogeneous 0 u) (e : GrassmannH.pure t =
        GrassmannH.pure u) : t = u := by
  rw [← coeff_pure_zero g, e, coeff_pure_zero h]

lemma unique (h : RepresentsClass M x p) (k : RepresentsClass M x q) : p = q := by
  obtain ⟨t, g, rfl, rfl⟩ := h
  obtain ⟨u, h, e, rfl⟩ := k
  cases cohomology_injective h g e
  rfl

lemma comp {N : Morita.Bimodule B C} {y : N.grassmannH j k}
    {q : KernelClass (atObject B j) (atObject C k)}
    (h : RepresentsClass M x p) (l : RepresentsClass N y q) :
    RepresentsClass (M ⊚ N) (x ⋈ₕ y) (p ≫ᶜ q) := by
  obtain ⟨_, g, rfl, rfl⟩ := h
  obtain ⟨_, h, rfl, rfl⟩ := l
  refine ⟨_, g.barPairing_zero h, ?_, rfl⟩
  exact ((post_pure_left _ g _).trans (map_pure ..)).symm

end RepresentsClass

namespace RepresentsClass

variable {M N : Morita.Bimodule A B} {x : M.grassmannH i j} {y : N.grassmannH i j}
    {p q : KernelClass (atObject A i) (atObject B j)}

lemma isoOnRows_iff {U : I → Prop}
    (h : RepresentsClass M x p) (k : RepresentsClass N y q) :
    IsoOnRows U p q ↔
      ∃ f : DerivedHom M N, f.mapGrassmannH x = y ∧
        ∀ i, U i → ∀ j, Bijective (f.mapGrassmannH (i := i) (j := j)) := by
  obtain ⟨t, g, rfl, rfl⟩ := h
  obtain ⟨u, h, rfl, rfl⟩ := k
  rw [Compression.isoOnRows_iff]
  constructor
  · rintro ⟨⟨z, e⟩, l⟩
    change Morita.DerivedMap M N at z
    change z.cohomMap t = u at e
    refine ⟨z.derivedHom, by rw [DerivedHom.mapGrassmannH_pure, Morita.Zigzag.derivedHom_cohomology, e], fun i p j => ?_⟩
    apply (GrassmannH.map_bij _).mpr
    rw [show ⇑(z.derivedHom.fiberH (i := i) (j := j)) = ⇑z.cohomMap from funext
        (z.derivedHom_cohomology)]
    exact l i p j
  · rintro ⟨f, e, l⟩
    have a : f.zigzag.cohomMap t = u := by
      rw [DerivedHom.mapGrassmannH_pure] at e
      rw [f.zigzag_h]
      exact cohomology_injective (f.fiberH.graded g) h e
    refine ⟨⟨f.zigzag, a⟩, fun i p j => ?_⟩
    change Bijective (f.zigzag.cohomMap (i := i) (j := j))
    rw [show ⇑(f.zigzag.cohomMap (i := i) (j := j)) = ⇑f.fiberH from funext f.zigzag_h]
    exact (GrassmannH.map_bij _).mp (l i p j)

lemma via (h : RepresentsClass M x p)
    (e : Ho.of M ≅ Ho.of N) (f : DerivedHom.mapGrassmannH e.hom x = y) :
    RepresentsClass N y p := by
  subst y
  obtain ⟨t, g, rfl, rfl⟩ := h
  let a : DerivedHom M N := e.hom
  have : IsIso a := inferInstanceAs (IsIso e.hom)
  refine ⟨_, a.fiberH.graded g, (a.mapGrassmannH_pure t).symm, Eq.symm ?_⟩
  refine KernelClass.eq_of_DerivedHom_raw _ _ a.zigzag ?_ (a.zigzag_h _)
  intro i j
  rw [show ⇑(a.zigzag.cohomMap (i := i) (j := j)) = ⇑a.fiberH from funext a.zigzag_h]
  exact a.fiberH_bijective ..

lemma via_inv (e : Ho.of M ≅ Ho.of N) (f : DerivedHom.mapGrassmannH e.hom x = y)
    (h : RepresentsClass N y p) :
    RepresentsClass M x p :=
  h.via e.symm (by rw [← f]; exact DerivedHom.mapGrassmannH_hom_inv ..)

end RepresentsClass

namespace RepresentsClass

lemma graph {f : I → J} (F : Morita.QuasiFunctor A B f) (i : I) :
    RepresentsClass F.bimodule (F.grassmannMark i) (F.pointed i).kernel :=
  of (F.pointedAt _)

lemma adjoint_graph {f : I → J} {F : Morita.QuasiFunctor A B f} (r : Morita.RightAdjoint F)
    (i : I) :
    RepresentsClass r.bimodule (GrassmannH.pure (r.generator i)) (F.pointed i).rightAdjoint := by
  rw [PointedFunctor.rightAdjoint_pointedFunctor r]
  exact of (r.atPt i)

lemma reindex_graph {f : I → J} (F : Morita.QuasiFunctor A B f)
    (e : f i = j) :
    RepresentsClass F.bimodule (e ▸ F.grassmannMark i : F.bimodule.grassmannH i j)
      (PointedFunctor.of (atObject A i) (atObject B j) F e).kernel := by
  subst j; exact graph F i

lemma turn {M : Morita.Bimodule A B} {x : M.grassmannH i j}
    {p : KernelClass (atObject A i) (atObject B j)}
    (h : RepresentsClass M x p) :
    RepresentsClass M.transpose (opBimodule x) p.transpose := by
  obtain ⟨t, g, rfl, rfl⟩ := h
  rw [← KernelClass.transpose_eq]
  exact of (Morita.PointedBimodule.mk M t g).op

lemma split {M : Morita.LeftModule (A ⊠ B)} {x : M.grassmannH (i, j) ()}
    {p : KernelClass ((atObject A i).tensor (atObject B j)) atObjectUnit}
    (h : RepresentsClass M x p) :
    RepresentsClass (M.split ()) (GrassmannH.split x) p.split := by
  obtain ⟨t, g, rfl, rfl⟩ := h
  rw [← KernelClass.split_eq]
  exact of (Morita.PointedBimodule.mk M t g).split

end RepresentsClass

open OAI.CategoryTheory.DG.MarkedBimodule
variable {S : Type}

abbrev markedCorner (X : PointedDGCat S) (s : S) := atObject X.dg (X.mark s)

variable {X Y Z : PointedDGCat S} {s : S}

def RepresentsAt (s : S) (P : MarkedBimodule X Y) (p : KernelClass (markedCorner X s)
      (markedCorner Y s)) :
    Prop :=
  RepresentsClass P.bimodule (P.mark s) p

variable {P P' : MarkedBimodule X Y} {p p' : KernelClass (markedCorner X s) (markedCorner Y s)}
  {Q : MarkedBimodule Y Z} {q : KernelClass (markedCorner Y s) (markedCorner Z s)}

abbrev pointedMap (s : S) (f : X ⟶ Y) :=
  PointedFunctor.marked (markedCorner X s) (markedCorner Y s) f.map (f.map_mark s)

namespace RepresentsAt

lemma via (h : RepresentsAt s P p) (e : P ≈ₛ P') : RepresentsAt s P' p :=
  RepresentsClass.via h e.iso (e.iso_mark s)

lemma via_eq (h : RepresentsAt s P p) (k : RepresentsAt s P' p') (e : P ≈ₛ P') : p = p' :=
  RepresentsClass.unique (h.via e) k

lemma comp (h : RepresentsAt s P p) (k : RepresentsAt s Q q) :
    RepresentsAt s (P ◆ₛ Q) (p ≫ᶜ q) :=
  RepresentsClass.comp h k

lemma turn (h : RepresentsAt s P p) : RepresentsAt s P.opBimodule p.transpose :=
  RepresentsClass.turn h

lemma of_map (s : S) (f : X ⟶ Y) :
    RepresentsAt s f.markedGraph (pointedMap s f).kernel :=
  RepresentsClass.reindex_graph _ _

lemma identity (s : S) (X : PointedDGCat S) :
    RepresentsAt s (MarkedBimodule.id X) (KernelClass.unit (markedCorner X s)) :=
  RepresentsClass.of (X.dg.pointedIdentity (X.mark s))

end RepresentsAt

lemma iso_pointedMap (s : S) {f : X ⟶ Y} (h : MarkedDG.DKEquivalence f.map) :
    (pointedMap s f).IsEquivalence where
  fullyFaithful := (PointedFunctor.fullyFaithful_marked ..).mpr h.qff
  essentiallySurjective y := by
    obtain ⟨x, t, i, _⟩ := h.cover y
    refine ⟨x, (PointedFunctor.represents_marked ..).change_right ?_⟩
    exact ⟨i.symm⟩

def pointedEquiv (s : S) (a : DKSpan X Y) : PointedFunctor (markedCorner X s) (markedCorner Y s) :=
  (iso_pointedMap s a.fst_dk).inv ≫ᵥ pointedMap s a.snd

lemma iso_pointedEquiv (s : S) (a : DKSpan X Y) : (pointedEquiv s a).IsEquivalence :=
  (iso_pointedMap s a.fst_dk).iso_inv.compose (iso_pointedMap s a.snd_dk)

lemma representsAt_pointedEquiv (s : S) {a : DKSpan X Y} {m : MarkedBimodule.PureEquiv X Y}
    (h : a.Realizes m) :
    RepresentsAt s m.hom (pointedEquiv s a).kernel := by
  obtain ⟨r, t⟩ : ∃ r, RepresentsAt s m.hom r := RepresentsClass.exists_of (m.hom_pure s)
  have e := ((RepresentsAt.of_map s a.fst).comp t).via_eq (RepresentsAt.of_map s a.snd) h
  rw [pointedEquiv, PointedFunctor.kernel_compose, ← e, ← KernelClass.assoc,
      ← PointedFunctor.kernel_compose,
      PointedFunctor.IsEquivalence.inv_compose, PointedFunctor.kernel_unit, KernelClass.unit_compose]
  exact t

lemma representsAt_pointedEquiv_back (s : S) {a : DKSpan X Y} {m : MarkedBimodule.PureEquiv X Y}
    (h : a.Realizes m) :
    RepresentsAt s m.inv (pointedEquiv s a).rightAdjoint := by
  obtain ⟨r, t⟩ : ∃ r, RepresentsAt s m.inv r := RepresentsClass.exists_of (m.inv_pure s)
  have e := ((representsAt_pointedEquiv s h).comp t).via_eq (RepresentsAt.identity ..) m.hom_inv
  rw [← KernelClass.compose_unit (pointedEquiv s a).rightAdjoint, ← e, ← KernelClass.assoc,
      (iso_pointedEquiv s a).morita.rightAdjoint_kernel, KernelClass.unit_compose]
  exact t

abbrev BijectiveOnRows (U : I → Prop) {M N : Morita.Bimodule A B} (f : DerivedHom M N) :=
  ∀ i, U i → ∀ j, Bijective (DerivedHom.mapGrassmannH f (i := i) (j := j))

lemma IsoOnRows.up {f : I → J} {F : Morita.QuasiFunctor A B f}
    (r : Morita.RightAdjoint F) (e : f i = j)
    (U : I → Prop) (V : J → Prop)
    (safe : ∀ {M N : Morita.LeftModule A} (d : DerivedHom M N),
      BijectiveOnRows U d → BijectiveOnRows V (DerivedHom.prepend r.bimodule d))
    {v w : KernelClass (atObject A i) atObjectUnit}
    (h : IsoOnRows U v w) :
    IsoOnRows V ((PointedFunctor.of (atObject A i) (atObject B j) F e).rightAdjoint ≫ᶜ v)
      ((PointedFunctor.of (atObject A i) (atObject B j) F e).rightAdjoint ≫ᶜ w) := by
  subst j
  induction v using KernelClass.ind with | _ M =>
  induction w using KernelClass.ind with | _ N =>
  obtain ⟨d, eq, b⟩ := (RepresentsClass.isoOnRows_iff (.of M) (.of N)).mp h
  refine (RepresentsClass.isoOnRows_iff ((RepresentsClass.adjoint_graph r i).comp (.of M))
    ((RepresentsClass.adjoint_graph r i).comp (.of N))).mpr ⟨DerivedHom.prepend r.bimodule d, ?_, safe d b⟩
  rw [DerivedHom.mapGrassmannH_prepend, eq]

end Western.Compression

end

end OAI.Geometry.ExoticSphere
