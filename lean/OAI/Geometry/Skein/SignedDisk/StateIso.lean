import OAI.Geometry.Skein.SignedDisk.ClosedStates
import OAI.Geometry.Skein.SignedDisk.StateIso.Generators
import OAI.Geometry.Skein.SignedDisk.TangleCategory

/-!
Isotopy extends the comparison on regular diagrams to a graded natural isomorphism of all closed
state spaces.
-/

/-! A state-space identification on sharp objects extends uniquely to an identification on all
closed objects, by going along motions. -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk
open _root_.OAI.Geometry.Skein.TangleCategory

variable (D : PairedCategories)

abbrev closedStack : Composition D.cubes.juxtaposition .nil .nil .nil .nil .nil .nil := .stack ..

structure PartialComparison (good : ClosedTangle → Prop) where
  nil : good SignedDisk.emptyTangle
  good_stack {a b : ClosedTangle} : good a → good b → good (D.stack a b)
  comparison {a : ClosedTangle} : good a → TangleCategory.Hom D.coefficients SignedDisk.emptyTangle a ≃ₗ[ℂ] D.cubes.h SignedDisk.emptyTangle a
  graded {a} (ha : good a) (g) (x) : Homogeneous g x ↔ Morita.Homogeneous g (comparison ha x)
  unit : comparison nil (D.cylinders.id SignedDisk.emptyTangle) = D.cubes.one _
  movieNaturality {a b} (ha : good a) (hb : good b) (w : UnlabelledFilm D.coefficients a b) (x) :
    comparison hb (D.cylinders.comp (mkClass w.val) x) = D.cubes.eval w ⋄ comparison ha x
  stack :
    ∃ w : UnlabelledFilm D.coefficients SignedDisk.emptyTangle (D.stack SignedDisk.emptyTangle SignedDisk.emptyTangle), w.val.val.w = 0 ∧
      ∀ {a b} (ha : good a) (hb : good b) x y,
      comparison (good_stack ha hb) (D.cylinders.comp (D.placements.two (closedStack D).actual x y) (mkClass w.val)) =
        D.cubes.act (closedStack D) (comparison ha x) (comparison hb y) ⋄ D.cubes.eval w

namespace PartialComparison

variable {D} {good : ClosedTangle → Prop} {a b c : ClosedTangle}

def onSkein (i : D.GeometricIso a b) :
    TangleCategory.Hom D.coefficients SignedDisk.emptyTangle a ≃ₗ[ℂ] TangleCategory.Hom
      D.coefficients SignedDisk.emptyTangle b where
  toLinearMap := D.cylinders.comp i.val.1
  invFun := D.cylinders.comp i.inv.1
  left_inv y := congrArg Prod.fst (i.inv_val_comp (y, 0))
  right_inv y := congrArg Prod.fst (i.val_inv_comp (y, 0))

def onCube (i : D.GeometricIso a b) :
    D.cubes.h SignedDisk.emptyTangle a ≃ₗ[ℂ] D.cubes.h SignedDisk.emptyTangle b where
  toFun x := i.val.2 ⋄ x
  map_add' := by intros; simp
  map_smul' := by intros; simp
  invFun x := i.inv.2 ⋄ x
  left_inv y := congrArg Prod.snd (i.inv_val_comp (0, y))
  right_inv y := congrArg Prod.snd (i.val_inv_comp (0, y))

variable (H : PartialComparison D good) [D.Laws]

lemma homogeneous_onSkein (i : D.GeometricIso a b) (g) (x) (h : Homogeneous g x) :
    Homogeneous g (onSkein i x) := by
  have z : D.HasDegree g (x, 0) := ⟨h, .zero⟩
  have l := i.hasDegree.comp z
  rw [zero_add] at l
  exact l.1

lemma homogeneous_onSkein_iff (i : D.GeometricIso a b) (g) (x) :
    Homogeneous g (onSkein i x) ↔ Homogeneous g x := by
  refine ⟨fun h => ?_, homogeneous_onSkein i g x⟩
  rw [← (onSkein i).symm_apply_apply x]
  exact homogeneous_onSkein i.symm _ _ h

lemma onCube_graded (i : D.GeometricIso a b) (g) (x) (h : Morita.Homogeneous g x) :
    Morita.Homogeneous g (onCube i x) := by
  have z : D.HasDegree g ((0 : TangleCategory.Hom D.coefficients SignedDisk.emptyTangle a), x) :=
    ⟨Submodule.zero_mem _, h⟩
  have l := i.hasDegree.comp z
  rw [zero_add] at l
  exact l.2

lemma onCube_symm_graded (i : D.GeometricIso a b) (g) (x) :
    Morita.Homogeneous g ((onCube i).symm x) ↔ Morita.Homogeneous g x := by
  refine ⟨fun h => ?_, onCube_graded i.symm g x⟩
  rw [← (onCube i).apply_symm_apply x]
  exact onCube_graded i _ _ h

def Test {a : ClosedTangle} (ha : good a) (x : D.HomPair SignedDisk.emptyTangle a) :=
  H.comparison ha x.1 = x.2

omit [D.Laws] in
lemma test_comp {ha : good a} (hb : good b)
    {x : D.HomPair SignedDisk.emptyTangle a} (hx : H.Test ha x)
    {f : D.HomPair a b} (hf : D.RepresentedByMovie f) :
    H.Test hb (D.comp f x) := by
  obtain ⟨w, rfl⟩ := hf
  change H.comparison _ (D.cylinders.comp (mkClass w.val) x.1) = D.cubes.eval w ⋄ x.2
  rw [H.movieNaturality ha hb w, hx]

def Matches {a : ClosedTangle} (x : D.HomPair SignedDisk.emptyTangle a) :=
  ∀ {b} (hb : good b) {f : D.HomPair a b} (_hf : D.RepresentedByMovie f), H.Test hb (D.comp f x)

omit [D.Laws] in
lemma matches_of_test {ha : good a} {x : D.HomPair SignedDisk.emptyTangle a} (hx : H.Test ha x) :
    H.Matches x :=
  fun hb _ hf => H.test_comp hb hx hf

lemma matches_comp {x : D.HomPair SignedDisk.emptyTangle a} (hx : H.Matches x)
    {f : D.HomPair a b} (hf : D.RepresentedByMovie f) :
    H.Matches (D.comp f x) := by
  intro c hc g hg
  rw [← D.comp_assoc]
  exact hx hc (hg.comp hf)

lemma matches_iff (i : D.GeometricIso a b) (hb : good b) (x : D.HomPair SignedDisk.emptyTangle a) :
    H.Matches x ↔ H.Test hb (D.comp i.val x) := by
  refine ⟨fun hx => hx hb i.representedByMovie, fun hx => ?_⟩
  rw [← i.inv_val_comp x]
  exact H.matches_comp (H.matches_of_test hx) i.representedByMovieInv

structure Representative (D : PairedCategories) (good : ClosedTangle → Prop)
    (a : ClosedTangle) where
  representative : ClosedTangle
  good : good representative
  iso : D.GeometricIso a representative

variable (A : ∀ a, Representative D good a)

def totalEquiv (a : ClosedTangle) :
    TangleCategory.Hom D.coefficients SignedDisk.emptyTangle a ≃ₗ[ℂ] D.cubes.h
      SignedDisk.emptyTangle a :=
  onSkein (A a).iso ≪≫ₗ H.comparison (A a).good ≪≫ₗ (onCube (A a).iso).symm

lemma totalEquiv_graded (a : ClosedTangle) (g) (x) :
    Homogeneous g x ↔ Morita.Homogeneous g (H.totalEquiv A a x) := by
  simp only [totalEquiv, LinearEquiv.trans_apply, onCube_symm_graded, ← H.graded]
  exact (homogeneous_onSkein_iff ..).symm

lemma totalEquiv_iff (x : D.HomPair SignedDisk.emptyTangle a) :
    H.totalEquiv A a x.1 = x.2 ↔ H.Matches x := by
  rw [H.matches_iff (A a).iso (A a).good]
  exact (onCube _).symm_apply_eq

lemma totalEquiv_matches (x : TangleCategory.Hom D.coefficients SignedDisk.emptyTangle a) :
    H.Matches (x, H.totalEquiv A a x) :=
  (H.totalEquiv_iff A _).mp rfl

include A in
lemma matches_stack :
    ∃ w : UnlabelledFilm D.coefficients SignedDisk.emptyTangle
      (D.stack SignedDisk.emptyTangle SignedDisk.emptyTangle), w.val.val.w = 0 ∧
      ∀ {a b : ClosedTangle} (x : D.HomPair SignedDisk.emptyTangle a)
        (y : D.HomPair SignedDisk.emptyTangle b), H.Matches x → H.Matches y →
        H.Matches (D.comp (D.stackMaps x y) (D.ofClearMovie w)) := by
  obtain ⟨w, hw, hs⟩ := H.stack
  refine ⟨w, hw, ?_⟩
  have hs' {a b} (ha : good a) (hb : good b) (x : D.HomPair SignedDisk.emptyTangle a)
      (y : D.HomPair SignedDisk.emptyTangle b)
      (hx : H.Test ha x) (hy : H.Test hb y) :
      H.Test (H.good_stack ha hb) (D.comp (D.stackMaps x y) (D.ofClearMovie w)) := by
    have e := hs ha hb x.1 y.1
    rw [hx, hy] at e
    exact e
  intro a b x y hx hy
  apply (H.matches_iff ((A a).iso.act (A b).iso (closedStack D))
    (H.good_stack (A a).good (A b).good) _).mpr
  rw [← D.comp_assoc,
    show D.comp ((A a).iso.act (A b).iso (closedStack D)).val (D.stackMaps x y) =
      D.stackMaps (D.comp (A a).iso.val x) (D.comp (A b).iso.val y) from
        (D.act_comp _ _ _ _ _ (.inl (A b).iso.hasDegree.homogeneousAtZero)).symm]
  exact hs' (A a).good (A b).good _ _ (hx (A a).good (A a).iso.representedByMovie)
    (hy (A b).good (A b).iso.representedByMovie)

def extend : ClosedComparison D.cylinders D.placements D.cubes where
  equiv := H.totalEquiv A
  graded := H.totalEquiv_graded A
  unit := (H.totalEquiv_iff A (D.one SignedDisk.emptyTangle)).mpr (H.matches_of_test (ha := H.nil) (x := D.one SignedDisk.emptyTangle) H.unit)
  postcomp w x := (H.totalEquiv_iff A _).mpr
    (H.matches_comp (H.totalEquiv_matches A x) (D.representedByMovie_ofClearMovie w))
  stack := by
    obtain ⟨w, hw, hs⟩ := H.matches_stack A
    exact ⟨w, hw, fun _ _ x y => (H.totalEquiv_iff A _).mpr
      (hs _ _ (H.totalEquiv_matches A x) (H.totalEquiv_matches A y))⟩

end PartialComparison

end

end OAI.Geometry.Skein.SignedDisk.StateIso

namespace OAI.Geometry.Skein.SignedDisk.StateIso

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Projection
open Lee Lee.Diagram
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Set Function Filter
open scoped _root_.Topology
open SignedDisk
open _root_.OAI.Geometry.Skein.SignedDisk.MovieMap hiding HasBoundaryWords
open ResolutionCube
open _root_.OAI.Geometry.Skein.TangleCategory (Frame support FilmComposition Placements)
open Skein (Euclidean)
open FramedFamily (derivAt)
open Manifold.Gluing Manifold.Cutting

open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory

variable {a b : ClosedTangle} {x y : Khovanov.ClosedTangles.ClosedWord}

lemma no_input_of_clear {s : ConormalField TransversePlane}
    (h : MovieMap.HasBoundary s Khovanov.ClosedTangles.emptyBoundary) {q}
    (k : q ∈ MovieMap.support s) :
    False := by
  obtain ⟨_, e, _⟩ := h
  rw [e] at k
  obtain ⟨i, _⟩ := k
  exact Fin.elim0 i

lemma take_band {X Y : MovieMap.Tangle Khovanov.ClosedTangles.emptyBoundary
      Khovanov.ClosedTangles.emptyBoundary} (m : MovieMap.Movie X Y) {p}
    (h : p ∈ MovieMap.support m.field) :
    p.2.1 ∈ Ioo (-1) 1 := by
  rcases p with ⟨t, x, q⟩
  have k : (x, t, q) ∈ MovieMap.support (transpose m.field) := support_transpose.mpr h
  refine ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  · intro l
    exact no_input_of_clear (m.west t).1 ((m.west t).2 _ ((m.collaredAt.west _ l).mem.mp k))
  · intro r
    exact no_input_of_clear (m.east t).1 ((m.east t).2 _ ((m.collaredAt.east _ r).mem.mp k))

lemma cord_band (X : MovieMap.Tangle Khovanov.ClosedTangles.emptyBoundary
      Khovanov.ClosedTangles.emptyBoundary) {p} (h : p ∈ MovieMap.support X.field) :
    p.1 ∈ Ioo (-1) 1 :=
  take_band X.still ((X.still.collaredAt.bot _ le_rfl).mem.mpr h)

lemma cord_regular (X : MovieMap.Tangle Khovanov.ClosedTangles.emptyBoundary
      Khovanov.ClosedTangles.emptyBoundary) :
    X.leaf.regular := by
  refine ⟨?_, X.regularFamily _⟩
  obtain ⟨S, k, h⟩ := X.tangleFamily.uniformlyBounded
  exact (isCompact_Icc.prod k).of_isClosed_subset X.regularFamily.closed
    fun _ m => ⟨Ioo_subset_Icc_self (cord_band X m), h 0 m⟩

structure DiskData where
  cylinders : FilmComposition Khovanov.SignedOperations.ballOperations
  placements : Placements Khovanov.SignedOperations.ballOperations
  tangles : TangleAction Khovanov.SignedOperations.ballOperations placements.toTangleOperations webSector

abbrev DiskData.comparisonData (L : DiskData) : PairedCategories :=
  ⟨_, _, L.cylinders, L.placements, L.tangles⟩

def emptyWithOrientations (f : Orientations 0) : Boundary where
  boundary := ⟨0, f⟩
  ends := ⟨OrderedConfig.nil.orderedDiagram.ends.field, by
    have e : f = OrderedConfig.nil.sign := funext (fun i => Fin.elim0 i)
    rw [e]
    exact OrderedConfig.nil.orderedDiagram.ends.edge⟩
  hasBlackboardEnds := OrderedConfig.nil.orderedDiagram.hasBlackboardEnds
  inDisk := OrderedConfig.nil.orderedDiagram.inDisk

def SharpDense (L : DiskData) (sharp : ClosedTangle → Prop) :=
  ∀ a, Nonempty (PartialComparison.Representative L.comparisonData sharp a)

structure DiagramModel (L : DiskData) (f : Orientations 0) where
  presentation : ClosedTangle → MovieMap.BasedTangle (emptyWithOrientations f) (emptyWithOrientations f)
  presentation_crop (a : ClosedTangle) : boxChart.crop (presentation a).field = a.w
  presentation_sharp : SharpDense L (fun a => (presentation a).toTangle.Sharp)
  representativeMovie {a b : ClosedTangle} : Clear a b → BasedMovie (presentation a) (presentation b)
  representativeMovie_crop {a b : ClosedTangle} (d : Clear a b) : movieChart.crop (representativeMovie d).field = d.val.val.w
  tangleIdentification (a : ClosedTangle) : HomologyMap (reducedTangle (presentation a)) (L.tangles.obj a)
  inv_tangleIdentification (a : ClosedTangle) : Morita.IsInvertible (tangleIdentification a)
  gr_tangleIdentification (a : ClosedTangle) : Morita.Homogeneous (0, -(presentation a).framingIndex) (tangleIdentification a)
  movieNaturality {a b : ClosedTangle} (d : Clear a b) :
    L.tangles.eval d ⋄ tangleIdentification a = tangleIdentification b ⋄ reduceMap (representativeMovie d).formalMap
  pair (a b : ClosedTangle) : (presentation a).stack (presentation b) AdjacentIntervals.mid = presentation (stacked L.placements a b)
  stack (a b : ClosedTangle) :
    (L.tangles.chainIso (closedStack L.comparisonData) a b).val ⋄ stackMaps (tangleIdentification a) (tangleIdentification b) =
      tangleIdentification (stacked L.placements a b) ⋄ (TangleCategory.reducedTangleEq (pair a b)).val ⋄
        (TangleCategory.reducedTangleStack (presentation a) (presentation b) AdjacentIntervals.mid).val

variable {L : DiskData}

def diagramModel (g : FramingComparison L.tangles)
    (full : SharpDense L (fun a => (TangleCategory.tangleEquiv a).toTangle.Sharp)) (f) :
    DiagramModel L f := by
  have e : f = OrderedConfig.nil.sign := funext (fun i => Fin.elim0 i)
  subst f
  exact {
    presentation := tangleEquiv
    presentation_crop := strand_crop
    presentation_sharp := full
    representativeMovie d := movieEquiv d
    representativeMovie_crop := movieEquiv_crop
    tangleIdentification := g.shiftMap
    inv_tangleIdentification := g.inv_shiftMap
    gr_tangleIdentification := g.gr_shiftMap
    movieNaturality := g.moviePresentation
    pair := g.stackObj
    stack := g.stack }

namespace DiagramModel
variable (P : DiagramModel L Khovanov.ClosedTangles.emptyBoundary.directions)

abbrev underlyingTangle (a : ClosedTangle) :
    MovieMap.Tangle Khovanov.ClosedTangles.emptyBoundary Khovanov.ClosedTangles.emptyBoundary :=
  (P.presentation a).toTangle

abbrev sharp (a : ClosedTangle) := (P.underlyingTangle a).Sharp

abbrev presentsWord (a : ClosedTangle) (x : Khovanov.ClosedTangles.ClosedWord) :=
  ReadsWord (P.underlyingTangle a) x

def framedDiagram (h : P.sharp a) : GenericLink where
  curve := (P.underlyingTangle a).leaf
  zeroOffSupport _ hl := not_not.mp hl
  regular := cord_regular _
  generic := h

lemma framedDiagram_presentsLink (h : P.sharp a) : PresentsLink a (P.framedDiagram h) :=
  ⟨P.presentation_crop a, fun _ m =>
    mem_gap.mpr ⟨cord_band _ m, (P.presentation a).inDisk m⟩⟩

def diagramChoice (h : P.presentsWord a x) : DiagramChoice a x where
  shot := P.framedDiagram h.sharp
  presentsLink := P.framedDiagram_presentsLink _
  word_eq := by
    change closedWord (P.underlyingTangle a).leaf = _
    exact (ClosedReading.eq_closedWord ⟨_, _, fun _ => cord_band _, h.reads⟩).symm

lemma screw_diagramChoice [FramingLaws] (h : P.presentsWord a x) :
    (P.underlyingTangle a).framingIndex = (P.diagramChoice h).shot.curve.framingNumber :=
  Tangle.framingIndex_closed _

lemma representativeMovie_extendsMovie (d : Clear a b) :
    ExtendsMovie d (movieFrame (P.representativeMovie d).toMovie) := by
  refine ⟨P.representativeMovie_crop d, fun p h i => film_mem.mpr ⟨i, ?_⟩⟩
  have m : p ∈ MovieMap.support (P.representativeMovie d).field := by
    intro e
    apply h
    simp [movieFrame, e]
  exact mem_gap.mpr ⟨take_band _ m, (P.representativeMovie d).inDisk m⟩

lemma presentsWord_nil : P.presentsWord StateIso.emptyTangle Khovanov.ClosedTangles.emptyWord := by
  have e : (P.underlyingTangle StateIso.emptyTangle).field = 0 := by
    funext v
    by_contra h
    have m : v ∈ MovieMap.support (P.presentation StateIso.emptyTangle).field := h
    obtain ⟨x, rfl⟩ := mem_gap.mpr ⟨cord_band _ m, (P.presentation StateIso.emptyTangle).inDisk m⟩
    have n := (boxChart.crop_mark _ x).mpr m
    rw [P.presentation_crop] at n
    exact n rfl
  apply via_readsWord
  intro t
  have w := (P.underlyingTangle StateIso.emptyTangle).west
  rw [e] at w ⊢
  exact ⟨w, fun _ h => (h rfl).elim⟩

lemma presentsWord_pair (h : P.presentsWord a x) (k : P.presentsWord b y) :
    P.presentsWord (stacked L.placements a b) (x.cat y) := by
  unfold presentsWord underlyingTangle
  rw [← P.pair]
  exact h.stack resolutionCubes k ((P.presentation a).rhs.trans (P.presentation b).lhs.symm) _

lemma framingIndex_nil [FramingLaws] :
    (P.underlyingTangle StateIso.emptyTangle).framingIndex = 0 := by
  have p :
      (P.underlyingTangle (stacked L.placements StateIso.emptyTangle
            StateIso.emptyTangle)).framingIndex =
      (P.underlyingTangle StateIso.emptyTangle).framingIndex + (P.underlyingTangle StateIso.emptyTangle).framingIndex := by
    unfold underlyingTangle
    rw [← P.pair]
    exact (P.presentation StateIso.emptyTangle).hasBlackboardEnds.framingIndex_stack
      (P.presentation StateIso.emptyTangle).hasBlackboardEnds
      ((P.presentation StateIso.emptyTangle).rhs.trans (P.presentation StateIso.emptyTangle).lhs.symm) _
  rw [show stacked L.placements StateIso.emptyTangle StateIso.emptyTangle =
      StateIso.emptyTangle from stackTangles_emptyTangle _] at p
  omega

end DiagramModel

end

end OAI.Geometry.Skein.SignedDisk.StateIso

/-! ## State spaces -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped OAI.CategoryTheory.BigradedDG.Morita
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk MovieMap ResolutionCube
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)

section
variable {I : Type} {B : Morita.IndexedCategory I} {i j k : I} {f : B.cohomHom i j}

def pre (h : Morita.IsInvertible f) : B.cohomHom j k ≃ₗ[ℂ] B.cohomHom i k where
  toLinearMap := B.mul.flip f
  invFun y := y ⋄ h.choose
  left_inv y := by
    change (y ⋄ f) ⋄ h.choose = y
    rw [Morita.cohomComp_assoc, h.choose_spec.1, Morita.cohomComp_id]
  right_inv y := by
    change (y ⋄ h.choose) ⋄ f = y
    rw [Morita.cohomComp_assoc, h.choose_spec.2, Morita.cohomComp_id]

def post (h : Morita.IsInvertible f) : B.cohomHom k i ≃ₗ[ℂ] B.cohomHom k j where
  toLinearMap := B.mul f
  invFun y := h.choose ⋄ y
  left_inv y := (Morita.cohomComp_assoc _ f y).symm.trans (by rw [h.choose_spec.2, Morita.id_cohomComp])
  right_inv y := (Morita.cohomComp_assoc f _ y).symm.trans (by rw [h.choose_spec.1, Morita.id_cohomComp])

lemma shift_iff {X Y : Cochain} (p : Morita.Cohomology X ≃ₗ[ℂ] Morita.Cohomology Y) (d)
    (h : ∀ g x, Morita.Homogeneous g x → Morita.Homogeneous (g+d) (p x)) (g x) :
    Morita.Homogeneous g x ↔ Morita.Homogeneous (g+d) (p x) := by
  refine ⟨h _ _, fun k => X.coh.cx.mem_component.mpr (p.injective ?_)⟩
  exact (X.coh.cx.map_proj_of_shift Y.coh.cx.toGrading p.toLinearMap d h g x).trans
    (Y.coh.cx.mem_component.mp k)

lemma pre_iff (h : Morita.IsInvertible f) (jf : Morita.Homogeneous 0 f) (g) (x : B.cohomHom j k) :
    Morita.Homogeneous g x ↔ Morita.Homogeneous g (x ⋄ f) := by
  change Morita.Homogeneous g x ↔ Morita.Homogeneous g (pre h x)
  simpa only [add_zero] using shift_iff (pre (k := k) h) 0 (fun _ _ hx => hx.mul jf) g x

lemma post_iff (h : Morita.IsInvertible f) {d} (jf : Morita.Homogeneous d f) (g)
    (x : B.cohomHom k i) :
    Morita.Homogeneous g x ↔ Morita.Homogeneous (g+d) (f ⋄ x) :=
  shift_iff (post (k := k) h) d (fun _ _ hx => add_comm d _ ▸ jf.mul hx) g x

def Commutes {l : I} (u : B.cohomHom i j) (v : B.cohomHom k l) (s : B.cohomHom i k)
    (t : B.cohomHom j l) :=
  v ⋄ s = t ⋄ u

variable {l : I} {u : B.cohomHom i j} {v : B.cohomHom k l} {s : B.cohomHom i k} {t : B.cohomHom j l}

lemma Commutes.across {m n} {u' : B.cohomHom j m} {v' : B.cohomHom l n} {s' : B.cohomHom m n}
    (h : StateIso.Commutes u v s t) (k : StateIso.Commutes u' v' t s') :
    StateIso.Commutes (u' ⋄ u) (v' ⋄ v) s s' := by
  rw [StateIso.Commutes, Morita.cohomComp_assoc, h, ← Morita.cohomComp_assoc, k,
      Morita.cohomComp_assoc]

lemma Commutes.down {m n} {w : B.cohomHom m n} {s' : B.cohomHom k m} {t' : B.cohomHom l n}
    (h : StateIso.Commutes u v s t) (k : StateIso.Commutes v w s' t') :
    StateIso.Commutes u w (s' ⋄ s) (t' ⋄ t) := by
  rw [StateIso.Commutes, ← Morita.cohomComp_assoc, k, Morita.cohomComp_assoc, h,
      Morita.cohomComp_assoc]

lemma inv_mul {u : B.cohomHom j k} (h : Morita.IsInvertible u) (s : Morita.IsInvertible f) :
    Morita.IsInvertible (u ⋄ f) := by
  obtain ⟨r, h₁, h₂⟩ := h
  obtain ⟨t, s₁, s₂⟩ := s
  exact ⟨t ⋄ r,
    by rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc f,s₁,Morita.id_cohomComp,h₁],
    by rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc r,h₂,Morita.id_cohomComp,s₂]⟩

end

namespace DiagramModel

variable {L : DiskData} (P : DiagramModel L Lee.Khovanov.ClosedTangles.emptyBoundary.directions)
  {a b : ClosedTangle} {x y : ClosedWord}

abbrev ClosedComplexes :=
  WebComplexes .special (boundaryDegree Lee.Khovanov.ClosedTangles.emptyBoundary)
    (boundaryDegree Lee.Khovanov.ClosedTangles.emptyBoundary)

abbrev wordComplex (x : ClosedWord) : ClosedComplexes := reduce (structureData.cube x)

abbrev tangleComplex (L : DiskData) (a : ClosedTangle) : ClosedComplexes := L.tangles.obj a

def diagramIdentification (h : P.presentsWord a x) :
    HomologyMap (wordComplex x) (tangleComplex L a) :=
  P.tangleIdentification a ⋄ (reduceIso h.diagramIso).val

lemma inv_diagramIdentification (h : P.presentsWord a x) :
    Morita.IsInvertible (P.diagramIdentification h) :=
  inv_mul (P.inv_tangleIdentification a) ⟨_, (reduceIso h.diagramIso).inverse_laws⟩

lemma gr_diagramIdentification (h : P.presentsWord a x) :
    Morita.Homogeneous (0, -(P.underlyingTangle a).framingIndex) (P.diagramIdentification h) := by
  have g := (P.gr_tangleIdentification a).mul (reduceIso h.diagramIso).degree
  rw [add_zero] at g
  exact g

lemma diagramIdentification_play (h : P.presentsWord a x) (k : P.presentsWord b y)
    (d : Clear a b) (j : CubeHom resolutionCubes x y) (c : RepresentsMap resolutionCubes
        (P.representativeMovie d).toMovie j) :
    P.diagramIdentification k ⋄ specializedMap resolutionCubes j =
      L.tangles.eval d ⋄ P.diagramIdentification h := by
  have s := reduceMap_square ((h.square k _ _).mp c)
  exact Commutes.across s (P.movieNaturality d).symm

abbrev link (x y : ClosedWord) :
    HomologyIso (ResolutionCube.stack (wordComplex x) (wordComplex y)) (wordComplex (x.cat y)) :=
  cubeStates.link x y

lemma link_eq (x y : ClosedWord) :
    link x y = (reduceStackIso _ _).trans (reduceIso (structureData.stackIso x y).iso) := by
  change (ClosedStates.join ClosedStates.stackReductionIso resolutionCubes x y).iso = _
  rw [ClosedStates.join, iso_trans, iso_map]
  rfl

abbrev ClosedRod :=
  BasedTangle (emptyWithOrientations Lee.Khovanov.ClosedTangles.emptyBoundary.directions)
    (emptyWithOrientations Lee.Khovanov.ClosedTangles.emptyBoundary.directions)

abbrev Stacks (U V W : ClosedRod) := U.stack V AdjacentIntervals.mid = W

lemma stack_pin_raw (U V : ClosedRod)
    (h : ReadsWord U.toTangle x) (k : ReadsWord V.toTangle y) :
    let e := U.rhs.trans V.lhs.symm
    MovieMap.Commutes (stackIsos (reduceIso h.diagramIso) (reduceIso k.diagramIso))
      (reduceIso (h.stack resolutionCubes k e AdjacentIntervals.mid).diagramIso)
      (link x y) (TangleCategory.reducedTangleStack U V AdjacentIntervals.mid) := by
  intro e
  have f := h.diagramIso_stack k e AdjacentIntervals.mid
  rw [MovieMap.Commutes, link_eq, Morita.CohomologyIso.assoc, ← reduceIso_trans, f, reduceIso_trans,
    ← Morita.CohomologyIso.assoc, ← reduceX_homologyIso, Morita.CohomologyIso.assoc]
  rfl

abbrev basis {U V W : ClosedRod} (e : Stacks U V W) :
    HomologyMap (ResolutionCube.stack (TangleCategory.reducedTangle U)
        (TangleCategory.reducedTangle V)) (TangleCategory.reducedTangle W) :=
  (TangleCategory.reducedTangleEq e).val ⋄ (TangleCategory.reducedTangleStack U V
      AdjacentIntervals.mid).val

lemma stack_pin (U V W : ClosedRod) (e : Stacks U V W)
    (h : ReadsWord U.toTangle x) (k : ReadsWord V.toTangle y)
    (m : ReadsWord W.toTangle (x.cat y)) :
    StateIso.Commutes (stackMaps (reduceIso h.diagramIso).val (reduceIso k.diagramIso).val)
      (reduceIso m.diagramIso).val (link x y).val (basis e) := by
  cases e
  unfold basis
  rw [show (TangleCategory.reducedTangleEq rfl).val = identityMap _ from rfl, Morita.id_cohomComp]
  exact congrArg Morita.CohomologyIso.val (stack_pin_raw U V h k)

abbrev layout (L : DiskData) (a b : ClosedTangle) :
    HomologyIso (ResolutionCube.stack (tangleComplex L a) (tangleComplex L b))
      (tangleComplex L (stacked L.placements a b)) :=
  L.tangles.chainIso (closedStack L.comparisonData) a b

lemma diagramIdentification_stack (h : P.presentsWord a x) (k : P.presentsWord b y) :
    StateIso.Commutes (stackMaps (P.diagramIdentification h) (P.diagramIdentification k))
      (P.diagramIdentification (P.presentsWord_pair h k))
      (link x y).val (layout L a b).val := by
  unfold diagramIdentification
  erw [stackMaps_mul _ _ _ _ (.inl ⟨_, P.gr_tangleIdentification b⟩)]
  exact (stack_pin _ _ _ (P.pair a b) h k (P.presentsWord_pair h k)).across
    (P.stack a b).symm

variable (evaluation : TangleCategory.BallEvaluation Khovanov.SignedOperations.ballOperations)

abbrev TangleStates (L : DiskData) (a : ClosedTangle) :=
  HomologyMap (tangleComplex L StateIso.emptyTangle) (tangleComplex L a)

abbrev WordStates (x : ClosedWord) := HomologyMap (wordComplex emptyWord) (wordComplex x)

abbrev emptyIdentification := P.diagramIdentification P.presentsWord_nil

abbrev toWordStates (h : P.presentsWord a x) : State a ≃ₗ[ℂ] WordStates x :=
  (stateEquiv evaluation cubeStates L.cylinders (P.diagramChoice h) : _)

def toTangleStates (h : P.presentsWord a x) : State a ≃ₗ[ℂ] TangleStates L a :=
  P.toWordStates evaluation h ≪≫ₗ post (P.inv_diagramIdentification h) ≪≫ₗ
    (pre (P.inv_diagramIdentification P.presentsWord_nil)).symm

lemma toTangleStates_iff (h : P.presentsWord a x) (s t) :
    P.toTangleStates evaluation h s = t ↔ StateIso.Commutes P.emptyIdentification
      (P.diagramIdentification h) (P.toWordStates evaluation h s) t :=
  (pre (P.inv_diagramIdentification P.presentsWord_nil)).symm_apply_eq

lemma toTangleStates_commutes (h : P.presentsWord a x) (s) :
    StateIso.Commutes P.emptyIdentification (P.diagramIdentification h) (P.toWordStates evaluation h s)
      (P.toTangleStates evaluation h s) :=
  (P.toTangleStates_iff evaluation h ..).mp rfl

lemma toWordStates_unit :
    P.toWordStates evaluation P.presentsWord_nil (L.cylinders.id StateIso.emptyTangle) = identityMap _ :=
  stateEquiv_unit ..

lemma toTangleStates_unit :
    P.toTangleStates evaluation P.presentsWord_nil (L.cylinders.id StateIso.emptyTangle) =
      identityMap _ := by
  rw [toTangleStates_iff, toWordStates_unit, StateIso.Commutes, Morita.cohomComp_id,
      Morita.id_cohomComp]

abbrev movieClass (L : DiskData) (d : Clear a b) :
    HomologyMap (tangleComplex L a) (tangleComplex L b) :=
  (L.tangles.eval d : _)

lemma toTangleStates_play (h : P.presentsWord a x) (k : P.presentsWord b y) (d : Clear a b) (s) :
    P.toTangleStates evaluation k (L.cylinders.comp (TangleCategory.mkClass d.val) s) =
      DiagramModel.movieClass L d ⋄ P.toTangleStates evaluation h s := by
  obtain ⟨j, c⟩ := RepresentsMap.some resolutionCubes h k (P.representativeMovie d).toMovie
  have eq : P.toWordStates evaluation k (L.cylinders.comp (TangleCategory.mkClass d.val) s) =
      specializedMap resolutionCubes j ⋄ P.toWordStates evaluation h s :=
    stateEquiv_clear evaluation cubeStates L.cylinders _ _ d _ (P.representativeMovie_extendsMovie d) j c s
  rw [toTangleStates_iff, eq]
  exact ((P.toTangleStates_commutes evaluation h s).down (P.diagramIdentification_play h k d j c) : _)

lemma gr_emptyIdentification [FramingLaws] : Morita.Homogeneous 0 P.emptyIdentification := by
  have g := P.gr_diagramIdentification P.presentsWord_nil
  rw [P.framingIndex_nil, neg_zero] at g
  exact g

lemma toTangleStates_graded [FramingLaws] (counted : GradedEvaluation evaluation)
    (h : P.presentsWord a x) (g) (s) :
    TangleCategory.Homogeneous g s ↔ Morita.Homogeneous g (P.toTangleStates evaluation h s) := by
  have eq := (stateEquiv_shiftedGrade evaluation cubeStates L.cylinders counted (P.diagramChoice h) g s)
  rw [← P.screw_diagramChoice] at eq
  refine eq.trans ((post_iff (P.inv_diagramIdentification h) (P.gr_diagramIdentification h)
        (g + (0, _)) (P.toWordStates evaluation h s)).trans ?_)
  rw [add_assoc, show (0,(P.underlyingTangle a).framingIndex) + ((0,-(P.underlyingTangle a).framingIndex) : Degree) = 0 by ext <;> simp,
    add_zero, P.toTangleStates_commutes]
  exact (pre_iff (P.inv_diagramIdentification P.presentsWord_nil) P.gr_emptyIdentification ..).symm

lemma toWordStates_path (h : P.presentsWord a emptyWord) (e : StateIso.emptyTangle = a) :
    P.toWordStates evaluation h (StateIso.path L.cylinders e) = identityMap _ := by
  cases e
  exact P.toWordStates_unit evaluation

include evaluation in
lemma play_path (h : P.presentsWord a emptyWord) (e : StateIso.emptyTangle = a)
    (w : Clear StateIso.emptyTangle a) (hw : TangleCategory.mkClass w.val =
        StateIso.path L.cylinders e) :
    StateIso.Commutes P.emptyIdentification (P.diagramIdentification h) (identityMap _)
      (DiagramModel.movieClass L w) := by
  have eq := P.toTangleStates_play evaluation P.presentsWord_nil h w (L.cylinders.id StateIso.emptyTangle)
  rw [P.toTangleStates_unit, Morita.cohomComp_id, L.cylinders.right, hw, toTangleStates_iff,
      toWordStates_path] at eq
  exact eq

lemma commutes_inv {A B C D : ClosedComplexes} (i : HomologyIso A C) (j : HomologyIso B D)
    {u : HomologyMap A B} {v : HomologyMap C D} (h : StateIso.Commutes u v i.val j.val) :
    StateIso.Commutes v u i.inv j.inv := by
  unfold StateIso.Commutes
  calc
    u ⋄ i.inv = (j.inv ⋄ j.val) ⋄ u ⋄ i.inv := by rw [j.inverse_laws.2,Morita.id_cohomComp]
    _ = j.inv ⋄ v := by rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc j.val, ← h, Morita.cohomComp_assoc v, i.inverse_laws.1,Morita.cohomComp_id]

abbrev emptyPair := stackMaps P.emptyIdentification P.emptyIdentification

include evaluation in
lemma emptyPair_w
    (w : Clear StateIso.emptyTangle (stacked L.placements StateIso.emptyTangle
          StateIso.emptyTangle))
    (hw : TangleCategory.mkClass w.val = emptyStackUnitor L.cylinders L.placements) :
    StateIso.Commutes P.emptyIdentification P.emptyPair (link emptyWord emptyWord).inv
      ((layout L StateIso.emptyTangle StateIso.emptyTangle).inv ⋄ DiagramModel.movieClass L w) := by
  have n := P.diagramIdentification_stack P.presentsWord_nil P.presentsWord_nil
  have j :=
    (P.play_path evaluation (P.presentsWord_pair P.presentsWord_nil P.presentsWord_nil)
        (stackTangles_emptyTangle L.placements.toTangleOperations).symm w hw).down
      (commutes_inv _ _ n)
  erw [Morita.cohomComp_id] at j
  exact j

lemma commutes_pair {A B C D A' B' C' D' : ClosedComplexes}
    {u : HomologyMap A B} {v : HomologyMap C D} {s t} (h : StateIso.Commutes u v s t)
    {u' : HomologyMap A' B'} {v' : HomologyMap C' D'} {s' t'} (h' : StateIso.Commutes u' v' s' t')
    (cu : HomogeneousInDegreeZero u) (cv : HomogeneousInDegreeZero v') :
    StateIso.Commutes (stackMaps u u') (stackMaps v v') (stackMaps s s') (stackMaps t t') := by
  rw [StateIso.Commutes, ← stackMaps_mul _ _ _ _ (.inl cv), ← stackMaps_mul _ _ _ _ (.inr cu), h,
      h']

abbrev stackWordStates (u : WordStates x) (v : WordStates y) : WordStates (x.cat y) :=
  (link x y).val ⋄ stackMaps u v ⋄ (link emptyWord emptyWord).inv

abbrev stackTangleStates (u : TangleStates L a) (v : TangleStates L b) :
    HomologyMap (tangleComplex L (stacked L.placements StateIso.emptyTangle StateIso.emptyTangle))
      (tangleComplex L (stacked L.placements a b)) :=
  (layout L a b).val ⋄ stackMaps u v ⋄ (layout L StateIso.emptyTangle StateIso.emptyTangle).inv

lemma toTangleStates_stacked (w : Clear StateIso.emptyTangle
      (stacked L.placements StateIso.emptyTangle StateIso.emptyTangle))
    (hw : TangleCategory.mkClass w.val = emptyStackUnitor L.cylinders L.placements)
    (h : P.presentsWord a x) (k : P.presentsWord b y)
    (s : State a) (t : State b) :
    P.toTangleStates evaluation (P.presentsWord_pair h k) (stackStates L.cylinders L.placements s t) =
      stackTangleStates (P.toTangleStates evaluation h s) (P.toTangleStates evaluation k t) ⋄
        DiagramModel.movieClass L w := by
  have eq :
      P.toWordStates evaluation (P.presentsWord_pair h k) (stackStates L.cylinders L.placements s t) =
        stackWordStates (P.toWordStates evaluation h s) (P.toWordStates evaluation k t) :=
    (stateEquiv_stacked evaluation cubeStates L.cylinders L.placements (P.diagramChoice h) (P.diagramChoice k) (P.diagramChoice (P.presentsWord_pair h k)) s t : _)
  rw [toTangleStates_iff, eq, stackTangleStates, Morita.cohomComp_assoc, Morita.cohomComp_assoc]
  have pair :=
    commutes_pair (P.toTangleStates_commutes evaluation h s) (P.toTangleStates_commutes evaluation k t)
    ⟨_, P.gr_diagramIdentification P.presentsWord_nil⟩ ⟨_, P.gr_diagramIdentification k⟩
  exact ((P.emptyPair_w evaluation w hw).down pair).down (P.diagramIdentification_stack h k)

lemma sharp_stack (ha : P.sharp a) (hb : P.sharp b) : P.sharp (L.comparisonData.stack a b) :=
  (P.presentsWord_pair ha.readsWord.choose_spec hb.readsWord.choose_spec).sharp

abbrev sharpStateEquiv (ha : P.sharp a) : State a ≃ₗ[ℂ] TangleStates L a :=
  P.toTangleStates evaluation ha.readsWord.choose_spec

lemma sharpStateEquiv_eq (h : P.presentsWord a x) :
    P.sharpStateEquiv evaluation h.sharp = P.toTangleStates evaluation h := by
  unfold sharpStateEquiv
  have z {y : ClosedWord} (k : P.presentsWord a y) :
      P.toTangleStates evaluation k = P.toTangleStates evaluation h := by
    cases k.unique h
    rfl
  exact z _

lemma sharpStateEquiv_unit :
    P.sharpStateEquiv evaluation P.presentsWord_nil.sharp (L.cylinders.id StateIso.emptyTangle) =
      identityMap _ := by
  rw [P.sharpStateEquiv_eq evaluation P.presentsWord_nil, toTangleStates_unit]

lemma sharpStateEquiv_stacked (w : Clear StateIso.emptyTangle
      (stacked L.placements StateIso.emptyTangle StateIso.emptyTangle))
    (hw : TangleCategory.mkClass w.val = emptyStackUnitor L.cylinders L.placements)
    (ha : P.sharp a) (hb : P.sharp b) (s : State a) (t : State b) :
    P.sharpStateEquiv evaluation (P.sharp_stack ha hb)
      (L.cylinders.comp (L.placements.two (closedStack L.comparisonData).actual s t)
          (TangleCategory.mkClass w.val)) =
      stackTangleStates (P.sharpStateEquiv evaluation ha s) (P.sharpStateEquiv evaluation hb t) ⋄
        DiagramModel.movieClass L w := by
  have h := ha.readsWord.choose_spec
  have k := hb.readsWord.choose_spec
  rw [hw]
  change P.sharpStateEquiv evaluation (P.presentsWord_pair h k).sharp
    (stackStates L.cylinders L.placements s t) = _
  rw [P.sharpStateEquiv_eq evaluation (P.presentsWord_pair h k)]
  exact P.toTangleStates_stacked evaluation w hw h k s t

def partialComparison [FramingLaws] (counted : GradedEvaluation evaluation) :
    PartialComparison L.comparisonData P.sharp where
  nil := P.presentsWord_nil.sharp
  good_stack := P.sharp_stack
  comparison ha := (P.sharpStateEquiv evaluation ha : _)
  graded ha g s := (P.toTangleStates_graded evaluation counted ha.readsWord.choose_spec g s : _)
  unit := (P.sharpStateEquiv_unit evaluation : _)
  movieNaturality ha hb w s :=
    (P.toTangleStates_play evaluation ha.readsWord.choose_spec hb.readsWord.choose_spec w s : _)
  stack := by
    obtain ⟨w, hz, hw⟩ := emptyStackUnitor_clear L.cylinders L.placements
    refine ⟨w, hz, ?_⟩
    intro a b ha hb s t
    exact (P.sharpStateEquiv_stacked evaluation w hw ha hb s t : _)

end DiagramModel

def comparisonOfDense [FramingLaws] (L : DiskData) [L.comparisonData.Laws]
    (evaluation : TangleCategory.BallEvaluation Khovanov.SignedOperations.ballOperations)
      (counted : GradedEvaluation evaluation)
    (g : TangleCategory.FramingComparison L.tangles) (full : SharpDense L
        (fun a => (TangleCategory.tangleEquiv a).toTangle.Sharp)) :
    ClosedComparison L.cylinders L.placements L.tangles :=
  let P := diagramModel g full Lee.Khovanov.ClosedTangles.emptyBoundary.directions
  (P.partialComparison evaluation counted).extend (fun a => (P.presentation_sharp a).some)

end

end OAI.Geometry.Skein.SignedDisk.StateIso

/-! ## The closed-state isomorphism -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk MovieMap
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory (tangleEquiv)

lemma gradedEvaluation : GradedEvaluation ballEvaluation := by
  intro L b
  obtain ⟨x, e⟩ := BallEvaluation.evaluation_read_mkClass TangleCategory.evalInput (fun _ => rfl) b
  exact ⟨x, e.symm⟩

lemma sharper {p q} (X : BasedTangle p q) : ∃ Y, Isotopic X Y ∧ Y.toTangle.Sharp := by
  obtain ⟨Y, h, m, a, w⟩ := X.toTangle.sharpen_within
    (openDisk_open.preimage continuous_snd) X.inDisk
  let z (t : ℝ) : BasedTangle p q :=
    ⟨m.step t, (a t).1.trans X.lhs, (a t).2.trans X.rhs, w t⟩
  have j : BasedTangle.curve z := m.steps
  refine ⟨z 1, ?_, ?_⟩
  · rw [← show z (-1) = X from BasedTangle.ext m.bottom]
    exact Isotopic.curve j _ _
  · change (m.step 1).Sharp
    rwa [m.finish]

attribute [local instance] Writhe.framingLaws

def comparison (L : DiskData) [L.comparisonData.Laws] (g : SignedDisk.TangleCategory.FramingComparison L.tangles)
    (walk : ∀ {a b : ClosedTangle}, Isotopic (tangleEquiv a) (tangleEquiv b) →
        Nonempty (L.comparisonData.GeometricIso a b)) :
    ClosedComparison L.cylinders L.placements L.tangles :=
  comparisonOfDense L ballEvaluation gradedEvaluation g (fun a => by
    obtain ⟨Y, u, h⟩ := sharper (tangleEquiv a)
    obtain ⟨b, rfl⟩ := tangleEquiv.surjective Y
    exact ⟨⟨b, h, (walk u).some⟩⟩)

end

end OAI.Geometry.Skein.SignedDisk.StateIso

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TangleCategory.DiskModel

attribute [local instance] BallGerm.isotopyAndCompression BallGerm.ballRealization
  CylinderMovie.hasMovieOperations
  CylinderReparam.intervalActions model_respectsSide hasTraces stackIso

def closedStateIso :
    ClosedComparison cylinderCategory tanglePlacements tangleCategories.tangleAction :=
  @StateIso.comparison ⟨cylinderCategory, tanglePlacements, tangleCategories.tangleAction⟩
    model.laws model.framing
    (fun h => model.geometricIso_of_linked h)

end

end OAI.Geometry.Skein.SignedDisk
