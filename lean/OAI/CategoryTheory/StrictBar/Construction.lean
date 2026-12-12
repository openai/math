import OAI.CategoryTheory.StrictBar.DeformationRetraction
import OAI.CategoryTheory.StrictBar.WeightedPotentials

/-!
We assemble the strict simplicial bar diagram, its augmentation and potentials, and the induced maps
under change of input.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open Limits DG.SimplicialTotal Simplicial Opposite

variable {D E : SimplexOp ⥤ DG.DGCat}

namespace HomologousEndpoints

variable (c : Cone D) (d : Cone E)
  (u : c.pt ⟶ d.pt) (v : D ⟶ E)
  (w : ∀ n, c.π.app n ≫ v.app n = u ≫ d.π.app n)
  {a : c.pt.Obj} {b : d.pt.Obj}
  {m : EndClass c.pt a} {s : EndClass d.pt b}
  {p : EndClass _ ((c.π.app vertex).obj a)} {q : EndClass _ ((d.π.app vertex).obj b)}

include w

lemma mapClass_leg (t : MapsClass u m s) (n) :
    MapsClass (v.app n)
      (mapClass (c.π.app n) rfl m)
      (mapClass (d.π.app n) rfl s) :=
  (MapsClass.here _ m).right (by rw [w]; exact t.comp (MapsClass.here _ s))

lemma send (t : MapsClass u m s) (k : MapsClass (v.app vertex) p q)
    (h : HomologousEndpoints c a m p) :
    HomologousEndpoints d b s q := by
  obtain ⟨z, h₀, h₁⟩ := h
  have e := (mapClass_leg c d u v w t segment).obj
  let r := mapClass (v.app segment) e z
  have l : MapsClass (v.app segment) z r := ⟨e, rfl⟩
  exact ⟨r,
    l.right (by rw [← v.naturality]; exact h₀.comp (mapClass_leg c d u v w t vertex)),
    l.right (by rw [← v.naturality]; exact h₁.comp k)⟩

lemma lift (ff : ∀ n, QuasiFullyFaithful (v.app n)) (t : MapsClass u m s)
    (k : MapsClass (v.app vertex) p q) (h : HomologousEndpoints d b s q) :
    HomologousEndpoints c a m p := by
  obtain ⟨r, h₀, h₁⟩ := h
  obtain ⟨z, l⟩ := (MapsClass.lift (ff segment) (mapClass_leg c d u v w t segment).obj r).exists
  exact ⟨z,
    MapsClass.left (ff vertex) (mapClass_leg c d u v w t vertex) (obj_congr (c.w _) a)
      (by rw [v.naturality]; exact l.comp h₀),
    MapsClass.left (ff vertex) k (obj_congr (c.w _) a)
      (by rw [v.naturality]; exact l.comp h₁)⟩

end HomologousEndpoints

namespace SimplicialRetraction

variable {c : Cone D} (h : SimplicialRetraction c)

abbrev degeneracy : vertex ⟶ segment :=
  (SimplexCategory.σ (0 : Fin 1)).op

lemma deg_face (j) : degeneracy ≫ face j = 𝟙 vertex := by
  exact Subsingleton.elim _ _

def homotopyEdge : D.obj vertex ⟶ D.obj segment :=
  D.map degeneracy ≫ h.path.atTime (𝟙 _)

lemma leg_homotopyEdge : c.π.app vertex ≫ h.homotopyEdge = c.π.app segment := by
  rw [homotopyEdge, c.w_assoc, h.over]

lemma homotopyEdge_face (j) :
    h.homotopyEdge ≫ D.map (face j) = h.path.atTime (SimplexCategory.δ j) := by
  rw [homotopyEdge, assoc, face, h.path.nat, comp_id, ← assoc, ← D.map_comp]
  change D.map (degeneracy ≫ face j) ≫ _ = _
  rw [deg_face, D.map_id, id_comp]

lemma face_zero : SimplexCategory.δ (0 : Fin 2) = constantEndpoint _ 1 := by
  ext i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  rfl

lemma face_one : SimplexCategory.δ (1 : Fin 2) = constantEndpoint _ 0 := by
  ext i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  rfl

lemma homologousEndpoints {a : c.pt.Obj} {m : EndClass c.pt a}
    {p : EndClass _ ((c.π.app vertex).obj a)}
    (t : MapsClass (h.back.app vertex) p m) : HomologousEndpoints c a m p := by
  let z := mapClass h.homotopyEdge (obj_congr h.leg_homotopyEdge a) p
  have l : MapsClass h.homotopyEdge p z := ⟨_, rfl⟩
  refine ⟨z, l.right ?_, l.right ?_⟩
  · rw [homotopyEdge_face, face_zero, h.one]
    exact t.comp (MapsClass.here ..)
  · rw [homotopyEdge_face, face_one, h.zero]
    exact MapsClass.id _

end SimplicialRetraction

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.DGCat BigradedDG.Curved PotentialSpace WeightedInsertion
open FreeExpansion

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)
  {i : I} (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
  (ha : shape (d 1) = strand) (price : ℕ → ℝ)

local notation "X" => weightedSite d hs price
local notation "B" => freeDiagram vertex X
local notation "Hut" => looseTerm vertex X
local notation "Pin" => pinIndexPin d hs price

lemma existsInsertion (n : PinIndex d) :
    ∃ (g : MarkedStrandInsertion.pair d ⟶ (B).unmarkedContext)
      (f : MarkedStrandInsertion.markedPair d ha ⟶ (Hut).markedContext),
      Active g ∧ Active f ∧
      MarkedStrandInsertion.fill d ha ≫ g = (start X).markedMap B (MonotoneRoute.end _ _) ∧
      g ≫ (B).markedMap (start X) (MonotoneRoute.end _ _) = MarkedStrandInsertion.insert d hs ha n ∧
      g ≫ markLoose X vertex = MarkedStrandInsertion.markStrand d ha ≫ f ∧
      slotMap f (1 : Fin 2) = some ((Hut).plug (Pin n)).val := by
  obtain ⟨k, a, w, e, t⟩ := exists_expansion d hs ha price n (looseExpansion vertex X)
  refine ⟨(unmarked C).map k, ⟨k, ?_⟩, a, a,
    MarkedContext.arrow_ext (e.trans (expansionMap_start B (MonotoneRoute.end _ _)).symm),
    MarkedContext.arrow_ext t, MarkedContext.arrow_ext ((comp_id k).trans (id_comp k).symm), w⟩
  rintro _ j s rfl
  obtain rfl := Option.some.inj (s.symm.trans w)
  exact ((Hut).plug_marked_iff _).mpr id

lemma markNatural_augmentation (x : WeightedSites C true) :
    (freeDiagram vertex x).enter P ≫ (markNatural P x).app vertex =
      (looseTerm vertex x).inclComponent P :=
  markNatural_comm P _

variable (h : MarkedReduction P) (L : StrandPotentials P)

abbrev localPotential (n : PinIndex d) : Potential ((Hut).term P) :=
  L.slotPotential h (Hut).markedContext ((Hut).plug (Pin n)).val (((Hut).plug_marked_iff _).mpr id)

lemma pinAction (n : PinIndex d)
    {a : (P.obj (MarkedStrandInsertion.site d)).Obj} (z : EndClass _ a)
    (t : MarkedStrandInsertion.PotentialAction d hs ha h L n z) :
    ∃ m : EndClass _ (((B).enter P).obj a),
      MapsClass ((B).home P) m z ∧
      MapsClass ((markNatural P X).app vertex) m
        ((localPotential P d hs price h L n).cls (((Hut).inclComponent P).obj a)) := by
  obtain ⟨g, f, ag, af, e, k, l, w⟩ := existsInsertion d hs ha price n
  obtain ⟨r, u, v⟩ := t
  have enter_eq : P.map (MarkedStrandInsertion.filling d ha) ≫ P.map ag = (B).enter P := by
    simp only [← P.map_comp, e]
    rfl
  let m := mapClass (P.map ag) (obj_congr enter_eq a) r
  have s : MapsClass (P.map ag) r m := ⟨_, rfl⟩
  refine ⟨m, s.right ?_, s.right ?_⟩
  · simp only [home, move, ← P.map_comp, k]
    exact u

  · have sq : P.map ag ≫ (markNatural P X).app vertex =
        P.map (MarkedStrandInsertion.active_markStrand d ha) ≫ P.map af := by
      simp only [markNatural, ← P.map_comp, l]
    have eq :
        P.map (MarkedStrandInsertion.filling d ha) ≫ P.map (MarkedStrandInsertion.active_markStrand d ha) ≫
          P.map af =
        (Hut).inclComponent P := by
      rw [← sq, ← Category.assoc, enter_eq, markNatural_augmentation]
    rw [sq]
    exact v.comp (mapsClass_of_sends (L.map h af rfl _ w) (obj_congr eq a))

abbrev weightEndClass (n : PinIndex d) : ℂ := (Pin n).scale

lemma looseDiagram_sum (a : ((Hut).term P).Obj) :
    ((Hut).totalPotential h L).cls a =
      ∑ n : PinIndex d, weightEndClass d hs price n • (localPotential P d hs price h L n).cls
        a := by
  change evalClass a _ = ∑ n, _ • evalClass a _
  rw [totalPotential, map_sum]
  refine (Fintype.sum_equiv Pin _ _ (fun n => ?_)).symm
  rw [pinPotential_fullyMarked _ _ _ (show Pin n ∉ (loose X).dark from id), map_smul]

theorem looseDiagram_homologousEndpoints
    {a : (P.obj (MarkedStrandInsertion.site d)).Obj} (z : PinIndex d → EndClass _ a)
    (t : ∀ n, MarkedStrandInsertion.PotentialAction d hs ha h L n (z n)) :
    HomologousEndpoints (looseDiagramCone P X) a (∑ n, weightEndClass d hs price n • z n)
      (((Hut).totalPotential h L).cls (((Hut).inclComponent P).obj a)) := by
  choose m u v using fun n => pinAction P d hs ha price h L n (z n) (t n)
  let b := ∑ n, weightEndClass d hs price n • m n
  have r : MapsClass ((B).home P) b (∑ n, weightEndClass d hs price n • z n) := by
    unfold b
    refine MapsClass.sum _ ?_ _ _ ?_
    · exact obj_congr ((B).enter_home P) a
    · exact fun n _ => MapsClass.smul _ (u n)
  have k : MapsClass ((markNatural P X).app vertex) b
      (((Hut).totalPotential h L).cls (((Hut).inclComponent P).obj a)) := by
    rw [looseDiagram_sum]
    unfold b
    refine MapsClass.sum _ ?_ _ _ ?_
    · exact obj_congr (markNatural_augmentation P X) a
    · exact fun n _ => MapsClass.smul _ (v n)
  exact HomologousEndpoints.send (freeDiagramFunctorCone P X) (looseDiagramCone P X)
    (𝟙 (P.obj (MarkedStrandInsertion.site d))) (markNatural P X)
    (fun n => (markNatural_comm P n).trans (id_comp _).symm)
    (MapsClass.id _) k ((freeDiagramFunctorSimplicialRetraction P X).homologousEndpoints r)

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace PotentialDiagram

open DecoratedExpansion DG.DGCat
open DG.SimplicialTotal (SimplexOp)

variable {F : SplitDiagram (TotalContext C) DG.DGCat}
  (S : PotentialDiagram F) (p : StrandClass F)

def simplicialDiagram : SimplicialDiagram F where
  L := run S.P
  intro := (Functor.const SimplexOp).map S.siteIso.hom ≫ StrictBar.augmentation S.P

abbrev base (x : WeightedSites C true) :
    F.obj x.context ⟶ S.P.obj ((unmarkedSites C).obj x) :=
  S.siteIso.hom.app x

lemma base_iso (x) : IsIso (S.base x) :=
  inferInstanceAs (IsIso ((evaluate x).map S.siteIso.hom))

abbrev κ := DecoratedExpansion.limitPotential S.admissible.toMarkedReduction (S.strandPotentials p)

lemma cone_projLoose (x : WeightedSites C true) (n : SimplexOp) :
    (S.simplicialDiagram.coneAt x).π.app n ≫ (projectLoose S.P x).app n =
      S.base x ≫ (looseDiagramCone S.P x).π.app n := by
  change (S.base x ≫ DecoratedExpansion.augmentation S.P n x) ≫ _ = _
  rw [assoc, projectLoose_comm]

variable {i : I} (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
  (ha : shape (d 1) = strand) (price : ℕ → ℝ)
local notation "X" => weightedSite d hs price

lemma agrees
    (a : (F.obj (singleColor (d 0))).Obj)
    (z : PinIndex d → EndClass _ a)
    (h : PinClasses d hs ha p a z) :
    HomologousEndpoints (S.simplicialDiagram.coneAt X) a (weightedClass d hs price z)
      ((S.κ p vertex X).cls _) := by
  let v (n) := mapClass (S.base X) rfl (z n)
  have t :=
    looseDiagram_homologousEndpoints S.P d hs ha price S.admissible.toMarkedReduction
      (S.strandPotentials p)
    v (S.potentialAction d hs ha price p h)
  have q : MapsClass (S.base X) (weightedClass d hs price z)
      (∑ n, weightEndClass d hs price n • v n) := by
    unfold weightedClass
    refine MapsClass.sum _ ?_ _ _ (fun n _ => ?_)
    · rfl
    exact MapsClass.smul _ (MapsClass.here (S.base X) (z n))
  refine HomologousEndpoints.lift (S.simplicialDiagram.coneAt X) (looseDiagramCone S.P X)
    (S.base X) (projectLoose S.P X) (S.cone_projLoose X)
    (projectLoose_ff S.P S.admissible) q ?_ t
  refine mapsClass_of_sends ((looseTerm vertex X).limitPotential_componentProj
      S.admissible.toMarkedReduction (S.strandPotentials p)) ?_
  exact obj_congr (S.cone_projLoose X vertex) a

def potentials : S.simplicialDiagram.PotentialOn p where
  κ := S.κ p
  simplex := limitPotential_simplex S.admissible.toMarkedReduction (S.strandPotentials p)
  active n _ _ _ h _ s a := limitPotential_activeMap S.admissible.toMarkedReduction (S.strandPotentials p) (𝟙 n) h s a
  split n _ _ _ _ _ c a := limitPotential_splitLimit S.admissible.toMarkedReduction (S.strandPotentials p) (𝟙 n) (𝟙 n) c a
  zero n _ := limitPotential_zero S.admissible.toMarkedReduction (S.strandPotentials p) n
  agrees := S.agrees p

def bar : Bar F where
  toSimplicialDiagram := S.simplicialDiagram
  objs n x :=
    have := S.base_iso x
    (augmentation_obj S.P n x S.admissible).comp (obj_bijective (S.base x))
  portless n x h :=
    have := S.base_iso x
    have := augmentation_iso S.P n h
    inferInstanceAs (IsIso (S.base x ≫ DecoratedExpansion.augmentation S.P n x))
  quasiIsoOnTotal x := by
    have : IsIso (S.base x : (S.simplicialDiagram.coneAt x).pt ⟶ _) := S.base_iso _
    exact quasiIsoOnTotal_run S.P S.admissible (S.simplicialDiagram.coneAt x) (S.base x)
      (fun _ => rfl)
  dot := S.potentials

end PotentialDiagram

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace TruncationData

open DecoratedExpansion DG.DGCat
open DG.SimplicialTotal (SimplexOp)

variable {F G H : SplitDiagram (TotalContext C) DG.DGCat}
  (X : TruncationData F) (Y : TruncationData G) (Z : TruncationData H)

abbrev bar := X.potentialDiagram.bar

def stepMap (f : F ⟶ G) : X.potentialDiagram.P ⟶ Y.potentialDiagram.P :=
  (X.lifts Y.target f).exists.choose

lemma stepLift (f : F ⟶ G) : X.quotientSpan.LiftsSpan Y.quotientSpan f (X.stepMap Y f) :=
  (X.lifts Y.target f).exists.choose_spec

def map (f : F ⟶ G) : X.bar.Map Y.bar f where
  hom := runMap (X.stepMap Y f)
  comm n := by
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    change (X.quotientSpan.siteMap x ≫ DecoratedExpansion.augmentation X.potentialDiagram.P n x) ≫
      limitMap (X.stepMap Y f) n x =
      f.app x.context ≫ Y.quotientSpan.siteMap x ≫ DecoratedExpansion.augmentation Y.potentialDiagram.P n x
    rw [assoc, augmentation_limitMap, ← assoc, X.lift_comm (X.stepLift Y f), assoc]
  respects _ _ h :=
    limitPotential_limitMap X.potentialDiagram.admissible.toMarkedReduction Y.potentialDiagram.admissible.toMarkedReduction
      (X.lift_keeps Y (X.stepLift Y f) h)

lemma map_id : (X.map X (𝟙 F)).hom = 𝟙 _ := by
  have e : X.stepMap X (𝟙 F) = 𝟙 _ :=
    (X.lifts X.target (𝟙 F)).unique (X.stepLift ..) (QuotientSpan.LiftsSpan.id X.quotientSpan)
  change runMap _ = _
  rw [e, runMap_id]
  rfl

lemma map_comp (f : F ⟶ G) (g : G ⟶ H) :
    (X.map Z (f ≫ g)).hom = (X.map Y f).hom ≫ (Y.map Z g).hom := by
  have e : X.stepMap Z (f ≫ g) = X.stepMap Y f ≫ Y.stepMap Z g :=
    (X.lifts Z.target _).unique (X.stepLift ..) ((X.stepLift Y f).comp (Y.stepLift Z g))
  exact (congrArg runMap e).trans (runMap_comp ..)

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

def mirrorExtensionMap (f : F ⟶ (mirrorContext s).obj G) :
    X.potentialDiagram.P ⟶ (mirrorMarkedContext s hs).obj Y.potentialDiagram.P :=
  (X.lifts (Y.target_mirror s hs) f).exists.choose

lemma mirrorExtensionLift (f : F ⟶ (mirrorContext s).obj G) :
    X.quotientSpan.LiftsSpan (Y.quotientSpan.mirror s hs) f (X.mirrorExtensionMap Y s hs f) :=
  (X.lifts (Y.target_mirror s hs) f).exists.choose_spec

abbrev mirrorExtensionF (f : F ⟶ (mirrorContext s).obj G) (hs : PreservesWiring true s)
    (x : WeightedSites C true) :
    F.obj x.context ⟶ opp.obj (G.obj ((flipped s hs).obj x).context) :=
  f.app x.context

lemma mirrorExtension_comm (f : F ⟶ (mirrorContext s).obj G) (x : WeightedSites C true) :
    X.potentialDiagram.base x ≫ unmarkedOp s hs (X.mirrorExtensionMap Y s hs f) x =
      mirrorExtensionF s f hs x ≫ opp.map (Y.potentialDiagram.base ((flipped s hs).obj x)) :=
  X.lift_comm (X.mirrorExtensionLift Y s hs f) x

def mirror (f : F ⟶ (mirrorContext s).obj G) : X.bar.Mirror Y.bar s hs f where
  hom := runMirror s hs (X.mirrorExtensionMap Y s hs f)
  comm n := by
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    change (X.potentialDiagram.base x ≫ DecoratedExpansion.augmentation X.potentialDiagram.P n x) ≫
        opMap s hs (X.mirrorExtensionMap Y s hs f) n x =
      mirrorExtensionF s f hs x ≫ opp.map (Y.potentialDiagram.base ((flipped s hs).obj x)) ≫
        opp.map (DecoratedExpansion.augmentation Y.potentialDiagram.P n ((flipped s hs).obj x))
    rw [assoc, augmentation_opMap, ← assoc, mirrorExtension_comm, assoc]
  respects _ _ h n x a :=
    limitPotential_opMap X.potentialDiagram.admissible.toMarkedReduction Y.potentialDiagram.admissible.toMarkedReduction s hs
      (X.lift_respectsMirror s hs Y (X.mirrorExtensionLift Y s hs f) h) n x a

lemma mirror_pre (f : F ⟶ G) (g : G ⟶ (mirrorContext s).obj H) :
    (X.mirror Z s hs (f ≫ g)).hom =
      (X.map Y f).hom ≫ (Y.mirror Z s hs g).hom := by
  have e : X.mirrorExtensionMap Z s hs (f ≫ g) = X.stepMap Y f ≫ Y.mirrorExtensionMap Z s hs g :=
    (X.lifts (Z.target_mirror s hs) _).unique (X.mirrorExtensionLift ..)
      ((X.stepLift Y f).comp (Y.mirrorExtensionLift Z s hs g))
  exact (congrArg (runMirror s hs) e).trans (runMirror_pre ..)

lemma mirror_post (f : F ⟶ (mirrorContext s).obj G) (g : G ⟶ H) :
    (X.mirror Z s hs (f ≫ (mirrorContext s).map g)).hom =
      (X.mirror Y s hs f).hom ≫
        Functor.whiskerRight (Y.map Z g).hom (mirrorWeightedSites s hs) := by
  have e : X.mirrorExtensionMap Z s hs (f ≫ (mirrorContext s).map g) =
      X.mirrorExtensionMap Y s hs f ≫ (mirrorMarkedContext s hs).map (Y.stepMap Z g) :=
    (X.lifts (Z.target_mirror s hs) _).unique (X.mirrorExtensionLift ..)
      ((X.mirrorExtensionLift Y s hs f).comp ((Y.stepLift Z g).mirror s hs))
  exact (congrArg (runMirror s hs) e).trans (runMirror_post ..)

end TruncationData

def assembleBar (X : ∀ {F : SplitDiagram (TotalContext C) DG.DGCat}, AdmissibleInput F →
      TruncationData F) :
    BarConstruction C where
  bar w := (X w).bar
  map w v := (X w).map (X v)
  mirror s hs _ _ w v := (X w).mirror (X v) s hs
  map_id w := (X w).map_id
  map_comp w v u := (X w).map_comp (X v) (X u)
  mirror_pre s hs _ _ _ w v u := (X w).mirror_pre (X v) (X u) s hs
  mirror_post s hs _ _ _ w v u := (X w).mirror_post (X v) (X u) s hs

end

end OAI.CategoryTheory.StrictBar

/-! Assemble the strict bar with its functorialities. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable (C) in
def barConstruction : BarConstruction C :=
  assembleBar (fun {F} => (truncate F).truncationData)

end

end OAI.CategoryTheory.StrictBar
