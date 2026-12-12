import OAI.Geometry.ExoticSphere.MeridianTrace.CyclicGenerators

/-!
A through object whose right action is fully faithful on generators induces the edge comparison on
cohomology.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

abbrev CohomologyIso (A : DGCat) := Morita.CohomologyIso (Morita.IndexedCategory.ofCategory A)

namespace CohomologyIso
open Function (Bijective)
variable {A B : DGCat} {a b c : A.Obj}

abbrev morphism (j : CohomologyIso A a b) : GradedHom A a b := j.val

abbrev flip (j : CohomologyIso A a b) : CohomologyIso A b a := j.symm

abbrev chain (j : CohomologyIso A a b) (k : CohomologyIso A b c) : CohomologyIso A a c := j.trans k

lemma chain_arrow (j : CohomologyIso A a b) (k : CohomologyIso A b c) :
    (j.chain k).morphism = k.morphism ◦ j.morphism := rfl

lemma flip_comp_self (j : CohomologyIso A a b) :
    j.flip.morphism ◦ j.morphism = (cohomologyCategory A).unit a :=
  j.inverse_laws.2

lemma return_turn (j : CohomologyIso A a b) :
    j.morphism ◦ j.flip.morphism = (cohomologyCategory A).unit b :=
  j.inverse_laws.1

abbrev post (j : CohomologyIso A b c) (a) : Hom (GradedHom A a b) (GradedHom A a c) where
  map := composition j.morphism
  preservesDegree := by
    intro i x h
    have e := ((cohomologyCategory A).comp a b c).deg j.degree h
    rwa [zero_add] at e
  comm _ := map_zero _

abbrev pre (j : CohomologyIso A a b) (c) : Hom (GradedHom A b c) (GradedHom A a c) where
  map := composition.flip j.morphism
  preservesDegree := by
    intro i x h
    have e := ((cohomologyCategory A).comp a b c).deg h j.degree
    rwa [add_zero] at e
  comm _ := map_zero _

lemma post_inv (j : CohomologyIso A b c) (a) :
    Function.LeftInverse (j.flip.post a) (j.post a) := by
  intro x
  change j.flip.morphism ◦ j.morphism ◦ x = _
  rw [← composition_assoc, j.flip_comp_self, unit_composition]

lemma pre_inv (j : CohomologyIso A a b) (c) :
    Function.LeftInverse (j.flip.pre c) (j.pre c) := by
  intro x
  change (x ◦ j.morphism) ◦ j.flip.morphism = _
  rw [composition_assoc, j.return_turn, composition_unit]

lemma post_bij (j : CohomologyIso A b c) (a) : Bijective (j.post a) :=
  ⟨(j.post_inv a).injective, fun y => ⟨_, j.flip.post_inv a y⟩⟩

lemma pre_bij (j : CohomologyIso A a b) (c) : Bijective (j.pre c) :=
  ⟨(j.pre_inv c).injective, fun y => ⟨_, j.flip.pre_inv c y⟩⟩

lemma cut_pre (j : CohomologyIso A a b) {x y : GradedHom A b c}
    (h : x ◦ j.morphism = y ◦ j.morphism) :
    x = y := (j.pre_bij c).injective h

variable {d : A.Obj}

abbrev Via (j : CohomologyIso A a c) (k : CohomologyIso A b d) (x : GradedHom A a b)
    (y : GradedHom A c d) :
    Prop :=
  k.morphism ◦ x = y ◦ j.morphism

lemma Via.seq {e f : A.Obj}
    {j : CohomologyIso A a c} {k : CohomologyIso A b d} {l : CohomologyIso A c e}
      {m : CohomologyIso A d f}
    {x : GradedHom A a b} {y : GradedHom A c d} {z : GradedHom A e f}
    (h : Via j k x y) (g : Via l m y z) :
    Via (j.chain l) (k.chain m) x z := by
  unfold Via at *
  rw [chain_arrow, chain_arrow, composition_assoc, h, ← composition_assoc, g, composition_assoc]

lemma Via.reverse {j : CohomologyIso A a c} {k : CohomologyIso A b d}
    {x : GradedHom A a b} {y : GradedHom A c d}
    (h : Via j k x y) : Via j.flip k.flip y x := by
  apply j.cut_pre
  unfold Via at h
  rw [composition_assoc, ← h, ← composition_assoc, k.flip_comp_self, unit_composition,
    composition_assoc, j.flip_comp_self, composition_unit]

lemma via_bij {X : Type} (j : CohomologyIso A a c) (k : CohomologyIso A b d)
    {f : X → GradedHom A a b} {g : X → GradedHom A c d} (h : ∀ x, Via j k (f x) (g x))
    (cf : Bijective f) : Bijective g := by
  have e : (k.post a) ∘ f = (j.pre d) ∘ g := funext h
  have h₁ := (k.post_bij a).comp cf
  rw [e] at h₁
  constructor
  · exact fun _ _ p => h₁.injective (congrArg (j.pre d) p)
  · intro y
    obtain ⟨x, h⟩ := h₁.surjective (j.pre d y)
    exact ⟨x, (j.pre_bij d).injective h⟩

variable {i k : B.Obj}

private def carried (j : CohomologyIso A a b) (f : A ⟶ B) :
    CohomologyIso B (f.obj a) (f.obj b) where
  val := (inducedHomologyMap f).map _ _ j.morphism
  degree := ((inducedHomologyMap f).map _ _).preservesDegree j.degree
  inv := (inducedHomologyMap f).map _ _ j.flip.morphism
  inv_degree := ((inducedHomologyMap f).map _ _).preservesDegree j.inv_degree
  inverse_laws := by
    constructor
    · change (inducedHomologyMap f).map a b j.morphism ◦ (inducedHomologyMap f).map b a
        j.flip.morphism = _
      rw [← composition_map, j.return_turn, (inducedHomologyMap f).map_unit]; rfl
    · change (inducedHomologyMap f).map b a j.flip.morphism ◦ (inducedHomologyMap f).map a b
        j.morphism = _
      rw [← composition_map, j.flip_comp_self, (inducedHomologyMap f).map_unit]; rfl

def carry (j : CohomologyIso A a b) (f : A ⟶ B) (u : f.obj a = i) (v : f.obj b = k) :
    CohomologyIso B i k := u ▸ v ▸ carried j f

lemma carry_mapsClassTo (j : CohomologyIso A a b) (f : A ⟶ B) (u : f.obj a = i) (v : f.obj b = k) :
    MapsClassTo f j.morphism (carry j f u v).morphism := by
  cases u; cases v; exact map_mapsTo _ _

end CohomologyIso
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

abbrev diagramRightAction (c : NullaryArrow p p) (x : ModuleObject p F) (a : Diagram) :=
  rightAction c x (multiplicity a)

abbrev moduleValue (p : s.Node) (F : SplitDiagram (TermContext s.Color) DGCat) :=
  F.obj (ModuleContext p)

variable {c : NullaryArrow p p}

structure ActionComparison (B : GeneratorData F c) (x : ModuleObject p F) where

  bijectiveOnHoms (a b : Multiplicity) : Function.Bijective (B.rightPath x (a := a) (a' := b))
  /-- These two outputs generate. -/
  gen : (moduleValue p F).bundled.Generates (diagramRightAction c x)

  leftRightIso (a : Diagram) : CohomologyIso (moduleValue p F) (rightAction c x (multiplicity a)) (leftAction c x (multiplicity a))
  natural {a a' : Diagram} (u : generatorHoms F c a a') :
    CohomologyIso.Via (leftRightIso a) (leftRightIso a') (B.rightPath x u) (B.leftPath x u)

variable {B : GeneratorData F c} {x : ModuleObject p F}

namespace ActionComparison
variable (r : ActionComparison B x)

def pairIso (a b : Diagram) :
    CohomologyIso (moduleValue p F) (rightAction c x (pairMultiplicity a b))
      (leftProduct c x (multiplicity a) (multiplicity b)) :=
  (r.leftRightIso a).carry (F.act (rightInsertion c (multiplicity b))) (reach_rn_twice ..)
    (reach_blend ..)

lemma pairIso_mapsClassTo (a b : Diagram) :
    MapsClassTo (F.act (rightInsertion c (multiplicity b))) (r.leftRightIso a).morphism
      (r.pairIso a b).morphism :=
  CohomologyIso.carry_mapsClassTo ..

lemma pairIso_mapsTensorTo (a b : Diagram) :
    MapsTensorTo F (ρμ p) (letter c (multiplicity b)) (letter c (multiplicity b)) (unitLabel F c b)
      (r.leftRightIso a).morphism (r.pairIso a b).morphism :=
  (MapsTensorTo.unit_iff B.seg rfl).mpr (r.pairIso_mapsClassTo a b)

lemma left_west {a a' b : Diagram} {u : generatorHoms F c a a'}
    {w : HomAt F (leftProduct c x (multiplicity a) (multiplicity b))
        (leftProduct c x (multiplicity a') (multiplicity b))}
    (j : MapsTensorTo F (ℓμ p) (letter c (multiplicity a)) (letter c (multiplicity a')) u
      (identityClass (rightAction c x (multiplicity b))) w) :
    CohomologyIso.Via (r.pairIso a b) (r.pairIso a' b)
      (B.rightPath x (B.pair u (unitLabel F c b))) w := by
  have e := (r.pairIso_mapsClassTo a' b).mul (B.right_west x u b)
  rw [r.natural u] at e
  exact e.uniq (((B.west_bridge x ..).mp j).mul (r.pairIso_mapsClassTo a b))

lemma left_east {a b b' : Diagram} {v : generatorHoms F c b b'}
    {w : HomAt F (leftProduct c x (multiplicity a) (multiplicity b))
        (leftProduct c x (multiplicity a) (multiplicity b'))}
    (j : MapsTensorTo F (ℓμ p) (letter c (multiplicity a)) (letter c (multiplicity a))
      (unitLabel F c a) (B.rightPath x v) w) :
    CohomologyIso.Via (r.pairIso a b) (r.pairIso a b')
      (B.rightPath x (B.pair (unitLabel F c a) v)) w :=
  swapMapsTensorTo B.seg (B.right_east x a v) (r.pairIso_mapsTensorTo a b')
    (r.pairIso_mapsTensorTo a b) ((B.east_bridge x ..).mp j)
    (B.concentratedHoms _ _) (B.concentratedHoms _ _)

include r in
lemma air (a b : Multiplicity) :
    ConcentratedInZero (HomAt F (rightAction c x a) (rightAction c x b)) :=
  (B.concentratedHoms a b).cast (r.bijectiveOnHoms a b)

def GeneratedUpToIso (c : NullaryArrow p p) (x y : ModuleObject p F) :=
  ∃ a, Nonempty (CohomologyIso (moduleValue p F) (rightAction c x a) y)

lemma generatedUpToIso (a : Multiplicity) : GeneratedUpToIso c x (rightAction c x a) :=
  ⟨_, ⟨Morita.CohomologyIso.refl _ _⟩⟩

include r in
lemma generatedUpToIso_blend (a b : Diagram) :
    GeneratedUpToIso c x (leftProduct c x (multiplicity a) (multiplicity b)) :=
  ⟨_, ⟨r.pairIso a b⟩⟩

include r in
lemma concentratedInZero_of_generated {y z : ModuleObject p F} (hy : GeneratedUpToIso c x y)
    (hz : GeneratedUpToIso c x z) :
    ConcentratedInZero (HomAt F y z) := by
  obtain ⟨a, ⟨i⟩⟩ := hy
  obtain ⟨b, ⟨j⟩⟩ := hz
  exact ((r.air a b).cast (j.post_bij _)).reflect (i.pre_bij _)

end ActionComparison
end CyclicAction
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

section
variable {A : DGCat} {I : Type}

/-- Reindex objects. -/
abbrev fullOnObjects (w : I → A.Obj) :=
  ((Morita.IndexedCategory.ofCategory A).restrict w).toCategory

abbrev fullInclusion (w : I → A.Obj) : fullOnObjects w ⟶ A where
  obj := w
  map i j := (A.homComplex (w i) (w j)).id
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma fullInclusion_bijectiveOnHoms (w : I → A.Obj) : BijectiveOnHoms (fullInclusion w) :=
  fun _ _ => Function.bijective_id

lemma fullInclusion_ff (w : I → A.Obj) : QuasiFullyFaithful (fullInclusion w) :=
  (fullInclusion_bijectiveOnHoms w).ff

variable {B : DGCat} {J : Type}

lemma gen_pair {u : I → A.Obj} {v : J → B.Obj}
    (h : A.bundled.Generates u) (g : B.bundled.Generates v) :
    (A ⊗ B).bundled.Generates (fun ij : I × J => (u ij.1, v ij.2)) :=
  (show SplitGenerates (fullInclusion u) from h).tensor (show SplitGenerates
      (fullInclusion v) from g)

end

section
variable {D A G M : DGCat}

lemma liftThrough_mapsClassTo {f : M ⟶ A} {l : D ⟶ M}
    (hf : BijectiveOnHoms (inducedHomologyMap (l ≫ f)))
    {k : G ⟶ cohomologyCategory A} {t : G.Obj → D.Obj}
    (p : ∀ i, (l ≫ f).obj (t i) = k.obj i)
    {i j : G.Obj} {z : G.homComplex i j}
    {y : GradedHom A (k.obj i) (k.obj j)}
    (h : MapsTo k z y) :
    MapsClassTo f ((liftThrough hf k t p ≫ inducedHomologyMap l).map _ _ z) y := by
  have h0 := map_mapsTo (inducedHomologyMap l) ((liftThrough hf k t p).map _ _ z)
  exact (mapsClassTo_then (f := l) (g := f) (Z := y) h0).mp (liftThrough_mapsTo hf p h)

variable (f : D ⟶ cohomologyCategory A) (g : M ⟶ cohomologyCategory G)

lemma kunneth_W {a a' : D.Obj} (b : M.Obj) (u : D.homComplex a a') :
    MapsTo ((f ⊗ₘ g) ≫ kunneth A G) (W b u) (tensorPair (f.map _ _ u)
        (identityClass (A := G) (g.obj b))) := by
  refine ⟨rfl, rfl, ?_⟩
  change (kunneth _ _).map _ _ ((f ⊗ₘ g).map _ _ (W b u)) = _
  rw [map_W, W_tm]
  rfl

lemma kunneth_E {b b' : M.Obj} (a : D.Obj) (v : M.homComplex b b') :
    MapsTo ((f ⊗ₘ g) ≫ kunneth A G) (E a v) (tensorPair (identityClass (A := A) (f.obj a))
        (g.map _ _ v)) := by
  refine ⟨rfl, rfl, ?_⟩
  change (kunneth _ _).map _ _ ((f ⊗ₘ g).map _ _ (E a v)) = _
  rw [map_E, E_tm]
  rfl

end

open OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CyclicAction

variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

abbrev actionContext (p : s.Node) := (ModuleContext p).cons (arrow p p)

abbrev pairValue (p : s.Node) (F : SplitDiagram (TermContext s.Color) DGCat) :=
  F.obj (actionContext p)

variable (c : NullaryArrow p p) (x : ModuleObject p F)

abbrev markedPair (z : Diagram × Diagram) : (pairValue p F).Obj :=
  plug F (letter c (multiplicity z.1)) (diagramRightAction c x z.2)

abbrev FullOnPairs := fullOnObjects (markedPair c x)

abbrev pairInclusion := fullInclusion (markedPair c x)

abbrev evaluationMap := pairInclusion c x ≫ peelOne F (arrow p p) (ModuleContext p)

lemma evaluationMap_key (z : Diagram × Diagram) :
    (evaluationMap c x).obj z = (generator F c (multiplicity z.1), diagramRightAction c x z.2) :=
  plug_peel ..

variable {c x} {B : GeneratorData F c}

namespace ActionComparison
variable (r : ActionComparison B x)

lemma evaluationMap_ff (B : GeneratorData F c) : QuasiFullyFaithful (evaluationMap c x) :=
  (fullInclusion_ff _).comp (B.seg _).1

include r in
lemma opens : MoritaEquivalence (pairInclusion c x) := by
  have g : SplitGenerates (evaluationMap c x) := by
    unfold SplitGenerates
    rw [funext (evaluationMap_key c x)]
    exact gen_pair (A := F.obj (AlgebraContext p)) (B := moduleValue p F)
      (u := diagramObj (generator F c)) (v := diagramRightAction c x) B.gen r.gen
  exact ⟨fullInclusion_ff _, g.left (B.seg _).1⟩

include r in
lemma pairInclusion_air : CohomologyInZero (FullOnPairs c x) :=
  fun z w => ConcentratedInZero.above (evaluationMap_ff B) (evaluationMap_key c x z)
    (evaluationMap_key c x w)
    (ConcentratedInZero.tensorPair (B.concentratedHoms _ _) (r.air _ _))

variable (F c) in
abbrev firstSlot :
    markedCohomology (generator F c) ⟶ cohomologyCategory (F.obj (AlgebraContext p)) where
  obj a := generator F c (multiplicity a)
  map _ _ := Cochain.id _
  map_comp _ _ := rfl
  map_unit _ := rfl

abbrev secondSlot (B : GeneratorData F c) (x : ModuleObject p F) :
    markedCohomology (generator F c) ⟶ cohomologyCategory (moduleValue p F) where
  obj := diagramRightAction c x
  map _ _ := B.rightPath x
  map_comp u v := B.actionPath_comp x (rn_nil c) u v
  map_unit _ := B.actionPath_identityClass x (rn_nil c) _

abbrev kunnethMap (B : GeneratorData F c) (x : ModuleObject p F) :=
  (firstSlot F c ⊗ₘ secondSlot B x) ≫ kunneth _ _

include r in
lemma kunnethMap_bijectiveOnHoms : BijectiveOnHoms (kunnethMap B x) := by
  have h : BijectiveOnHoms (firstSlot F c) := fun _ _ => Function.bijective_id
  have g : BijectiveOnHoms (secondSlot B x) := fun _ _ => r.bijectiveOnHoms _ _
  exact (h.tensor g).comp kunneth_bijectiveOnHoms

abbrev liftedKunneth (B : GeneratorData F c) (x : ModuleObject p F) :
    tensorSquare (generator F c) ⟶ cohomologyCategory (FullOnPairs c x) :=
  liftThrough (inducedHomologyMap_bijectiveOnHoms (evaluationMap_ff B)) (kunnethMap B x) id
    (evaluationMap_key c x)

include r in
lemma morita_pairing : MoritaEquivalence (liftedKunneth B x) :=
  ⟨(bijectiveOnHoms_liftThrough (inducedHomologyMap_bijectiveOnHoms (evaluationMap_ff B))
        r.kunnethMap_bijectiveOnHoms id (evaluationMap_key c x)).ff,
    (show MoritaEquivalence (𝟙 (cohomologyCategory (FullOnPairs c x))) from WeakEq.id (cohomologyCategory (FullOnPairs c x))).2⟩

abbrev pairMap (B : GeneratorData F c) (x : ModuleObject p F) :=
  liftedKunneth B x ≫ inducedHomologyMap (pairInclusion c x)

variable (B x)

abbrev keyW {a a' : Diagram} (b : Diagram) :
    Hom (generatorHoms F c a a')
      ((tensorSquare (generator F c)).homComplex (a, b) (a', b)) := DiagonalCategory.west
        (x := generator F c) (a := a) (a' := a') b

abbrev keyE {b b' : Diagram} (a : Diagram) :
    Hom (generatorHoms F c b b')
      ((tensorSquare (generator F c)).homComplex (a, b) (a, b')) := DiagonalCategory.east
        (x := generator F c) (b := b) (b' := b') a

lemma keyW_mapsClassTo {a a' : Diagram} (u : generatorHoms F c a a') (b : Diagram) :
    MapsClassTo (peelOne F (arrow p p) (ModuleContext p))
      ((pairMap B x).map _ _ (keyW b u)) (tensorPair u (identityClass (diagramRightAction c x b))) := by
  exact liftThrough_mapsClassTo (l := pairInclusion c x) (f := peelOne F _ _)
    (inducedHomologyMap_bijectiveOnHoms (evaluationMap_ff B))
    (k := kunnethMap B x) (t := id) (evaluationMap_key c x)
    (kunneth_W (firstSlot F c) (secondSlot B x) (a := a) (a' := a') b u)

lemma keyE_mapsClassTo (a : Diagram) {b b' : Diagram} (v : generatorHoms F c b b') :
    MapsClassTo (peelOne F (arrow p p) (ModuleContext p))
      ((pairMap B x).map _ _ (keyE a v)) (tensorPair (unitLabel F c a) (B.rightPath x v)) := by
  exact liftThrough_mapsClassTo (l := pairInclusion c x) (f := peelOne F _ _)
    (inducedHomologyMap_bijectiveOnHoms (evaluationMap_ff B))
    (k := kunnethMap B x) (t := id) (evaluationMap_key c x)
    (kunneth_E (firstSlot F c) (secondSlot B x) (b := b) (b' := b') a v)

variable {y : TermContext s.Color}

abbrev actionHomology (B : GeneratorData F c) (x : ModuleObject p F)
    (m : BarGluing.ActiveMap (actionContext p) y) :=
  pairMap B x ≫ inducedHomologyMap (F.act m)

lemma keyW_mapsTensorTo (m : BarGluing.ActiveMap (actionContext p) y)
    {a a' : Diagram} (u : generatorHoms F c a a') (b : Diagram)
    {k k' : (F.obj y).Obj} (w : HomAt F k k') :
    MapsTo (actionHomology B x m) (keyW b u) w ↔
      MapsTensorTo F m (letter c (multiplicity a)) (letter c (multiplicity a'))
        u (identityClass (diagramRightAction c x b)) w := by
  unfold actionHomology
  rw [(map_mapsTo _ _).then_iff]
  exact (MapsTensorTo.via B.seg (keyW_mapsClassTo (x := x) (B := B) u b)).symm

lemma keyE_mapsTensorTo (m : BarGluing.ActiveMap (actionContext p) y)
    (a : Diagram) {b b' : Diagram} (v : generatorHoms F c b b')
    {k k' : (F.obj y).Obj} (w : HomAt F k k') :
    MapsTo (actionHomology B x m) (keyE a v) w ↔
      MapsTensorTo F m (letter c (multiplicity a)) (letter c (multiplicity a))
        (unitLabel F c a) (B.rightPath x v) w := by
  unfold actionHomology
  rw [(map_mapsTo _ _).then_iff]
  exact (MapsTensorTo.via B.seg (keyE_mapsClassTo (x := x) (B := B) a v)).symm

end ActionComparison
end CyclicAction
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

section
variable {A B : DGCat} (f : A ⟶ B) (j : A.Obj → B.Obj)

abbrev relabel (e : ∀ a, f.obj a = j a) : A ⟶ B where
  obj := j
  map a b := mapHom f (e a) (e b)
  map_comp x y := (mapHom_represents f _ _ _).uniq
    ((mapHom_represents f (e _) (e _) x).mul (mapHom_represents f (e _) (e _) y))
  map_unit a := (mapHom_represents f _ _ _).uniq (MapsTo.unit (e a))

lemma relabel_eq (e : ∀ a, f.obj a = j a) : relabel f j e = f := by
  obtain rfl : f.obj = j := funext e
  rfl

lemma relabel_maps (e : ∀ a, f.obj a = j a) {a b : A.Obj}
    (x : A.homComplex a b) (y : B.homComplex (j a) (j b)) (h : MapsTo f x y) :
    (relabel f j e).map a b x = y := h.map_eq

/-- Contravariant action in horizontal grades. -/
lemma actOnModule_pullCorepresentable {a b : A.Obj} (q : B.Obj) (x : A.homComplex a b)
    (y : B.homComplex (f.obj b) q) (h : ConcentratedInZero (B.homComplex (f.obj a) (f.obj b))) :
    actOnModule (pullCorepresentable f q) x y = y ◦ f.map a b x :=
  h.turn' (B.comp ..) y (f.map _ _ x)

lemma CohomologyIso.Via.then_post {a a' b b' c : A.Obj} {j : CohomologyIso A a b}
    {k : CohomologyIso A a' b'}
    {x : GradedHom A a a'} {y : GradedHom A b b'} {v : GradedHom A c a} {z : GradedHom A c a'}
    (h : CohomologyIso.Via j k x y) (l : z = x ◦ v) :
    y ◦ j.morphism ◦ v = k.morphism ◦ z := by
  unfold CohomologyIso.Via at h
  rw [← composition_assoc, ← h, composition_assoc, l]

end

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

namespace ActionComparison

variable {c : NullaryArrow p p}

abbrev leftMap (B : GeneratorData F c) (x : ModuleObject p F) :=
  actionHomology B x (ℓμ p)

abbrev rightMap (B : GeneratorData F c) (x : ModuleObject p F) :=
  actionHomology B x (ρμ p)

section
variable (B : GeneratorData F c) (x : ModuleObject p F)

lemma flip_obj (z : Diagram × Diagram) :
    (rightMap B x).obj z = rightAction c x (pairMultiplicity z.2 z.1) := by
  change (F.act (ρμ p)).obj (plug F (letter c (multiplicity z.1)) (diagramRightAction c x z.2)) = _
  unfold plug
  rw [← act_seq]
  exact reach_rn_twice c x z.2 z.1

abbrev swappedRightMap :=
  relabel (rightMap B x) (fun z => rightAction c x (pairMultiplicity z.2 z.1)) (flip_obj B x)

lemma left_action_reflected {a a' : Diagram} (u : generatorHoms F c a a') (b : Diagram) :
    (swappedRightMap B x).map (a, b) (a', b) (keyW b u) = B.rightPath x
      (B.pair (unitLabel F c b) u) :=
  relabel_maps _ _ (flip_obj B x) _ _
    ((keyW_mapsTensorTo x B _ u b _).mpr (B.right_east x b u))

lemma right_action_reflected (a : Diagram) {b b' : Diagram} (v : generatorHoms F c b b') :
    (swappedRightMap B x).map (a, b) (a, b') (keyE a v) = B.rightPath x
      (B.pair v (unitLabel F c a)) :=
  relabel_maps _ _ (flip_obj B x) _ _
    ((keyE_mapsTensorTo x B _ a v _).mpr ((MapsTensorTo.unit_iff B.seg rfl).mpr
          (B.right_west x v a)))

end

variable {B : GeneratorData F c} {x : ModuleObject p F} (r : ActionComparison B x)
variable {a a' b b' : Diagram}

include r in
lemma pm_comm
    (f : (tensorSquare (generator F c)).homComplex (a, b) (a', b'))
    (g : gradedHoms F c (pairMultiplicity b a) (pairMultiplicity b' a'))
    (e : (swappedRightMap B x).map (a, b) (a', b') f = B.rightPath x g)
    (v : gradedHoms F c (pairMultiplicity b' a') .zero) :
    actOnModule (pullCorepresentable (swappedRightMap B x) x) f
      (B.rightPath x (a := pairMultiplicity b' a') (a' := .zero) v) =
      B.rightPath x (a := pairMultiplicity b a) (a' := .zero) (v ◦ g) := by
  rw [actOnModule_pullCorepresentable (swappedRightMap B x) x f _ (r.air (pairMultiplicity b a)
        (pairMultiplicity b' a')), e]
  exact (B.actionPath_comp x (rn_nil c) v g).symm

private def rightRealization :
    OppositeRealization B.multiplication (pullCorepresentable (swappedRightMap B x) x) where
  closingMap a b := B.rightPath x (a := pairMultiplicity b a) (a' := .zero)
  bij _ _ := r.bijectiveOnHoms _ _
  l a a' b u v :=
    r.pm_comm (keyW b u) _ (left_action_reflected B x (a := a) (a' := a') u b) v
  r a b b' u v :=
    r.pm_comm (keyE a u) _ (right_action_reflected B x a (b := b) (b' := b') u) v

def pm : OppositeRealization B.multiplication (pullCorepresentable (rightMap B x) x) := by
  rw [← relabel_eq (rightMap B x) _ (flip_obj B x)]
  exact rightRealization r

abbrev comparisonAt (a b : Diagram) :
    Hom (gradedHoms F c .zero (pairMultiplicity a b)) (HomAt F x (leftProduct c x (multiplicity a)
          (multiplicity b))) :=
  ((r.pairIso a b).post x).comp (B.rightPath x)

lemma leftRealization_comm
    (f : (tensorSquare (generator F c)).homComplex (a, b) (a', b'))
    (g : gradedHoms F c (pairMultiplicity a b) (pairMultiplicity a' b'))
    (e : CohomologyIso.Via (r.pairIso a b) (r.pairIso a' b')
      (B.rightPath x (a := pairMultiplicity a b) (a' := pairMultiplicity a' b') g) ((leftMap B x).map (a, b) (a', b') f))
    (v : gradedHoms F c .zero (pairMultiplicity a b)) :
    action (pullRepresentable (leftMap B x) x) f (r.comparisonAt a b v) = r.comparisonAt a' b'
      (g ◦ v) := by
  have mul := B.actionPath_comp x (rn_nil c) g v
  have t := CohomologyIso.Via.then_post e mul
  exact t

def leftRealization : DiagonalRealization B.multiplication (pullRepresentable (leftMap B x) x) where
  openingMap a b := r.comparisonAt a b
  bij a b := ((r.pairIso a b).post_bij x).comp (r.bijectiveOnHoms .zero _)
  l a a' b u v := r.leftRealization_comm (keyW (a := a) (a' := a') b u) _
    (r.left_west ((keyW_mapsTensorTo x B (ℓμ p) _ _ _).mp (map_mapsTo _ _))) v
  r a b b' u v := r.leftRealization_comm (keyE (b := b) (b' := b') a u) _
    (r.left_east ((keyE_mapsTensorTo x B (ℓμ p) _ _ _).mp (map_mapsTo _ _))) v

end ActionComparison
end CyclicAction
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
