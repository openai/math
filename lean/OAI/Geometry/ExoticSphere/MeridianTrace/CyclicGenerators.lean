import OAI.Geometry.ExoticSphere.MeridianTrace.TensorClasses

/-!
Generator data at the two ends of a cyclic action determine compatible maps for the joined diagram.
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

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

section
universe u

/-- Interchange in a scalar-free crossing. -/
lemma swapMapsTensorTo {D : Type u} [WordGrammar D] {a : D} {x y : TermContext D}
    {F : SplitDiagram (TermContext D) DGCat} (seg : F.Segal)
    {m : BarGluing.ActiveMap (x.cons a) y} {p q : NullaryOp ctx⟦a⟧}
    {i i' : (F.obj ctx⟦a⟧).Obj} {j j' : (F.obj x).Obj}
    {k l r s : (F.obj y).Obj} {u : HomAt F i i'} {v : HomAt F j j'}
    {w : HomAt F k l} {z : HomAt F l s} {w' : HomAt F k r} {z' : HomAt F r s}
    (hw : MapsTensorTo F m p q u (identityClass j) w)
    (hz : MapsTensorTo F m q q (identityClass i') v z)
    (hw' : MapsTensorTo F m p p (identityClass i) v w')
    (hz' : MapsTensorTo F m p q u (identityClass j') z')
    (d : ConcentratedInZero (HomAt F i i')) (d' : ConcentratedInZero (HomAt F i i)) :
    z ◦ w = z' ◦ w' := by
  have b := MapsTensorTo.mul d hz hw
  have b' := MapsTensorTo.mul d' hz' hw'
  unfold identityClass at b b'
  rw [unit_composition, composition_unit] at b b'
  exact b.uniq seg b'

end

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

abbrev AlgebraContext (p : s.Node) := ctx⟦arrow p p⟧

abbrev ModuleContext (p : s.Node) := ctx⟦bimodule p p⟧

abbrev σ (p : s.Node) := Seam.stack p p p

abbrev ℓμ (p : s.Node) := Seam.left p p p

abbrev ρμ (p : s.Node) := Seam.right p p p

variable (c : NullaryArrow p p)

def letter : Multiplicity → NullaryOp (AlgebraContext p)
  | .zero => (NullaryArrow.unit p).toMap
  | .one => c.toMap
  | .two => c.compose c

abbrev lσ (a : Multiplicity) := atGenerator (σ p) (letter c a)

abbrev rσ (b : Multiplicity) := insertLabels (arrow p p) (letter c b) ≫ σ p

section
variable {w : TermContext s.Color}

abbrev unitAt (a : Multiplicity) : WordTerm w (arrow p p) :=
  head (BarGluing.subst (letter c a) WordTerm.nil)

lemma cohomologyMap_letter (a : Multiplicity) :
    BarGluing.subst (letter c a) WordTerm.nil = vt⟦unitAt (w := w) c a⟧ :=
  funext (Fin.cases rfl (fun i => Fin.elim0 i))

lemma nil_unit : unitAt (w := w) c .zero = WordTerm.unit w p := by
  rw [unitAt, letter, subst_generator, head_cons, generatorTerm_unit]

lemma finger_stack (a b : Diagram) :
    (unitAt (w := w) c (multiplicity a)).stack (unitAt c (multiplicity b)) =
      unitAt c (pairMultiplicity a b) := by
  cases a with
  | through =>
    rw [show multiplicity through = .zero from rfl, nil_unit, WordTerm.unit_stack]
  | cupCap =>
    cases b with
    | through =>
      rw [show multiplicity through = .zero from rfl, nil_unit, WordTerm.stack_unit]
    | cupCap =>
      rw [show multiplicity cupCap = .one from rfl, show pairMultiplicity cupCap cupCap =
          .two from rfl]
      simp only [unitAt, letter, subst_generator, subst_composite, head_cons]

lemma cohomologyMap_lσ (a : Multiplicity) (v : WordTerm w (arrow p p)) :
    BarGluing.subst (lσ c a) vt⟦v⟧ = vt⟦(unitAt c a).stack v⟧ := by
  rw [lσ, subst_atGenerator, σ, subst_stack]

lemma cohomologyMap_rσ (b : Multiplicity) (v : WordTerm w (arrow p p)) :
    BarGluing.subst (rσ c b) vt⟦v⟧ = vt⟦v.stack (unitAt c b)⟧ := by
  rw [rσ, BarGluing.subst_comp, cohomologyMap_refill, cohomologyMap_letter, σ, subst_stack]

end

lemma hear1 {a : s.Color} {y : TermContext s.Color} {m n : BarGluing.ActiveMap ctx⟦a⟧ y}
    (h : ∀ v : WordTerm ctx⟦a⟧ a, BarGluing.subst m vt⟦v⟧ = BarGluing.subst n vt⟦v⟧) :
    m = n :=
  subst_ext (tuple_cons (fun v => tuple_nil (h v)))

lemma hear2 {a b : s.Color} {y : TermContext s.Color} {m n : BarGluing.ActiveMap ctx⟦a, b⟧ y}
    (h : ∀ (u : WordTerm ctx⟦a, b⟧ a) (v : WordTerm ctx⟦a, b⟧ b),
      BarGluing.subst m vt⟦u, v⟧ = BarGluing.subst n vt⟦u, v⟧) : m = n :=
  subst_ext (tuple_cons (fun u => tuple_cons (fun v => tuple_nil (h u v))))

lemma lσ_nil : lσ c .zero = 𝟙 _ :=
  hear1 fun _ => by rw [cohomologyMap_lσ,nil_unit,WordTerm.unit_stack,BarGluing.subst_id]

lemma rσ_nil : rσ c .zero = 𝟙 _ :=
  hear1 fun _ => by rw [cohomologyMap_rσ,nil_unit,WordTerm.stack_unit,BarGluing.subst_id]

lemma lσ_letter (a b : Diagram) :
    letter c (multiplicity b) ≫ lσ c (multiplicity a) = letter c (pairMultiplicity a b) := by
  refine subst_ext (tuple_nil ?_)
  rw [BarGluing.subst_comp, cohomologyMap_letter, cohomologyMap_letter, cohomologyMap_lσ,
      finger_stack]

lemma rσ_letter (a b : Diagram) :
    letter c (multiplicity a) ≫ rσ c (multiplicity b) = letter c (pairMultiplicity a b) := by
  refine subst_ext (tuple_nil ?_)
  rw [BarGluing.subst_comp, cohomologyMap_letter, cohomologyMap_letter, cohomologyMap_rσ,
      finger_stack]

lemma lσ_twice (a b : Diagram) :
    lσ c (multiplicity b) ≫ lσ c (multiplicity a) = lσ c (pairMultiplicity a b) := by
  apply hear1; intro
  rw [BarGluing.subst_comp, cohomologyMap_lσ, cohomologyMap_lσ, cohomologyMap_lσ, ← finger_stack,
      WordTerm.stack_assoc]

lemma rσ_twice (a b : Diagram) :
    rσ c (multiplicity a) ≫ rσ c (multiplicity b) = rσ c (pairMultiplicity a b) := by
  apply hear1; intro
  rw [BarGluing.subst_comp, cohomologyMap_rσ, cohomologyMap_rσ, cohomologyMap_rσ, ← finger_stack,
      WordTerm.stack_assoc]

variable (F)

abbrev generator (F : SplitDiagram (TermContext s.Color) DGCat) (c : NullaryArrow p p)
    (a : Multiplicity) :
    (F.obj (AlgebraContext p)).bundled :=
  F.nullaryValue (letter c a)

structure GeneratorData (F : SplitDiagram (TermContext s.Color) DGCat) (c : NullaryArrow p p) :
    Prop where
  seg : F.Segal
  gen : (F.obj (AlgebraContext p)).bundled.Generates (diagramObj (generator F c))
  noReflections : HasDualityBases (generator F c)

abbrev gradedHoms (F : SplitDiagram (TermContext s.Color) DGCat) (c : NullaryArrow p p)
    (a b : Multiplicity) :=
  HomAt F (generator F c a) (generator F c b)

abbrev generatorHoms (F : SplitDiagram (TermContext s.Color) DGCat) (c : NullaryArrow p p)
    (a b : Diagram) :=
  gradedHoms F c (multiplicity a) (multiplicity b)

abbrev unitLabel (F : SplitDiagram (TermContext s.Color) DGCat) (c : NullaryArrow p p)
    (a : Diagram) :
    generatorHoms F c a a := identityClass (A := F.obj (AlgebraContext p)) _

lemma matchesEndpoints_pair (a b : Diagram) :
    MatchesEndpoints F (σ p) (letter c (multiplicity a)) (generator F c (multiplicity a))
      (generator F c (multiplicity b))
      (generator F c (pairMultiplicity a b)) := by
  refine ⟨rfl, ?_⟩
  unfold plug generator
  rw [← act_seq, ← F.nullaryValue_comp]
  exact congrArg F.nullaryValue (lσ_letter c a b)

variable {F c}

lemma mapsTensorTo_lσ_nil (seg : F.Segal) (c : NullaryArrow p p)
    {i j : (F.obj (AlgebraContext p)).Obj} (v : HomAt F i j) :
    MapsTensorTo F (σ p) (letter c .zero) (letter c .zero) (unitLabel F c through) v v := by
  apply (MapsTensorTo.unit_iff seg rfl).mpr
  change MapsClassTo (F.act (lσ c .zero)) _ _
  rw [lσ_nil, F.act_id]
  exact mapsClassTo_id _

lemma mapsTensorTo_rσ_nil (seg : F.Segal) {a b : Multiplicity} (u : gradedHoms F c a b) :
    MapsTensorTo F (σ p) (letter c a) (letter c b) u (unitLabel F c through) u := by
  apply (MapsTensorTo.hochschildChains seg rfl rfl (q := letter c .zero) rfl).mpr
  change MapsClassTo (F.act (rσ c .zero)) _ _
  rw [rσ_nil, F.act_id]
  exact mapsClassTo_id _

namespace GeneratorData
variable (B : GeneratorData F c)

include B in
lemma concentratedHoms (a b : Multiplicity) : ConcentratedInZero (gradedHoms F c a b) := by
  intro i hi x hx
  by_contra e
  exact hi (B.noReflections.concentrated _ _ i x hx e)

def multiplication : TensorLaw (generator F c) where
  tensor a a' b b' :=
    (labelTransport B.seg (matchesEndpoints_pair F c a b) (matchesEndpoints_pair F c a' b')).e
  graded x y := (labelTransport _ _ _).deg x y
  tensor_comp := by
    intro a a' a'' b b' b'' u u' v v'
    exact MapsTensorTo.uniq B.seg
      (track_mapsTensorTo B.seg (matchesEndpoints_pair F c a b) (matchesEndpoints_pair F c a'' b'') _ _)
      (MapsTensorTo.mul (B.concentratedHoms _ _)
        (track_mapsTensorTo B.seg (matchesEndpoints_pair F c a' b') (matchesEndpoints_pair F c a'' b'') u' v')
        (track_mapsTensorTo B.seg (matchesEndpoints_pair F c a b) (matchesEndpoints_pair F c a' b') u v))
  tensor_id a b :=
    MapsTensorTo.uniq B.seg
      (track_mapsTensorTo B.seg (matchesEndpoints_pair F c a b) (matchesEndpoints_pair F c a b) _ _)
      (MapsTensorTo.unit (matchesEndpoints_pair F c a b))
  left_unit {a b} u :=
    MapsTensorTo.uniq B.seg
      (track_mapsTensorTo B.seg (matchesEndpoints_pair F c through a) (matchesEndpoints_pair F c through b) _ _)
      (mapsTensorTo_lσ_nil B.seg c u)
  right_unit {a b} u :=
    MapsTensorTo.uniq B.seg
      (track_mapsTensorTo B.seg (matchesEndpoints_pair F c a through) (matchesEndpoints_pair F c b through) _ _)
      (mapsTensorTo_rσ_nil B.seg u)

abbrev pair {a a' b b' : Diagram} (u : generatorHoms F c a a') (v : generatorHoms F c b b') :
    gradedHoms F c (pairMultiplicity a b) (pairMultiplicity a' b') :=
  B.multiplication.tensor a a' b b' u v

lemma pair_mapsTensorTo {a a' b b' : Diagram} (u : generatorHoms F c a a')
    (v : generatorHoms F c b b') :
    MapsTensorTo F (σ p) (letter c (multiplicity a)) (letter c (multiplicity a')) u v
      (B.pair u v) :=
  track_mapsTensorTo B.seg (matchesEndpoints_pair F c a b) (matchesEndpoints_pair F c a' b') u v

lemma pair_lσ (a : Diagram) {b b' : Diagram} (v : generatorHoms F c b b') :
    MapsClassTo (F.act (lσ c (multiplicity a))) v (B.pair (unitLabel F c a) v) :=
  (MapsTensorTo.unit_iff B.seg rfl).mp (B.pair_mapsTensorTo _ _)

lemma pair_rσ {a a' : Diagram} (u : generatorHoms F c a a') (b : Diagram) :
    MapsClassTo (F.act (rσ c (multiplicity b))) u (B.pair u (unitLabel F c b)) :=
  (MapsTensorTo.hochschildChains B.seg rfl rfl (q := letter c (multiplicity b)) rfl).mp
    (B.pair_mapsTensorTo _ _)

section
variable (d : generatorHoms F c through through)

private abbrev LL : gradedHoms F c .two .two :=
  B.multiplication.tensor cupCap cupCap cupCap cupCap (B.multiplication.leftAction cupCap d)
    (unitLabel F c cupCap)

private abbrev RR : gradedHoms F c .two .two :=
  B.multiplication.tensor cupCap cupCap cupCap cupCap (unitLabel F c cupCap)
    (B.multiplication.rightAction cupCap d)

private abbrev wholeUnit : gradedHoms F c .two .two :=
  identityClass (A := F.obj (AlgebraContext p)) _

private lemma LL_mapsTensorTo :
    MapsTensorTo F (σ p) (letter c .zero) (letter c .zero) d (wholeUnit (c := c)) (B.LL d) := by
  apply (MapsTensorTo.hochschildChains B.seg rfl rfl (q := letter c .two) rfl).mpr
  change MapsClassTo (F.act (rσ c (pairMultiplicity cupCap cupCap))) _ _
  rw [← rσ_twice, F.act_comp]
  exact mapsClassTo_seq (B.pair_rσ d cupCap) (B.pair_rσ (a := cupCap) (a' := cupCap)
      (B.multiplication.leftAction cupCap d) cupCap)

private lemma RR_mapsTensorTo :
    MapsTensorTo F (σ p) (letter c .two) (letter c .two) (wholeUnit (c := c)) d (B.RR d) := by
  apply (MapsTensorTo.unit_iff B.seg rfl).mpr
  change MapsClassTo (F.act (lσ c (pairMultiplicity cupCap cupCap))) _ _
  rw [← lσ_twice, F.act_comp]
  exact mapsClassTo_seq (B.pair_lσ cupCap d) (B.pair_lσ cupCap (b := cupCap) (b' := cupCap)
      (B.multiplication.rightAction cupCap d))

end

lemma melt : CupCap.Balanced B.multiplication where
  coevaluation := by
    intro d u
    change gradedHoms F c .zero .two at u
    change gradedHoms F c .zero .zero at d
    exact
      (swapMapsTensorTo B.seg (mapsTensorTo_rσ_nil B.seg d) (mapsTensorTo_lσ_nil B.seg c u)
        (mapsTensorTo_lσ_nil B.seg c u) (B.LL_mapsTensorTo d) (B.concentratedHoms _ _) (B.concentratedHoms _ _)).symm.trans
      (swapMapsTensorTo B.seg (mapsTensorTo_rσ_nil B.seg u) (B.RR_mapsTensorTo d)
        (mapsTensorTo_lσ_nil B.seg c d) (mapsTensorTo_rσ_nil B.seg u) (B.concentratedHoms _ _) (B.concentratedHoms _ _)).symm
  evaluation := by
    intro d u
    change gradedHoms F c .two .zero at u
    change gradedHoms F c .zero .zero at d
    exact
      (swapMapsTensorTo B.seg (B.LL_mapsTensorTo d) (mapsTensorTo_lσ_nil B.seg c u)
        (mapsTensorTo_lσ_nil B.seg c u) (mapsTensorTo_rσ_nil B.seg d) (B.concentratedHoms _ _) (B.concentratedHoms _ _)).trans
      (swapMapsTensorTo B.seg (mapsTensorTo_rσ_nil B.seg u) (mapsTensorTo_lσ_nil B.seg c d)
        (B.RR_mapsTensorTo d) (mapsTensorTo_rσ_nil B.seg u) (B.concentratedHoms _ _) (B.concentratedHoms _ _))

lemma nonempty_dualityBases : Nonempty (DualityBases B.multiplication) :=
  B.noReflections.exists_bases B.multiplication B.melt

end GeneratorData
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

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

section
universe u
variable {C : Type u} [WordGrammar C] {a : C} {x y z : TermContext C}
    {F : SplitDiagram (TermContext C) DGCat} {p p' : NullaryOp ctx⟦a⟧}

lemma MapsTensorTo.pre_right (s : F.Segal)
    {i i' : (F.obj ctx⟦a⟧).Obj} (e : F.nullaryValue p = i) (e' : F.nullaryValue p' = i')
    {m : BarGluing.ActiveMap (z.cons a) y} {t : BarGluing.ActiveMap x z}
    {j j' : (F.obj x).Obj} {jj jj' : (F.obj z).Obj} {k k' : (F.obj y).Obj}
    {u : HomAt F i i'} {v : HomAt F j j'} {vv : HomAt F jj jj'} {w : HomAt F k k'}
    (g : MapsClassTo (F.act t) v vv) :
    MapsTensorTo F m p p' u vv w ↔ MapsTensorTo F (BarGluing.consMap (𝟙 _) t ≫ m) p p' u v w := by
  have h : MapsClassTo (F.act (𝟙 _)) u u := by rw [F.act_id]; exact mapsClassTo_id _
  simpa only [Category.comp_id] using (MapsTensorTo.pre (m := m) (w := w) s e e' h g)

end

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

abbrev ModuleObject (p : s.Node) (F : SplitDiagram (TermContext s.Color) DGCat) :=
  (F.obj (ModuleContext p)).Obj

variable (c : NullaryArrow p p)

abbrev ModuleOperation (p : s.Node) :=
  BarGluing.ActiveMap ((ModuleContext p).cons (arrow p p)) (ModuleContext p)

abbrev leftInsertion (a : Multiplicity) := atGenerator (ℓμ p) (letter c a)

abbrev rightInsertion (a : Multiplicity) := atGenerator (ρμ p) (letter c a)

lemma cohomologyMap_ln (a : Multiplicity) {w : TermContext s.Color}
    (u : WordTerm w (bimodule p p)) :
    BarGluing.subst (leftInsertion c a) vt⟦u⟧ = vt⟦(unitAt c a).left u⟧ := by
  rw [leftInsertion, subst_atGenerator, ℓμ, subst_left]

lemma cohomologyMap_rn (a : Multiplicity) {w : TermContext s.Color}
    (u : WordTerm w (bimodule p p)) :
    BarGluing.subst (rightInsertion c a) vt⟦u⟧ = vt⟦u.right (unitAt c a)⟧ := by
  rw [rightInsertion, subst_atGenerator, ρμ, subst_right]

lemma ln_nil : leftInsertion c .zero = 𝟙 _ :=
  hear1 fun _ => by rw [cohomologyMap_ln,nil_unit,WordTerm.unit_left,BarGluing.subst_id]

lemma rn_nil : rightInsertion c .zero = 𝟙 _ :=
  hear1 fun _ => by rw [cohomologyMap_rn,nil_unit,WordTerm.right_unit,BarGluing.subst_id]

lemma rn_twice (a b : Diagram) :
    rightInsertion c (multiplicity a) ≫ rightInsertion c (multiplicity b) =
      rightInsertion c (pairMultiplicity a b) := by
  apply hear1; intro
  rw [BarGluing.subst_comp, cohomologyMap_rn, cohomologyMap_rn, cohomologyMap_rn, ← finger_stack,
      WordTerm.right_right]

variable (x : ModuleObject p F)

abbrev preservesUnit (m : ModuleOperation p) :=
  atGenerator m (letter c .zero) = 𝟙 _

abbrev actionAt (m : ModuleOperation p) : Multiplicity → ModuleObject p F
  | .zero => x
  | a => (F.act (atGenerator m (letter c a))).obj x

lemma reach_actionAt {m : ModuleOperation p} (h : preservesUnit c m) (a : Multiplicity) :
    (F.act (atGenerator m (letter c a))).obj x = actionAt c x m a := by
  cases a
  · rw [h, F.act_id]; rfl
  · rfl
  · rfl

lemma matchesEndpoints_actionAt {m : ModuleOperation p} (h : preservesUnit c m) (a : Multiplicity) :
    MatchesEndpoints F m (letter c a) (generator F c a) x (actionAt c x m a) := by
  refine ⟨rfl, ?_⟩
  unfold plug
  rw [← act_seq]
  exact reach_actionAt _ _ h a

abbrev leftAction := actionAt c x (ℓμ p)

abbrev rightAction := actionAt c x (ρμ p)

lemma reach_ln (a : Multiplicity) : (F.act (leftInsertion c a)).obj x = leftAction c x a :=
  reach_actionAt c x (ln_nil c) a

lemma reach_rn (a : Multiplicity) : (F.act (rightInsertion c a)).obj x = rightAction c x a :=
  reach_actionAt c x (rn_nil c) a

lemma reach_rn_twice (a b : Diagram) :
    (F.act (rightInsertion c (multiplicity b))).obj (rightAction c x (multiplicity a)) =
      rightAction c x (pairMultiplicity a b) := by
  rw [← reach_rn, ← act_seq, rn_twice, reach_rn]

namespace GeneratorData
variable {c} (B : GeneratorData F c)
variable {a a' a'' : Multiplicity} {m : ModuleOperation p}

def actionPath (h : preservesUnit c m) :
    Hom (gradedHoms F c a a') (HomAt F (actionAt c x m a) (actionAt c x m a')) where
  map := (labelTransport B.seg (matchesEndpoints_actionAt c x h a) (matchesEndpoints_actionAt c x h a')).e.flip (identityClass x)
  preservesDegree := by
    intro g u hu
    have k :=
      (labelTransport B.seg (matchesEndpoints_actionAt c x h a)
          (matchesEndpoints_actionAt c x h a')).deg
      hu ((Morita.IndexedCategory.ofCategory (F.obj (ModuleContext p))).one_degree x)
    rw [add_zero] at k
    exact k
  comm _ := map_zero _

lemma actionPath_mapsTensorTo (h : preservesUnit c m) (u : gradedHoms F c a a') :
    MapsTensorTo F m (letter c a) (letter c a') u (identityClass x) (B.actionPath x h u) :=
  track_mapsTensorTo B.seg (matchesEndpoints_actionAt c x h a) (matchesEndpoints_actionAt c x h a')
    _ _

lemma actionPath_comp (h : preservesUnit c m) (u : gradedHoms F c a' a'') (v : gradedHoms F c a a') :
    B.actionPath x h (u ◦ v) = B.actionPath x h u ◦ B.actionPath x h v := by
  have k :=
    MapsTensorTo.mul (B.concentratedHoms _ _) (B.actionPath_mapsTensorTo x h u)
      (B.actionPath_mapsTensorTo x h v)
  unfold identityClass at k
  rw [unit_composition] at k
  exact MapsTensorTo.uniq B.seg (B.actionPath_mapsTensorTo x h _) k

lemma actionPath_identityClass (h : preservesUnit c m) (a : Multiplicity) :
    B.actionPath x (a := a) (a' := a) h (identityClass (A := F.obj (AlgebraContext p)) _) =
      identityClass _ :=
  MapsTensorTo.uniq B.seg (B.actionPath_mapsTensorTo x h _) (MapsTensorTo.unit
      (matchesEndpoints_actionAt c x h a))

abbrev rightPath : Hom (gradedHoms F c a a') (HomAt F (rightAction c x a) (rightAction c x a')) :=
  B.actionPath x (rn_nil c)

abbrev leftPath : Hom (gradedHoms F c a a') (HomAt F (leftAction c x a) (leftAction c x a')) :=
  B.actionPath x (ln_nil c)

lemma run_mapsTensorTo (u : gradedHoms F c a a') :
    MapsTensorTo F (ρμ p) (letter c a) (letter c a') u (identityClass x) (B.rightPath x u) :=
  B.actionPath_mapsTensorTo x (rn_nil c) u

lemma walk_mapsTensorTo (u : gradedHoms F c a a') :
    MapsTensorTo F (ℓμ p) (letter c a) (letter c a') u (identityClass x) (B.leftPath x u) :=
  B.actionPath_mapsTensorTo x (ln_nil c) u

lemma right_west {a a' : Diagram} (u : generatorHoms F c a a') (b : Diagram) :
    MapsClassTo (F.act (rightInsertion c (multiplicity b))) (B.rightPath x u)
      (B.rightPath x (B.pair u (unitLabel F c b))) := by
  apply (MapsTensorTo.post B.seg (B.run_mapsTensorTo x u)).mp
  have e : ρμ p ≫ rightInsertion c (multiplicity b) =
      BarGluing.consMap (rσ c (multiplicity b)) (𝟙 _) ≫ ρμ p := by
    apply hear2; intro _ _
    rw [BarGluing.subst_comp, BarGluing.subst_comp, ρμ, subst_right, cohomologyMap_rn,
      subst_consMap, cohomologyMap_rσ, head_cons, BarGluing.subst_id, subst_right, WordTerm.right_right]
  have idb : MapsClassTo (F.act (𝟙 _)) (identityClass x) (identityClass x) := by
    rw [F.act_id]; exact mapsClassTo_id _
  rw [e]
  apply (MapsTensorTo.pre B.seg rfl rfl (B.pair_rσ u b) idb).mp
  rw [rσ_letter, rσ_letter]
  exact B.run_mapsTensorTo x _

lemma right_east (a : Diagram) {b b' : Diagram} (v : generatorHoms F c b b') :
    MapsTensorTo F (ρμ p) (letter c (multiplicity b)) (letter c (multiplicity b'))
      v (identityClass (rightAction c x (multiplicity a)))
        (B.rightPath x (B.pair (unitLabel F c a) v)) := by
  have i :
      MapsClassTo (F.act (rightInsertion c (multiplicity a))) (identityClass x)
        (identityClass (rightAction c x (multiplicity a))) :=
    MapsTo.unit (reach_rn c x _)
  have e : BarGluing.consMap (𝟙 _) (rightInsertion c (multiplicity a)) ≫ ρμ p =
      BarGluing.consMap (lσ c (multiplicity a)) (𝟙 _) ≫ ρμ p := by
    apply hear2; intro _ _
    rw [BarGluing.subst_comp, BarGluing.subst_comp, subst_consMap, BarGluing.subst_id, head_cons,
        cohomologyMap_rn,
      subst_consMap, cohomologyMap_lσ, head_cons, BarGluing.subst_id, ρμ, subst_right, subst_right, WordTerm.right_right]
  have idx : MapsClassTo (F.act (𝟙 _)) (identityClass x) (identityClass x) := by
    rw [F.act_id]; exact mapsClassTo_id _
  apply (MapsTensorTo.pre_right B.seg rfl rfl i).mpr
  rw [e]
  apply (MapsTensorTo.pre B.seg rfl rfl (B.pair_lσ a v) idx).mp
  rw [lσ_letter, lσ_letter]
  exact B.run_mapsTensorTo x _

lemma west_bridge (u : gradedHoms F c a a') (b : Multiplicity)
    {k k' : ModuleObject p F} (w : HomAt F k k') :
    MapsTensorTo F (ℓμ p) (letter c a) (letter c a') u (identityClass (rightAction c x b)) w ↔
      MapsClassTo (F.act (rightInsertion c b)) (B.leftPath x u) w := by
  have i :
      MapsClassTo (F.act (rightInsertion c b)) (identityClass x)
        (identityClass (rightAction c x b)) :=
    MapsTo.unit (reach_rn c x _)
  have e : BarGluing.consMap (𝟙 _) (rightInsertion c b) ≫ ℓμ p = ℓμ p ≫ rightInsertion c b := by
    apply hear2; intro _ _
    rw [BarGluing.subst_comp, BarGluing.subst_comp, subst_consMap, BarGluing.subst_id, head_cons,
        cohomologyMap_rn,
      ℓμ, subst_left, subst_left, cohomologyMap_rn, WordTerm.right_left]
  rw [MapsTensorTo.pre_right B.seg rfl rfl i, e]
  exact MapsTensorTo.post B.seg (B.walk_mapsTensorTo x u)

lemma east_bridge (a : Diagram) {b b' : Multiplicity} (v : gradedHoms F c b b')
    {k k' : ModuleObject p F} (w : HomAt F k k') :
    MapsTensorTo F (ℓμ p) (letter c (multiplicity a)) (letter c (multiplicity a)) (unitLabel F c a)
      (B.rightPath x v) w ↔
      MapsTensorTo F (ρμ p) (letter c b) (letter c b') v (identityClass
          (leftAction c x (multiplicity a))) w := by
  have i :
      MapsClassTo (F.act (leftInsertion c (multiplicity a))) (identityClass x)
        (identityClass (leftAction c x (multiplicity a))) :=
    MapsTo.unit (reach_ln c x _)
  have e :
      BarGluing.consMap (𝟙 _) (leftInsertion c (multiplicity a)) ≫ ρμ p = ρμ p ≫
        leftInsertion c (multiplicity a) := by
    apply hear2; intro _ _
    rw [BarGluing.subst_comp, BarGluing.subst_comp, subst_consMap, BarGluing.subst_id, head_cons,
        cohomologyMap_ln,
      ρμ, subst_right, subst_right, cohomologyMap_ln, WordTerm.right_left]
  unfold unitLabel
  rw [MapsTensorTo.unit_iff B.seg rfl, MapsTensorTo.pre_right B.seg rfl rfl i, e]
  exact (MapsTensorTo.post B.seg (B.run_mapsTensorTo x v)).symm

end GeneratorData

abbrev leftProduct (a b : Multiplicity) :=
  (F.act (ℓμ p)).obj (plug F (letter c a) (rightAction c x b))

lemma reach_blend (a b : Multiplicity) :
    (F.act (rightInsertion c b)).obj (leftAction c x a) = leftProduct c x a b := by
  have e : leftInsertion c a ≫ rightInsertion c b = rightInsertion c b ≫ leftInsertion c a := by
    apply hear1; intro
    rw [BarGluing.subst_comp, BarGluing.subst_comp, cohomologyMap_rn, cohomologyMap_ln]
    rw [cohomologyMap_rn, cohomologyMap_ln, WordTerm.right_left]
  rw [← reach_ln, ← act_seq, e, act_seq, reach_rn, leftInsertion, atGenerator, act_seq]

end CyclicAction
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
