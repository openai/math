import OAI.CategoryTheory.BigradedDG.CompositionConstraint
import OAI.CategoryTheory.BigradedDG.GraphBimodule
import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.BigradedDG.OppositeActions
import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram

/-!
A graded comparison of diagonal and representable classes gives the pairing criterion for binary
operations.
-/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG

namespace MarkedFamily
variable {A B : DG.DGCat} {I : Type}

theorem ascend (p : A ⟶ B) (hp : DGCat.DKEquivalence p) (x : I → A.Obj)
    {X Y : MarkedFamily (p.obj ∘ x)} (h : (X.pull p x).Same (Y.pull p x)) :
    X.Same Y := by
  have : (DGModule.homotopical_pull p).lift.IsEquivalence := hp.morita.equivalence
  obtain ⟨e, k⟩ := h
  let d : Ho.of X.carrier ≅ Ho.of Y.carrier :=
    (DGModule.homotopical_pull p).lift.preimageIso e
  have de : (DGModule.homotopical_pull p).map d.hom = e.hom :=
    (DGModule.homotopical_pull p).lift.map_preimage (X := Ho.of X.carrier) (Y := Ho.of Y.carrier) e.hom
  refine ⟨d, fun i => ?_⟩
  erw [← DerivedHom.mapModuleH_pull p d.hom (b := x i), de]
  exact k i

end MarkedFamily

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
variable (t : ℤ) {P Q : Morita.Bimodule A B} {i : I} {j : J}

def shiftMM (f : Morita.BimoduleMap P Q) : Morita.BimoduleMap (P.shiftQ t) (Q.shiftQ t) :=
  ⟨⟨fun j i => QDegree.shiftQMap rfl (f.app i j), f.underlying.right_natural,
        f.underlying.left_natural⟩⟩

lemma shiftMM_q {f : Morita.BimoduleMap P Q} (h : f.QuasiIso) : (shiftMM t f).QuasiIso :=
  fun i j => (QDegree.quasi_shiftQMap rfl _).mpr (h i j)

lemma shiftMM_h (f : Morita.BimoduleMap P Q) (x : P.cohomology i j) :
    (shiftMM t f).mapCohomology (P.shiftQClass t x) = Q.shiftQClass t (f.mapCohomology x) :=
  rfl

variable {e : Bool}

def shiftZig {P Q : Morita.Bimodule A B} :
    Morita.Zigzag e P Q → Morita.Zigzag e (P.shiftQ t) (Q.shiftQ t)
  | .forward f q => .forward (shiftMM t f) (fun h => shiftMM_q t (q h))
  | .backward f q => .backward (shiftMM t f) (shiftMM_q t q)
  | .trans u v => .trans (shiftZig u) (shiftZig v)

lemma shiftZig_h (d : Morita.Zigzag e P Q) (x : P.cohomology i j) :
    (shiftZig t d).cohomMap (P.shiftQClass t x) = Q.shiftQClass t (d.cohomMap x) := by
  induction d with
  | forward => rw [shiftZig,Morita.Zigzag.forward_cohomMap,Morita.Zigzag.forward_cohomMap,shiftMM_h]
  | backward => rw [shiftZig,Morita.Zigzag.backward_cohomMap,Morita.Zigzag.backward_cohomMap]; rfl
  | trans => simp [shiftZig, *]

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

/-! Extract a marked column of a matrix. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category DG
open OAI.Algebra.BigradedComplex BigradedDG
open MarkedFamily
attribute [local instance] DGCat.relativeDK

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {L : Type} {x : L → I}

abbrev disk (P : Morita.Bimodule A B) (j : J) : DGModule A.toCategory :=
  ⟨P.underlying.left j, P.unital.b j⟩

def column (P : Morita.Bimodule A B) (j : J) (m : ∀ i, P.cohomology (x i) j) :
    MarkedFamily (A := A.toCategory) x :=
  ⟨disk P j, fun i => GrassmannH.pure (m i)⟩

lemma column_step {P Q : Morita.Bimodule A B} (f : Morita.BimoduleMap P Q) (q : f.QuasiIso)
    (j : J) (m : ∀ i, P.cohomology (x i) j) (n : ∀ i, Q.cohomology (x i) j)
    (h : ∀ i, f.mapCohomology (m i) = n i) :
    (column P j m).Same (column Q j n) := by
  let g : disk P j ⟶ disk Q j :=
    ⟨fun i => f.app i j, fun _ _ => f.underlying.left_natural ..⟩
  exact MarkedFamily.via g (fun i => q i j) (fun i =>
    (GrassmannH.map_pure f.mapCohomology (m i)).trans (congrArg GrassmannH.pure (h i)))

lemma column_de {P Q : Morita.Bimodule A B} (e : Morita.DerivedEquivalence P Q)
    (j : J) (m : ∀ i, P.cohomology (x i) j) (n : ∀ i, Q.cohomology (x i) j)
    (h : ∀ i, e.cohomMap (m i) = n i) :
    (column P j m).Same (column Q j n) := by
  induction e with
  | forward f q =>
    exact column_step f (q rfl) j m n fun i => by rw [← h,Morita.Zigzag.forward_cohomMap]
  | backward f q =>
    exact (column_step f q j n m
        fun i => by rw [← h, Morita.Zigzag.backward_cohomMap, Morita.CohomologyMap.apply_inv]).symm
  | trans u v hu hv =>
    exact (hu m (fun i => u.cohomMap (m i)) (fun _ => rfl)).trans
      (hv _ n fun i => by rw [← h, Morita.Zigzag.trans_cohomMap])

variable {f : I → J}

/-- Stack column with marks. -/
def lift (F : Morita.QuasiFunctor A B f) (b : J) (m : ∀ i, B.cohomHom b (f (x i))) :
    MarkedFamily (A := A.toCategory) x :=
  column F.bimodule b (fun i => F.mark (x i) ◁ m i)

lemma lift_named {F G : Morita.QuasiFunctor A B f} (h : F.markedMap = G.markedMap)
    (b : J) (m : ∀ i, B.cohomHom b (f (x i))) :
    (lift F b m).Same (lift G b m) := by
  obtain ⟨e⟩ := MarkedDG.marked_eq.mp h
  exact column_de e.eqv b _ _ (fun i => by rw [Morita.Zigzag.rightAction, e.mark])

lemma lift_fun (s : Morita.DGFunctor A B) (b : J)
    (m : ∀ i, B.cohomHom b (s.obj (x i))) :
    lift (Morita.toQuasiFunctor s) b m = representable (A := A.toCategory) s b
      (fun i => GrassmannH.pure (m i)) := by
  have e : (fun i => (Morita.toQuasiFunctor s).mark (x i) ◁ m i) = m :=
    funext (fun i => Morita.id_cohomComp (m i))
  exact congrArg (column (Morita.toQuasiFunctor s).bimodule b) e

lemma lift_compare {T : DG.DGCat} (F : Morita.QuasiFunctor A B f) (s : Morita.DGFunctor A B)
    (h : F.markedMap = MarkedDG.strict s)
    (t : A.toCategory ⟶ T) (e : B.toCategory ⟶ T) (ff : DGCat.QuasiFullyFaithful e)
    (ht : s ≫ e = t)
    (b : J) (u : T.Obj) (bu : e.obj b = u)
    (m : ∀ i, B.cohomHom b (f (x i)))
    (n : ∀ i, GrassmannHomH T u (t.obj (x i)))
    (lab : ∀ i, e.obj (f (x i)) = t.obj (x i))
    (mk : ∀ i, send e bu (lab i) (GrassmannH.pure (m i)) = n i) :
    (lift F b m).Same (representable t u n) := by
  have : f = s.obj := congrArg MarkedDG.Hom.obj h
  subst f
  refine (lift_named (G := Morita.toQuasiFunctor s) h b m).trans ?_
  rw [lift_fun]
  exact representable_ff _ _ e ff ht bu mk

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

/-! Bending criterion via marked modules, actual wire labels. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category DG
open OAI.Algebra.BigradedComplex BigradedDG MarkedFamily

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {g : I × J → K}

def inducedMarks (m : Morita.DGFunctor A B.op) (t : ℤ) {L : Type} {x : L → I × J}
    (k : ∀ i, m.obj (x i).1 = (x i).2) : MarkedFamily (A := (A ⊠ B).toCategory) x :=
  (twist (pairWithOpposite (A := A.toCategory) (B := B.toCategory) m) k).shift t

abbrev productIndices (m : Morita.DGFunctor A B.op) (i : I) : I × J := (i, m.obj i)

variable (m : Morita.DGFunctor A B.op) (t : ℤ)

abbrev shiftedMarks : MarkedFamily (A := (A ⊠ B).toCategory) (productIndices m) :=
  inducedMarks m t (fun _ => rfl)

lemma induce {L : Type} {x : L → I × J}
    (X : MarkedFamily (A := (A ⊠ B).toCategory) x) (P : Morita.Bimodule A B.op)
      (r : BimoduleComparison P X.carrier)
    (w : ∀ i, P.cohomology (x i).1 (x i).2)
    (e : ∀ i, mapH (r.f _ _) (w i) = Grassmann.coeff ∅ (X.pt i)) :
    ∃ d : Morita.DerivedEquivalence (P.shiftQ t) (cut (X.shift t).carrier),
      ∀ i, d.cohomMap (P.shiftQClass t (w i)) = distinguishedFamily (X.shift t) i := by
  exact ⟨.forward (r.run t) (fun _ => r.run_we t), fun i =>
    (Morita.Zigzag.forward_cohomMap ..).trans ((r.run_h t (w i)).trans (e i))⟩

abbrev baseMarks : MarkedFamily (A := (A ⊠ B).toCategory) (productIndices m) :=
  twist (pairWithOpposite (A := A.toCategory) (B := B.toCategory) m) (fun _ => rfl)

lemma start :
    ∃ d : Morita.DerivedEquivalence ((graphBimodule m).shiftQ t) (cut (shiftedMarks m t).carrier),
      ∀ i, d.cohomMap ((graphBimodule m).shiftQClass t ((Morita.toQuasiFunctor m).mark i)) =
        distinguishedFamily (shiftedMarks m t) i := by
  refine induce t (baseMarks m) (graphBimodule m) (graphComparison m)
    (fun i => (Morita.toQuasiFunctor m).mark i) ?_
  exact fun i => (graphComparison_f m ((Morita.toQuasiFunctor m).mark i)).trans
    (GrassmannH.coeff_pure_zero (B.one_degree (m.obj i))).symm

variable (M : Morita.QuasiFunctor A B.op m.obj)

lemma markedClass {X : MarkedFamily (A := (A ⊠ B).toCategory) (productIndices m)}
    (hm : M.markedMap = MarkedDG.strict m)
    (h : (shiftedMarks m t).Same X) :
    ∃ d : Morita.DerivedEquivalence (M.bimodule.shiftQ t) (cut X.carrier),
      ∀ i, d.cohomMap (M.bimodule.shiftQClass t (M.mark i)) = distinguishedFamily X i := by
  obtain ⟨p⟩ : Nonempty (M.MarkedIso (Morita.toQuasiFunctor m)) := MarkedDG.marked_eq.mp hm
  obtain ⟨d, k⟩ := start m t
  obtain ⟨u, v⟩ := opens h
  refine ⟨(shiftZig t p.eqv).trans (d.trans u), fun i => ?_⟩
  erw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.trans_cohomMap, shiftZig_h, p.mark, k, v]

lemma recover {X : Cochain} {z : Morita.Cohomology X} (h : Morita.Homogeneous (0, t) z) :
    Grassmann.coeff ∅ (GrassmannH.pure z) = z :=
  Grassmann.coeff_same (by rw [X.coh.parity_G h]; simp [sign])

variable (G : Morita.QuasiFunctor (A ⊠ B) C g) (c : K)
variable (w : ∀ i, C.cohomHom c (g (productIndices m i)))

lemma distinguishedFamily_lift (hw : ∀ i, Morita.Homogeneous (0, t) (w i)) (i : I) :
    distinguishedFamily (lift G c w) i =
      G.bimodule.rightAction (j' := c) (G.mark (productIndices m i)) (w i) :=
  recover t (zero_add ((0, t) : Degree) ▸ (G.degree_mark (productIndices m i)).rightAction (hw i))

lemma compatible (hm : M.markedMap = MarkedDG.strict m)
    (hw : ∀ i, Morita.Homogeneous (0, t) (w i))
    (h : (shiftedMarks m t).Same (lift G c w)) :
    ∃ d : Morita.DerivedEquivalence (M.bimodule.shiftQ t) (G.bimodule.split c),
      ∀ i, d.cohomMap (M.bimodule.shiftQClass t (M.mark i)) =
        G.bimodule.rightAction (j' := c) (G.mark (productIndices m i)) (w i) := by
  obtain ⟨d, k⟩ := markedClass m t M hm h
  exact ⟨d, fun i => (k i).trans (distinguishedFamily_lift m t G c w hw i)⟩

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open MarkedFamily DG.DGCat
open DG.MarkedDG (strict)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {g : I × J → K}
variable (m : Morita.DGFunctor A B.op) (t : ℤ)
variable (G : Morita.QuasiFunctor (A ⊠ B) C g) (c : K)

lemma descend_comparison
    {L : Type} {D : DG.DGCat} (p : D ⟶ (A ⊠ B).toCategory) (hp : DKEquivalence p)
    (s : D ⟶ C.toCategory) (hg : strict p ≫ G.markedMap = strict s)
    (x : L → D.Obj) (y : L → I × J) (e : ∀ i, p.obj (x i) = y i)
    (k : ∀ i, m.obj (y i).1 = (y i).2)
    (w : ∀ i, C.cohomHom c (g (y i)))
    (a : ∀ i, g (y i) = s.obj (x i))
    (b : ∀ i, m.obj (p.obj (x i)).1 = (p.obj (x i)).2)
    (h :
      ((twist (x := x) (p ≫ pairWithOpposite (A := A.toCategory) (B := B.toCategory) m) b).shift
          t).Same
        (representable s c (fun i => send (𝟙 C.toCategory) rfl (a i) (GrassmannH.pure (w i))))) :
    (inducedMarks m t k).Same (lift G c w) := by
  have : p.obj ∘ x = y := funext e
  subst y
  refine ascend p hp x ?_
  have eq0 : (G.res (toFun p)).markedMap = strict s :=
    (MarkedDG.res_marked G (toFun p)).trans hg
  refine h.trans (lift_compare (G.res (toFun p)) (toFun s) eq0 s
    (𝟙 C.toCategory) (show DGCat.QuasiFullyFaithful (𝟙 C.toCategory) from ?_) (Category.comp_id _)
    c c rfl w _ a (fun _ => rfl)).symm
  exact fun i j => WeakEq.id (C.homComplex i j)

theorem criterion
    (M : Morita.QuasiFunctor A B.op m.obj) (hm : M.markedMap = strict m)
    (w : ∀ i, C.cohomHom c (g (productIndices m i)))
    (hw : ∀ i, Morita.Homogeneous (0, t) (w i))
    (warm : HasDiagonalComparison (A := A.toCategory) (B := B.toCategory) (C := C.toCategory) m t
      G.markedMap c (fun i => g (productIndices m i)) (fun i => GrassmannH.pure (w i))) :
    ∃ d : Morita.DerivedEquivalence (M.bimodule.shiftQ t) (G.bimodule.split c),
      ∀ i, d.cohomMap (M.bimodule.shiftQClass t (M.mark i)) =
        G.bimodule.rightAction (j' := c) (G.mark (productIndices m i)) (w i) := by
  obtain ⟨D, p, s, x, e, a, hp, hg, h⟩ := warm id
  exact compatible m t M G c w hm hw
    (descend_comparison m t G c p hp s hg x (productIndices m) e (fun _ => rfl) w a
      (fun i => geared_aux (A := A.toCategory) (B := B.toCategory) m (e i)) h)

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.DGCat OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.TangleCategory OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.CupCap
open OAI.Algebra.BigradedComplex BigradedDG OAI.Geometry.Skein.CylinderReparam
  OAI.Geometry.LittleDisks

variable {h : PhaseMode} {Y : Geometry.Manifold.Collars.OrientedManifold 2} {S : PhasePair}
  {K : Geometry.Skein.BallOperations} [IntervalOperations]

abbrev single (F : GlobalDiagram h) (e : Geometry.Skein.Cylinder.Boundary h Y) :=
  (actual F e.signature).toCategory

def AdmitsComparison {F : GlobalDiagram h} (s : IsLocal F) {r : Mirror F} (E : CupSystem r)
    (e : Geometry.Skein.Cylinder.Boundary h Y) :
    Prop :=
  HasDiagonalComparison (A := single F e) (B := single F e.rev)
    (C := single F (.unit e.src))
    (CupSystem.reflectFun r e) (degreeShift e)
    (s.pair (OrderedStack.join (a := e) (b := e.rev) rfl .half).op)
    (constantDecoration e.src)
    (fun a => cupTarget a .half)
    (fun a => GrassmannH.pure (E.cup a .half))

omit [IntervalOperations] in
lemma send_plain {A B : DG.DGCat} (f : A ⟶ B) {a a' b b'}
    (e : f.obj a = b) (e' : f.obj a' = b')
    (x : Morita.Cohomology (A.homComplex a a')) (y : Morita.Cohomology (B.homComplex b b'))
    (h : mapH (on f e e') x = y) :
    send f e e' (GrassmannH.pure x) = GrassmannH.pure y :=
  h ▸ GrassmannH.map_pure (Morita.CohomologyMap.ofMap (on f e e')) x

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open OAI.Algebra.BigradedComplex BigradedDG Morita.PairingComparison

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {g : I × J → K}
variable (m : Morita.DGFunctor A B.op) (t : ℤ)
variable (G : Morita.QuasiFunctor (A ⊠ B) C g) (c : K)
variable {i i' : I} {j j' : J}

abbrev splitClass (i) (j) (w : C.cohomHom c (g (i, j))) : (G.bimodule.split c).cohomology i j :=
  G.column (i, j) c w

lemma splitClass_left (w : C.cohomHom c (g (i, j))) (f : A.cohomHom i i') :
    f ▷ splitClass G c i j w = splitClass G c i' j (G.mapCohomology₂ f (B.one j) ⋄ w) := by
  rw [Morita.Bimodule.split_leftAction]
  unfold splitClass Morita.QuasiFunctor.mapCohomology₂
  rw [column_eq, column_eq, ← Morita.rightAction_assoc, G.lift_mark, Morita.actions_commute]

lemma splitClass_right (w : C.cohomHom c (g (i, j))) (hw : Morita.Homogeneous (0, t) w)
    (f : B.cohomHom j j') :
    splitClass G c i j w ◁ Morita.opposite B f =
      splitClass G c i j' (G.mapCohomology₂ (A.one i) f ⋄ w) := by
  have hg : Morita.Homogeneous (0, t) (splitClass G c i j w) := (G.column (i, j) c).map_degree hw
  induction f using (B.homComplex ..).coh.cx.toGrading.induction with
  | A => simp [*,splitClass,Morita.QuasiFunctor.mapCohomology₂]
  | H _ _ hf =>
    rw [Morita.Bimodule.split_rightAction _ _ hf hg, show koszulSign _ (0, t) = _ from ?_, one_smul]
    · unfold splitClass Morita.QuasiFunctor.mapCohomology₂
      rw [column_eq, column_eq, ← Morita.rightAction_assoc, G.lift_mark, Morita.actions_commute]
    · simp [koszulSign]

lemma splitClass_square
    (M : Morita.QuasiFunctor A B.op m.obj) (d : Morita.DerivedEquivalence (M.bimodule.shiftQ t)
        (G.bimodule.split c))
    (w : ∀ i, C.cohomHom c (g (productIndices m i)))
    (hw : ∀ i, Morita.Homogeneous (0, t) (w i))
    (mark : ∀ i, d.cohomMap (M.bimodule.shiftQClass t (M.mark i)) = splitClass G c i (m.obj i)
        (w i))
    (f : A.cohomHom i i') :
    G.mapCohomology₂ f (B.one (m.obj i)) ⋄ w i =
      G.mapCohomology₂ (A.one i') (unop B (M.mapCohomology f)) ⋄ w i' := by
  have hi : Function.Injective (splitClass G c i' (m.obj i)) :=
    (G.universal (i', m.obj i) c).injective
  apply hi
  rw [← splitClass_left, ← splitClass_right t _ _ _ (hw i'), ← mark, ← mark,
    ← Morita.Zigzag.leftAction, ← Morita.Zigzag.rightAction, ← shift_leftAction, ← shift_rightAction, ← M.lift_mark]
  rfl

theorem square
    (w : ∀ i, C.cohomHom c (g (productIndices m i)))
    (hw : ∀ i, Morita.Homogeneous (0, t) (w i))
    (warm : HasDiagonalComparison (A := A.toCategory) (B := B.toCategory) (C := C.toCategory) m t
      G.markedMap c (fun i => g (productIndices m i)) (fun i => GrassmannH.pure (w i)))
    (f : A.cohomHom i i') :
    G.mapCohomology₂ f (B.one (m.obj i)) ⋄ w i =
      G.mapCohomology₂ (A.one i') (unop B (mapH (m.map i i') f)) ⋄ w i' := by
  obtain ⟨d, mark⟩ := criterion m t G c (Morita.toQuasiFunctor m) rfl w hw warm
  rw [← Morita.toQuasiFunctor_cohomology m]
  exact splitClass_square m t G c (Morita.toQuasiFunctor m) d w hw mark f

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CupCap OAI.Geometry.Skein.SpatialAlgebra
open OAI.Algebra.BigradedComplex BigradedDG

private lemma exists_arrow_with_obj {X Y : MarkedDG} (p : X ⟶ Y) (f : X.Obj → Y.Obj)
    (h : p.obj = f) : ∃ a : Morita.QuasiFunctor X.dg Y.dg f, a.markedMap = p := by
  subst f
  exact ⟨p.rep, MarkedDG.rep_marked p⟩

variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
variable {M : Geometry.Manifold.Collars.CollaredPiece 2}
  {R : Bool → Geometry.Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (R i)}
  {g : Background h M}
variable (f : Insertion d g)

abbrev BinaryRealization (F : GlobalDiagram h) (f : Insertion d g) :=
  Morita.QuasiFunctor
    (actual F (d false) ⊠ actual F (d true))
    (actual F g)
    (fun p => applyBinary f p.1 p.2)

lemma exists_binaryRealization : ∃ G : BinaryRealization F f, G.markedMap = s.pair f :=
  exists_arrow_with_obj (s.pair f) _ (funext fun ⟨x, y⟩ => s.pair_obj f x y)

variable {x x' : DecoratedTangle (d false)} {y y' : DecoratedTangle (d true)}

lemma goL (G : BinaryRealization F f) (k : G.markedMap = s.pair f)
    (a : CupSystem.Hom F x x') (b : DecoratedTangle (d true)) :
    G.mapCohomology₂ a ((actual F _).one b) = CupSystem.mapHom (slotL f b) a := by
  have e := s.pair_mat_slotL f b
  rw [← k] at e
  have m := congrArg (fun p => ArrowMonoid.tag (p.map a)) e
  rw [CohomologyCat.comp_map, CohomologyCat.factorL_map] at m
  exact ArrowMonoid.tag_inj m

lemma goR (G : BinaryRealization F f) (k : G.markedMap = s.pair f)
    (a : DecoratedTangle (d false)) (b : CupSystem.Hom F y y') :
    G.mapCohomology₂ ((actual F _).one a) b = CupSystem.mapHom (slotR f a) b := by
  have e := s.pair_mat_slotR f a
  rw [← k] at e
  have m := congrArg (fun p => ArrowMonoid.tag (p.map b)) e
  rw [CohomologyCat.comp_map, CohomologyCat.factorR_map] at m
  exact ArrowMonoid.tag_inj m

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam OAI.Geometry.LittleDisks
  OAI.Geometry.Skein.CupCap OAI.Geometry.Skein.SpatialAlgebra
open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.CupCap.CupSystem (concatReverse)

variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)

section
variable {M : Geometry.Manifold.Collars.CollaredPiece 2}
  {R : Bool → Geometry.Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (R i)}
  {g : Background h M} (o : Insertion d g)

private lemma bridge
    (r : Morita.DGFunctor (actual F (d false)) (actual F (d true)).op)
    (u : DecoratedTangle (d false) → DecoratedTangle (d true)) (hu : r.obj = u)
    (c : DecoratedTangle g) (t : ℤ)
    (w : ∀ x, CupSystem.Hom F c (applyBinary o x (u x)))
    (hw : ∀ x, Morita.Homogeneous (0, t) (w x))
    (hot : HasDiagonalComparison
      (A := (actual F (d false)).toCategory)
      (B := (actual F (d true)).toCategory)
      (C := (actual F g).toCategory)
      r t (s.pair o) c (fun x => applyBinary o x (u x))
      (fun x => GrassmannH.pure (w x)))
    {x y : DecoratedTangle (d false)} (a : CupSystem.Hom F x y) (b : CupSystem.Hom F (u y) (u x))
    (hb : HEq b (mapH (r.map x y) a)) :
    CupSystem.mapHom (slotL o (u x)) a ⋄ w x =
    CupSystem.mapHom (slotR o y) b ⋄ w y := by
  obtain ⟨G, k⟩ := exists_binaryRealization s o
  rw [← goL s _ G k, ← goR s _ G k]
  rw [← k] at hot
  subst u
  rw [eq_of_heq hb]
  exact square r t G c w hw hot a

end

variable [IntervalOperations] {r : Mirror F} (E : CupSystem r)
variable {Y : Geometry.Manifold.Collars.OrientedManifold 2}
  {e : Geometry.Skein.Cylinder.Boundary h Y}

theorem mate (hot : AdmitsComparison s E e) {x y : DecoratedTangle e.signature}
    (f : CupSystem.Hom F x y) :
    CupSystem.mapHom (slotL (concatReverse e .half) x.mirror) f ⋄ E.cup x .half =
    CupSystem.mapHom (slotR (concatReverse e .half) y) (CupSystem.reflect r f) ⋄ E.cup y .half := by
  unfold AdmitsComparison at hot
  rw [via_join s x x.mirror] at hot
  exact bridge s (concatReverse e .half) (CupSystem.reflectFun r e)
    (fun x => DecoratedTangle.mirror (e := e) x) rfl
    (constantDecoration e.src) (degreeShift e)
    (fun a => E.cup a .half) (fun a => E.gr a .half)
    hot f (CupSystem.reflect r f) (HEq.refl _)

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
