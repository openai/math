import OAI.CategoryTheory.DG.BarGluing.DiagonalInsertion
import OAI.CategoryTheory.DG.TraceIsomorphism

/-!
Graph bimodules turn base change for split squares into a comparison between a marked trace and a
derived coend.
-/

/-! Over P ⊗ A-op, representable in P at a family r indexed by A. Scalar extension along P
changes r by applying the same functor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.TraceFormula
open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule

variable {A P Q T : DG.DGCat}

section
variable {F G : P ⟶ Q}

def adjust (M : DGModule Q) {x y : Q.Obj} (e : x = y) : M.C x ⟶ M.C y :=
  eqToHom (congrArg M.C e)

lemma swap_app (e : F = G) (M : DGModule Q) (x : P.Obj) :
    (show M.C (F.obj x) ⟶ M.C (G.obj x) from (restrictCast e M).app x) =
    adjust M (obj_congr e x) := by
  subst G; rfl

end

def graphModule (r : A ⟶ P) : DGModule (P ⊗ opp.obj A) :=
  restrict (𝟙 P ⊗ₘ opp.map r) (TotalKernel.diagonal P)

open Grassmann
variable (r : A ⟶ P)

lemma graphModule_act {p p' : P.Obj} {a a' : A.Obj}
    (x : GrassmannHom P p p') (y : GrassmannHom A a' a)
    (k : GrassmannHom P (r.obj a) p) :
    act (graphModule r) (tensorHom x (op y)) k = x ⋄ₛ k ⋄ₛ via r y := by
  unfold graphModule
  point_spine_rw [act_restrict, via_tensorHom, via_id, via_opp_op, TotalKernel.act_diagonal, unop_op]

lemma act_col (a : A.Obj) {p p'} (x : GrassmannHom P p p') (k : GrassmannHom P (r.obj a) p) :
    act ((graphModule r).column a) x k = x ⋄ₛ k := by
  rw [act_column, ← op_ident]
  refine (graphModule_act r x (ident A a) k).trans ?_
  rw [via_ident, mul_ident]

def graphModuleColumn (a : A.Obj) : corep (r.obj a) ≅ (graphModule r).column a :=
  assembleIso (corep (r.obj a)) ((graphModule r).column a)
    (fun p => CategoryTheory.Iso.refl (P.homComplex (r.obj a) p)) (fun x k =>
        (Grassmann.map_id _).trans (((act_col r a x k).symm).trans
          (congrArg (act ((graphModule r).column a) x) (Grassmann.map_id _).symm)))

variable (f : P ⟶ Q)

def graphMap :
    graphModule r ⟶ restrict (f ▷ opp.obj A) (graphModule (r ≫ f)) :=
  assemble (fun p => f.map (r.obj p.2) p.1) (by
    rintro ⟨p, a⟩ ⟨p', a'⟩ z k
    change via f (act (graphModule r) z k) =
      act (restrict (f ▷ opp.obj A) (graphModule (r ≫ f))) z (via f k)
    revert z
    refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro x y
    obtain ⟨y, rfl⟩ := op_bijective.2 y
    point_spine_rw [graphModule_act, act_restrict, via_whiskerRight, via_comp, via_mul])

def mapColumn (a : (opp.obj A).Obj) :
    (graphModule r).column a ⟶ restrict f ((graphModule (r ≫ f)).column a) :=
  (pull (alongA P a)).map (graphMap r f) ≫
    restrictCast (BeckChevalley.column f a).sq.w (graphModule (r ≫ f))

lemma mapColumn_y (a : (opp.obj A).Obj) :
    (graphModuleColumn r a).hom ≫ mapColumn r f a =
    corepMapOver f (r.obj a) ≫ (pull f).map (graphModuleColumn (r ≫ f) a).hom := by
  refine DGModule.hom_ext ?_
  intro p m
  change (restrictCast (BeckChevalley.column f a).sq.w (graphModule (r ≫ f))).app p
    (f.map _ _ m) = f.map (r.obj a) p m
  have e : (restrictCast (BeckChevalley.column f a).sq.w (graphModule (r ≫ f))).app p =
      (𝟙 (Q.homComplex (f.obj (r.obj a)) (f.obj p))) :=
    swap_app _ _ _
  exact congrArg (fun k : Q.homComplex (f.obj (r.obj a)) (f.obj p) ⟶ _ => k (f.map _ _ m)) e

lemma graphMap_universal :
    UniversalArrow (derivedRestrict (f ▷ opp.obj A)) (ho (graphMap r f)) := by
  refine BeckChevalley.detects (fun a => BeckChevalley.column f (C := opp.obj A) a) ?_ ?_
  · intro M N k t
    refine (iso_ev_iff k).mpr (fun p => ?_)
    exact (iso_res_iff _ k).mp (t p.2) p.1
  · intro a
    rw [square_ho]
    change UniversalArrow (derivedRestrict f) (ho (mapColumn r f a))
    rw [← universalArrow_pre_weakEq (WeakEq.iso (graphModuleColumn r a).hom), mapColumn_y]
    rw [ho_comp, ← derivedRestrict_ho]
    have := (WeakEq.iso (graphModuleColumn (r ≫ f) a).hom).isIso
    exact (universalArrow_corep f (r.obj a)).post _

def opGraphModule : DGModule (opp.obj (P ⊗ opp.obj A)) :=
  restrict (OplaxMonoidal.δ opp P (opp.obj A))
    (graphModule (opp.map r))

lemma opGraphModule_act {p p' : P.Obj} {a a' : A.Obj}
    (x : GrassmannHom P p p') (y : GrassmannHom A a' a)
    (k : GrassmannHom P p' (r.obj a')) :
    act (opGraphModule r) (op (tensorHom x (op y))) k =
      via r y ⋄ₛ k ⋄ₛ x := by
  change act (opGraphModule r) (op (tensorHom x (op y))) (op k) = op (via r y ⋄ₛ k ⋄ₛ x)
  unfold opGraphModule
  point_spine_rw [act_restrict, via_oppTensor_inv, graphModule_act, via_opp_op, op_mul, Grassmann.mul_assoc]

def opGraphMap : opGraphModule r ⟶ restrict (opp.map (f ▷ opp.obj A)) (opGraphModule (r ≫ f)) :=
  (pull (OplaxMonoidal.δ opp P (opp.obj A))).map (graphMap (opp.map r) (opp.map f))

lemma opGraphMap_universal :
    UniversalArrow (derivedRestrict (opp.map (f ▷ opp.obj A))) (ho (opGraphMap r f)) := by
  have b : BeckChevalley (OplaxMonoidal.δ opp P (opp.obj A))
      (opp.map (f ▷ opp.obj A))
      (opp.map f ▷ opp.obj (opp.obj A))
      (OplaxMonoidal.δ opp Q (opp.obj A)) :=
    BeckChevalley.iso_horiz ⟨rfl⟩
  have k := b.exact (graphMap_universal (opp.map r) (opp.map f))
  rw [square_ho] at k
  exact k

def leftGraph (r : A ⟶ P) (s : T ⟶ P) : DGModule (T ⊗ opp.obj A) :=
  restrict (s ▷ opp.obj A) (graphModule r)

def rightGraph (r : A ⟶ P) (s : T ⟶ P) : DGModule (opp.obj (T ⊗ opp.obj A)) :=
  restrict (opp.map (s ▷ opp.obj A)) (opGraphModule r)

variable (s : T ⟶ P) {t t' : T.Obj} {a a' : A.Obj}

lemma leftGraph_act (x : GrassmannHom T t t') (y : GrassmannHom A a' a)
    (k : GrassmannHom P (r.obj a) (s.obj t)) :
    act (leftGraph r s) (tensorHom x (op y)) k =
      via s x ⋄ₛ k ⋄ₛ via r y := by
  unfold leftGraph; point_spine_rw [act_restrict, via_whiskerRight, graphModule_act]

lemma rightGraph_act (x : GrassmannHom T t t') (y : GrassmannHom A a' a)
    (k : GrassmannHom P (s.obj t') (r.obj a')) :
    act (rightGraph r s) (op (tensorHom x (op y))) k =
      via r y ⋄ₛ k ⋄ₛ via s x := by
  unfold rightGraph; point_spine_rw [act_restrict, via_opp_op, via_whiskerRight, opGraphModule_act]

end BarGluing.TraceFormula

end

end OAI.CategoryTheory.DG

/-! This half of the problem just sees a `BeckChevalley` square with parameterized families
entering its two sides. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.TraceFormula
open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule GrassmannH

variable {A T P Q B : DG.DGCat} {S : Type*}

def markedTrace (N : DGModule (A ⊗ opp.obj A)) (a : S → A.Obj)
    (x : (i : S) → GrassmannH (N.C (a i, a i))) : MarkedComplex S :=
  ⟨DG.derivedCoend N, fun i => GrassmannH.map (derivedCoend.leg N (a i)) (x i)⟩

lemma zip_leg (N : DGModule (A ⊗ opp.obj A)) (a : A.Obj) (x : GrassmannH (N.C (a, a))) :
    arrow (balancedTensor.revDiagIso N).inv (arrow (coend.leg N a) x) =
      coendClass (revDiag A) N (a, a) (ident A a) x := by
  apply (((represents_rep x).map (coend.leg N a)).map (balancedTensor.revDiagIso N).inv).unique
  change Represents (Grassmann.map _ (Grassmann.coendι N a (rep x))) _
  rw [balancedTensor.revDiag_close]
  exact coendClass_class (represents_one (Morita.IndexedCategory.ofCategory A) a) (represents_rep x)

lemma leg_augment (N : DGModule (A ⊗ opp.obj A)) (a : A.Obj) (x : GrassmannH (N.C (a, a))) :
    GrassmannH.map (derivedCoend.leg N a) x =
      arrow (coend.leg (resolveRight N) a) (liftMark N (a, a) x) := by
  exact (congrArg (GrassmannH.map (derivedCoend.leg N a)) (mapH_liftMark N (a, a) x).symm).trans
    (Grassmann.ext fun _ => derivedCoend.leg_aug N a _)

lemma markedTrace_equiv_revDiag (N : DGModule (A ⊗ opp.obj A)) (a : S → A.Obj)
    (x : (i : S) → GrassmannH (N.C (a i, a i))) :
    MarkedEquiv (markedTrace N a x)
      (BarGluing.derivedCoend (M := revDiag A) (N := N) fun i =>
        ⟨(a i, a i), ident A (a i), x i⟩) :=
  MarkedEquiv.arrow (balancedTensor.revDiagIso (resolveRight N)).inv (WeakEq.iso _) fun i =>
    (congrArg _ (leg_augment N (a i) (x i))).trans (zip_leg _ _ _)

section

variable {f : T ⟶ B} {g : T ⟶ P} {h : P ⟶ B} (e : f = g ≫ h) (M : DGModule B)

def split : restrict f M ⟶ restrict g (restrict h M) := restrictCast e M

lemma weakEq_split : WeakEq (split e M) := DiagonalInsertion.weakEq_swap e M

lemma mapH_split (x) (m) :
    BarGluing.mapH (split e M) x m = DiagonalInsertion.castClass M (obj_congr e x).symm m :=
  DiagonalInsertion.mapH_swap e M x m

end

lemma markedTrace_equiv_opGraphModule_id (N : DGModule (A ⊗ opp.obj A)) (a : S → A.Obj)
    (x : (i : S) → GrassmannH (N.C (a i, a i))) :
    MarkedEquiv (markedTrace N a x)
      (BarGluing.derivedCoend (M := opGraphModule (𝟙 A)) (N := N) fun i =>
        ⟨(a i,a i), ident A (a i), x i⟩) := by
  let eq : OplaxMonoidal.δ opp A (opp.obj A) =
      OplaxMonoidal.δ opp A (opp.obj A) ≫ (𝟙 _ ⊗ₘ opp.map (opp.map (𝟙 A))) := by simp
  let k : revDiag A ⟶ opGraphModule (𝟙 A) :=
    split eq (TotalKernel.diagonal (opp.obj A))
  exact (markedTrace_equiv_revDiag N a x).trans (derivedCoend.weakEq_step _ k (𝟙 N)
    (weakEq_split eq (TotalKernel.diagonal (opp.obj A))) (WeakEq.id N) _ (fun i =>
      congrArg₂ (CoendTerm.mk (M := opGraphModule (𝟙 A)) (N := N) (a i, a i))
        (mapH_split eq (TotalKernel.diagonal (opp.obj A)) (a i, a i) (ident A (a i)))
        (BarGluing.mapH_id (M := N) (x i))))

def tensorIdRight {a : A.Obj} {p q : Q.Obj} (g : GrassmannHomH Q p q) :
    GrassmannHomH (Q ⊗ opp.obj A) (p, a) (q, a) :=
  pair g (ident A a)

lemma leftGraph_grassmann (r : A ⟶ B) (v : Q ⟶ B)
    {a : A.Obj} {p q : Q.Obj} (g : GrassmannHom Q p q)
    (k : GrassmannHom B (r.obj a) (v.obj p)) :
    Grassmann.act (leftGraph r v) (Grassmann.tensorHom g (Grassmann.op (Grassmann.ident A a))) k =
    Grassmann.mul (Grassmann.via v g) k := by
    refine (leftGraph_act r v g (Grassmann.ident A a) k).trans ?_
    rw [Grassmann.via_ident, Grassmann.mul_ident k]

lemma leftGraph_tensorIdRight (r : A ⟶ B) (v : Q ⟶ B)
    {a : A.Obj} {p q : Q.Obj} (g : GrassmannHomH Q p q)
    (k : GrassmannHomH B (r.obj a) (v.obj p)) :
    actH (leftGraph r v) (tensorIdRight (a := a) g) k =
      via v g ⋄ₕ k := by
  have l :
      Represents (Grassmann.tensorHom (rep g) (Grassmann.op (Grassmann.ident A a)))
        (tensorIdRight (a := a) g) :=
    (represents_rep g).pair (represents_one (Morita.IndexedCategory.ofCategory A) a)
  apply (actH_class (N := leftGraph r v) l (represents_rep k)).unique
  rw [leftGraph_grassmann r v (rep g) (rep k)]
  exact Represents.mul (A := Morita.IndexedCategory.ofCategory B) ((represents_rep g).via v)
    (represents_rep k)

lemma opGraphModule_tensorIdRight (r : A ⟶ Q)
    {a : A.Obj} {p : Q.Obj} (g : GrassmannHomH Q p (r.obj a)) :
    actH (A := opp.obj (Q ⊗ opp.obj A)) (a := (r.obj a, a)) (b := (p, a))
      (opGraphModule r) (tensorIdRight (a := a) g) (ident Q _) = g := by
  have l :
      Represents (Grassmann.op (Grassmann.tensorHom (rep g) (Grassmann.op (Grassmann.ident A a))))
        (tensorIdRight (a := a) g) :=
    (represents_rep g).pair (represents_one (Morita.IndexedCategory.ofCategory A) a)
  apply (actH_class (A := opp.obj (Q ⊗ opp.obj A)) (a := (r.obj a, a)) (b := (p, a))
    (N := opGraphModule r) l (represents_one (Morita.IndexedCategory.ofCategory Q) (r.obj a))).unique
  erw [opGraphModule_act r, Grassmann.via_ident, Grassmann.ident_mul, Grassmann.ident_mul]
  exact represents_rep g

section

variable {f : T ⟶ B} {g : T ⟶ P} {h : P ⟶ Q} {k : Q ⟶ B}
  (e : f = g ≫ h ≫ k) (M : DGModule B)

def restrictTriple : restrict f M ⟶ restrict g (restrict h (restrict k M)) := restrictCast e M

lemma weakEq_restrictTriple : WeakEq (restrictTriple e M) := DiagonalInsertion.weakEq_swap e M

lemma mapH_restrictTriple (x) (m) :
    BarGluing.mapH (restrictTriple e M) x m = DiagonalInsertion.castClass M
      (obj_congr e x).symm m :=
  DiagonalInsertion.mapH_swap e M x m

end

section
variable (y : A ⟶ Q) (r : A ⟶ B) (v : Q ⟶ B)

abbrev coefficients : DGModule (A ⊗ opp.obj A) :=
  restrict ((y ≫ v) ⊗ₘ opp.map r) (TotalKernel.diagonal B)

lemma markedTrace_equiv_opGraphModule
    (a : S → A.Obj) (x : (i : S) → GrassmannH ((coefficients y r v).C (a i, a i))) :
    MarkedEquiv (markedTrace (coefficients y r v) a x)
      (BarGluing.derivedCoend (M := opGraphModule y) (N := leftGraph r v) fun i =>
        ⟨(y.obj (a i),a i), ident Q (y.obj (a i)), x i⟩) := by
  have eq : (y ≫ v) ⊗ₘ opp.map r =
      (y ▷ opp.obj A) ≫ (v ▷ opp.obj A) ≫ (𝟙 _ ⊗ₘ opp.map r) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        id_comp, id_comp, comp_id]
  let F := y ▷ opp.obj A
  let f : opGraphModule (𝟙 A) ⟶ restrict (opp.map F) (opGraphModule y) := opGraphMap (𝟙 A) y
  let g : coefficients y r v ⟶ restrict F (leftGraph r v) :=
    restrictTriple eq (TotalKernel.diagonal B)
  refine (markedTrace_equiv_opGraphModule_id (coefficients y r v) a x).trans
    (derivedCoend.negative _ f g
    (opGraphMap_universal (𝟙 A) y) (weakEq_restrictTriple eq (TotalKernel.diagonal B)) _ ?_)
  intro i
  have s : BarGluing.mapH f (a i, a i) (ident A (a i)) = ident Q (y.obj (a i)) :=
    via_ident y (a i)
  have t : BarGluing.mapH g (a i, a i) (x i) = x i :=
    mapH_restrictTriple eq (TotalKernel.diagonal B) (a i, a i) (x i)
  exact congrArg₂ (CoendTerm.mk (M := opGraphModule y) (N := leftGraph r v)
    (y.obj (a i), a i)) s t

end

variable {s : T ⟶ P} {t : T ⟶ Q} {u : P ⟶ B} {v : Q ⟶ B}
  (b : BeckChevalley s t u v) (x : A ⟶ P) (y : A ⟶ Q)

def graphBaseChange :
    leftGraph x s ⟶ restrict (t ▷ opp.obj A) (leftGraph (x ≫ u) v) :=
  (pull (s ▷ opp.obj A)).map (graphMap x u) ≫
    restrictCast (b.whiskerRight (opp.obj A)).sq.w (graphModule (x ≫ u))

lemma graphBaseChange_exact :
    UniversalArrow (derivedRestrict (t ▷ opp.obj A)) (ho (graphBaseChange b x)) := by
  have w := (b.whiskerRight (opp.obj A)).exact (graphMap_universal x u)
  rw [square_ho] at w
  exact w

lemma castHom (f : P ⟶ B) {p : P.Obj} {z : B.Obj} {a : A.Obj}
    (e : f.obj p = z) (k : GrassmannHomH P (x.obj a) p) :
    DiagonalInsertion.castClass (graphModule (x ≫ f)) (show (z, a) =
        (f.obj p, a) from Prod.ext e.symm rfl)
      (via f k) = mapHomAt f rfl e k := by
  subst z
  rfl

lemma mapH_graphBaseChange (d : T.Obj) (a : A.Obj) (k : GrassmannHomH P (x.obj a) (s.obj d)) :
    BarGluing.mapH (graphBaseChange b x) (d, a) k = mapHomAt u rfl (obj_congr b.sq.w d) k := by
  unfold graphBaseChange
  rw [BarGluing.mapH_comp]
  exact
    (DiagonalInsertion.mapH_swap (b.whiskerRight (opp.obj A)).sq.w (graphModule (x ≫ u)) (d, a)
      (via u k)).trans (castHom x u (obj_congr b.sq.w d) k)

abbrev GraphTerm (x : A ⟶ P) (y : A ⟶ Q) (s : T ⟶ P) (t : T ⟶ Q) :=
  CoendTerm (rightGraph y t) (leftGraph x s)

variable {x y}

def composeClass (p : GraphTerm x y s t) : GrassmannHomH B
    (u.obj (x.obj p.center.2)) (v.obj (y.obj p.center.2)) :=
  composeOver u v (show u.obj (s.obj p.center.1) = v.obj (t.obj p.center.1)
    from obj_congr b.sq.w p.center.1) p.leftClass p.rightClass

theorem composeClass_markedEquiv (w : S → GraphTerm x y s t) :
    MarkedEquiv (BarGluing.derivedCoend w)
      (markedTrace (coefficients y (x ≫ u) v) (fun i => (w i).center.2)
          (fun i => composeClass b (w i))) := by
  let mid : S → CoendTerm (opGraphModule y) (leftGraph (x ≫ u) v) :=
    fun i => (w i).over (𝟙 (rightGraph y t)) (graphBaseChange b x)
  refine (derivedCoend.positive w (P := opGraphModule y) (𝟙 (rightGraph y t)) (graphBaseChange b x)
    (WeakEq.id _) (graphBaseChange_exact b x) mid (fun _ => rfl)).trans
    (MarkedEquiv.trans ?_ (markedTrace_equiv_opGraphModule y (x ≫ u) v _ _).symm)
  refine derivedCoend.balance _ _ ?_
  intro i
  let p := w i
  let a : A.Obj := p.center.2
  let q := t.obj p.center.1
  let g : GrassmannHomH Q q (y.obj a) := p.rightClass
  let h : GrassmannHomH B (u.obj (x.obj a)) (v.obj q) :=
    mapHomAt u rfl (obj_congr b.sq.w p.center.1) p.leftClass
  refine ⟨(q, a), (y.obj a, a), tensorIdRight (a := a) g, ident Q _, h, ?_, ?_⟩
  · exact congrArg₂ (CoendTerm.mk (M := opGraphModule y) (N := leftGraph (x ≫ u) v) (q, a))
      ((BarGluing.mapH_id (M := rightGraph y t) p.rightClass).trans (opGraphModule_tensorIdRight y g).symm)
      (mapH_graphBaseChange b x p.center.1 a p.leftClass)
  · exact congrArg (CoendTerm.mk (M := opGraphModule y) (N := leftGraph (x ≫ u) v) (y.obj a, a) _)
      (leftGraph_tensorIdRight (x ≫ u) v g h).symm

end BarGluing.TraceFormula

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.TraceFormula

open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule

structure SplitSquare (A T D P X : DG.DGCat) where
  fork : T ⟶ A ⊗ D
  step : T ⟶ P
  insertPoint : A ⟶ P
  split : P ⟶ A ⊗ X
  entry : D ⟶ X
  point : X.Obj
  seam : step ≫ split = fork ≫ (A ◁ entry)
  slot : insertPoint ≫ split = Grassmann.alongA A point

variable {A T D P X : DG.DGCat}

def rotateFactors (A D : DG.DGCat) : (A ⊗ D) ⊗ opp.obj A ⟶ envelopingCat A ⊗ D :=
  (β_ _ _).hom ≫ (α_ _ _ _).inv

def splitter (F : T ⟶ A ⊗ D) : T ⊗ opp.obj A ⟶ envelopingCat A ⊗ D :=
  (F ▷ opp.obj A) ≫ rotateFactors A D

def insertion (F G : T ⟶ A ⊗ D) : DiagonalInsertion A D (T ⊗ opp.obj A) :=
  ⟨splitter F, splitter G⟩

namespace SplitSquare

variable (h : SplitSquare A T D P X)

/-- Span modules. -/
def leftRepresentable := restrict h.entry (DGModule.corep h.point)

def rightRepresentable := (graph h.entry).row h.point

def splitLeft :=
  restrict (splitter h.fork) ((DiagonalInsertion.diagonal A).externalTensor h.leftRepresentable)

def splitRight :=
  restrict (opp.map (splitter h.fork) ≫ OplaxMonoidal.δ opp _ _)
    ((DiagonalInsertion.opDiagonal A).externalTensor h.rightRepresentable)

abbrev tensorEntryObj (s : (A ⊗ D).Obj) := (A ◁ h.entry).obj s

open Grassmann

variable {a a' : A.Obj}

lemma via_rotateFactors {b b' : A.Obj} {d d' : D.Obj}
    (x : GrassmannHom (opp.obj A) a a') (y : GrassmannHom A b b') (z : GrassmannHom D d d') :
    via (rotateFactors A D) (tensorHom (tensorHom y z) x) =
      tensorHom (tensorHom x y) z := by
  unfold rotateFactors
  point_spine_rw [via_comp, via_braiding, via_associator_inv]

lemma leftRepresentable_action {s t : (A ⊗ D).Obj} (p : GrassmannHom (A ⊗ D) s t)
    (q : GrassmannHom A a' a) (k : GrassmannHom (A ⊗ X) (a, h.point) (h.tensorEntryObj s)) :
    act ((DiagonalInsertion.diagonal A).externalTensor h.leftRepresentable)
      (via (rotateFactors A D) (tensorHom p (op q))) k =
      via (A ◁ h.entry) p ⋄ₛ k ⋄ₛ via (alongA A h.point) q := by
  obtain ⟨b, d⟩ := s
  obtain ⟨b', d'⟩ := t
  revert p
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro y z
  revert k
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro r f
  erw [via_rotateFactors]
  refine (act_externalPair (M := DiagonalInsertion.diagonal A) (N := h.leftRepresentable)
    (tensorHom (op q) y) z r f).trans ?_
  rw [DiagonalInsertion.act_diagonal]
  unfold leftRepresentable
  point_spine_rw [act_restrict, act_y, via_whiskerLeft, via_alongA, mul_tensorHom, mul_ident]

lemma rightRepresentable_action {s t : (A ⊗ D).Obj} (p : GrassmannHom (A ⊗ D) s t)
    (q : GrassmannHom A a' a) (k : GrassmannHom (A ⊗ X) (h.tensorEntryObj t) (a', h.point)) :
    act ((DiagonalInsertion.opDiagonal A).externalTensor h.rightRepresentable)
      (via (OplaxMonoidal.δ opp _ _) (op (via (rotateFactors A D) (tensorHom p (op q))))) k =
      via (alongA A h.point) q ⋄ₛ k ⋄ₛ via (A ◁ h.entry) p := by
  obtain ⟨b, d⟩ := s
  obtain ⟨b', d'⟩ := t
  revert p
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro y z
  revert k
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro r f
  rewrite [via_rotateFactors, via_oppTensor_inv]
  refine (act_externalPair (M := DiagonalInsertion.opDiagonal A) (N := h.rightRepresentable)
    (op (tensorHom (op q) y)) (op z) r f).trans ?_
  rw [DiagonalInsertion.act_opDiagonal]
  unfold rightRepresentable
  point_spine_rw [graph_row, via_whiskerLeft, via_alongA, mul_tensorHom, ident_mul]

def extendEntry := h.fork ≫ (A ◁ h.entry)

def tensorPoint := alongA A h.point

lemma act_splitLeft {s t : T.Obj} (x : GrassmannHom T s t)
    (q : GrassmannHom A a' a)
    (k : GrassmannHom (A ⊗ X) (h.tensorPoint.obj a) (h.extendEntry.obj s)) :
    act h.splitLeft (tensorHom x (op q)) k =
      via h.extendEntry x ⋄ₛ k ⋄ₛ via h.tensorPoint q := by
  unfold splitLeft splitter extendEntry tensorPoint
  rewrite [act_restrict, via_comp, via_whiskerRight]
  refine (leftRepresentable_action h (via h.fork x) q k).trans ?_
  rewrite [via_comp h.fork]; rfl

lemma act_splitRight {s t : T.Obj} (x : GrassmannHom T s t)
    (q : GrassmannHom A a' a)
    (k : GrassmannHom (A ⊗ X) (h.extendEntry.obj t) (h.tensorPoint.obj a')) :
    act h.splitRight (op (tensorHom x (op q))) k =
      via h.tensorPoint q ⋄ₛ k ⋄ₛ via h.extendEntry x := by
  have vp : via (opp.map (splitter h.fork)) (op (tensorHom x (op q))) =
      op (via (rotateFactors A D) (tensorHom (via h.fork x) (op q))) := by
    unfold splitter
    point_spine_rw [via_opp_op, via_comp, via_whiskerRight]
  unfold splitRight extendEntry tensorPoint
  rewrite [act_restrict, via_comp, vp]
  refine (rightRepresentable_action h (via h.fork x) q k).trans ?_
  rewrite [via_comp h.fork]; rfl

lemma map_triple_comp {P X Y B : DG.DGCat}
    {s : X ⟶ P} {t : Y ⟶ P} {f : P ⟶ B}
    {r : X ⟶ B} {u : Y ⟶ B}
    (e : s ≫ f = r) (w : t ≫ f = u)
    {x x' : X.Obj} {y y' : Y.Obj}
    (g : GrassmannHom X x' x) (k : GrassmannHom P (s.obj x) (t.obj y))
    (j : GrassmannHom Y y y') :
    Grassmann.map (DGCat.on f (obj_congr e x') (obj_congr w y')) (via t j ⋄ₛ k ⋄ₛ via s g) =
      via u j ⋄ₛ Grassmann.map (DGCat.on f (obj_congr e x) (obj_congr w y)) k ⋄ₛ via r g := by
  subst r u
  change via f _ = _
  point_spine_rw [via_mul, via_comp]

def leftComponent (s : T.Obj) (a : A.Obj) :
    P.homComplex (h.insertPoint.obj a) (h.step.obj s) ⟶
    (A ⊗ X).homComplex (h.tensorPoint.obj a) (h.extendEntry.obj s) :=
  DGCat.on h.split (obj_congr h.slot a) (obj_congr h.seam s)

def rightComponent (s : T.Obj) (a : A.Obj) :
    P.homComplex (h.step.obj s) (h.insertPoint.obj a) ⟶
    (A ⊗ X).homComplex (h.extendEntry.obj s) (h.tensorPoint.obj a) :=
  DGCat.on h.split (obj_congr h.seam s) (obj_congr h.slot a)

def leftComparison : leftGraph h.insertPoint h.step ⟶ h.splitLeft :=
  assemble (fun p => h.leftComponent p.1 p.2) (by
    rintro ⟨s, a⟩ ⟨t, a'⟩ z k
    revert z
    refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro x q
    obtain ⟨q, rfl⟩ := op_bijective.2 q
    rewrite [leftGraph_act, act_splitLeft]
    exact map_triple_comp h.slot h.seam q k x)

def rightComparison : rightGraph h.insertPoint h.step ⟶ h.splitRight :=
  assemble (fun p => h.rightComponent p.1 p.2) (by
    rintro ⟨t, a'⟩ ⟨s, a⟩ z k
    obtain ⟨z, rfl⟩ := op_bijective.2 z
    revert z
    refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro x q
    obtain ⟨q, rfl⟩ := op_bijective.2 q
    rewrite [rightGraph_act, act_splitRight]
    exact map_triple_comp h.seam h.slot x k q)

lemma weakEq_on {P Q : DG.DGCat} {f : P ⟶ Q} (full : QuasiFullyFaithful f) {x y z w}
    (e : f.obj x = z) (e' : f.obj y = w) : WeakEq (DGCat.on f e e') := by
  subst z w; exact full x y

lemma weakEq_leftGraph (full : QuasiFullyFaithful h.split) : WeakEq h.leftComparison :=
  fun ⟨s, a⟩ => weakEq_on full (obj_congr h.slot a) (obj_congr h.seam s)

lemma weakEq_rightGraph (full : QuasiFullyFaithful h.split) : WeakEq h.rightComparison :=
  fun ⟨s, a⟩ => weakEq_on full (obj_congr h.seam s) (obj_congr h.slot a)

lemma mapH_leftGraph (t : T.Obj) (a : A.Obj) (w : (A ⊗ D).Obj)
    (e : h.fork.obj t = w)
    (k : GrassmannHomH P (h.insertPoint.obj a) (h.step.obj t))
    (f : GrassmannHomH (A ⊗ X) (h.tensorPoint.obj a) (h.tensorEntryObj w))
    (v : MapsHomTo h.split k f) :
    BarGluing.mapH h.leftComparison (t, a) k =
      DiagonalInsertion.castClass ((DiagonalInsertion.diagonal A).externalTensor
          h.leftRepresentable)
        (x := ((a, (h.fork.obj t).1), (h.fork.obj t).2)) (y := ((a, w.1), w.2))
        (congrArg (fun s => ((a, s.1), s.2)) e) f := by
  subst w
  obtain ⟨_, _, rfl⟩ := v
  rfl

lemma mapH_rightGraph (t : T.Obj) (a : A.Obj) (w : (A ⊗ D).Obj)
    (e : h.fork.obj t = w)
    (k : GrassmannHomH P (h.step.obj t) (h.insertPoint.obj a))
    (f : GrassmannHomH (A ⊗ X) (h.tensorEntryObj w) (h.tensorPoint.obj a))
    (v : MapsHomTo h.split k f) :
    BarGluing.mapH h.rightComparison (t, a) k =
      DiagonalInsertion.castClass ((DiagonalInsertion.opDiagonal A).externalTensor
          h.rightRepresentable)
        (x := ((a, (h.fork.obj t).1), (h.fork.obj t).2)) (y := ((a, w.1), w.2))
        (congrArg (fun s => ((a, s.1), s.2)) e) f := by
  subst w
  obtain ⟨_, _, rfl⟩ := v
  rfl

end SplitSquare

variable {Q Y : DG.DGCat} (h : SplitSquare A T D P X) (j : SplitSquare A T D Q Y)

structure CompatiblePair where
  graphTerm : GraphTerm h.insertPoint j.insertPoint h.step j.step
  span : CoendTerm j.rightRepresentable h.leftRepresentable
  sourceSplit : h.fork.obj graphTerm.center.1 = (graphTerm.center.2, span.center)
  targetSplit : j.fork.obj graphTerm.center.1 = (graphTerm.center.2, span.center)
  insertPoint_leftClass :
    MapsHomTo h.split (x := h.insertPoint.obj graphTerm.center.2) (y := h.step.obj graphTerm.center.1)
      graphTerm.leftClass
      (tensorIdLeft A graphTerm.center.2
        (B := X) (x := h.point) (y := h.entry.obj span.center) span.leftClass)
  insertPoint_rightClass :
    MapsHomTo j.split (x := j.step.obj graphTerm.center.1) (y := j.insertPoint.obj graphTerm.center.2)
      graphTerm.rightClass
      (tensorIdLeft A graphTerm.center.2
        (B := Y) (x := j.entry.obj span.center) (y := j.point) span.rightClass)

variable {h j}

def CompatiblePair.markedTerm (p : CompatiblePair h j) :
    (insertion h.fork j.fork).MarkedTerm j.rightRepresentable h.leftRepresentable where
  term := p.span
  a := p.graphTerm.center.2
  w := p.graphTerm.center
  positiveMap := congrArg (fun s => ((p.graphTerm.center.2, s.1), s.2)) p.sourceSplit
  negativeMap := congrArg (fun s => ((p.graphTerm.center.2, s.1), s.2)) p.targetSplit

lemma CompatiblePair.match_cast (p : CompatiblePair h j) :
    p.graphTerm.map j.rightComparison h.leftComparison = p.markedTerm.cast :=
  congrArg₂ (CoendTerm.mk (M := j.splitRight) (N := h.splitLeft) p.graphTerm.center)
    (j.mapH_rightGraph p.graphTerm.center.1 p.graphTerm.center.2 _ p.targetSplit _ _
        p.insertPoint_rightClass)
    (h.mapH_leftGraph p.graphTerm.center.1 p.graphTerm.center.2 _ p.sourceSplit _ _
        p.insertPoint_leftClass)

lemma match_derivedCoend {S : Type*} (p : S → CompatiblePair h j)
    (ff : QuasiFullyFaithful h.split) (fg : QuasiFullyFaithful j.split)
    (works : DiagonalInsertion.PreservesCoendOnHP S (insertion h.fork j.fork)) :
    MarkedEquiv (BarGluing.derivedCoend (fun i => (p i).span)) (BarGluing.derivedCoend
        (fun i => (p i).graphTerm)) :=
  MarkedEquiv.trans (works.preservesCoend (fun i => (p i).markedTerm))
    (derivedCoend.weakEq_step (fun i => (p i).graphTerm) j.rightComparison h.leftComparison
      (j.weakEq_rightGraph fg) (h.weakEq_leftGraph ff) _ (fun i => (p i).match_cast)).symm

end BarGluing.TraceFormula

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.TraceFormula

open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule GrassmannH

variable {A J D T : DG.DGCat}

def swapFirstTwo (A J : DG.DGCat) : A ⊗ A ⊗ J ⟶ A ⊗ A ⊗ J :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ J) ≫ (α_ _ _ _).hom

lemma splitter_decompose (s : T ⟶ A ⊗ D) :
    splitter s = (β_ _ _).hom ≫ (opp.obj A ◁ s) ≫ (α_ _ _ _).inv := by
  unfold splitter rotateFactors
  exact BraidedCategory.braiding_naturality_left_assoc ..

lemma splitter_nat {D' : DG.DGCat} (s : T ⟶ A ⊗ D) (d : D ⟶ D') :
    splitter s ≫ (𝟙 _ ⊗ₘ d) = splitter (s ≫ (A ◁ d)) := by
  rw [splitter_decompose, splitter_decompose]
  simp

lemma splitter_swapFirstTwo (s : T ⟶ A ⊗ A ⊗ J) :
    splitter s ≫ (DiagonalInsertion.canonicalInsertion A J).negativeMap =
      splitter (s ≫ swapFirstTwo A J) := by
  rw [splitter_decompose, splitter_decompose]
  change _ ≫ tensorμ _ _ _ _ = _
  unfold swapFirstTwo tensorμ
  simp

theorem insertion_preservesCoendOnHP (S : Type*) {F G : T ⟶ A ⊗ D}
    (d : D ⟶ A ⊗ J)
    (wd : WeakEq d) (wf : WeakEq F)
    (w : (F ≫ (A ◁ d)) ≫ swapFirstTwo A J = G ≫ (A ◁ d)) :
    DiagonalInsertion.PreservesCoendOnHP S (insertion F G) := by
  let e : DiagonalInsertion.Morph (insertion F G) (DiagonalInsertion.canonicalInsertion A J) :=
    { mapBase := d
      mapSource := splitter (F ≫ (A ◁ d))
      positiveMap := (splitter_nat F d).trans (Category.comp_id _).symm
      negativeMap := (splitter_nat G d).trans
        ((congrArg splitter w).symm.trans (splitter_swapFirstTwo _).symm) }
  refine e.preservesCoendOnHP wd ?_ (DiagonalInsertion.preservesCoendOnHP_canonicalInsertion ..)
  have k : WeakEq (F ≫ (A ◁ d)) := wf.comp (wd.whiskerLeft A)
  exact (k.whiskerRight _).comp
    ((WeakEq.iso (β_ (A ⊗ A ⊗ J) (opp.obj A)).hom).comp (WeakEq.iso _))

section
variable {X Y Z : DG.DGCat} {s : D ⟶ X} {t : D ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
  (w : CommSq s t u v) {x : X.Obj} {y : Y.Obj}

open Grassmann in
lemma class_join {x' : X.Obj} {q : Z.Obj} (e : u.obj x' = q)
    (m : GrassmannHomH X x x') :
    Represents
      (Grassmann.mul (Grassmann.rename (Grassmann.ident Z (u.obj x')) rfl e)
          (Grassmann.via u (rep m)))
      (mapHomAt u rfl e m) := by
  subst q
  rw [Grassmann.rename_rfl, Grassmann.ident_mul]
  exact (represents_rep m).via u

lemma coendClass_composeOver (d : D.Obj)
    (m : GrassmannHomH Y (t.obj d) y) (n : GrassmannHomH X x (s.obj d)) :
    arrow (BaseChange.collapse w x y)
        (coendClass ((graph t).row y) (restrict s (DGModule.corep x)) d m n)
      = composeOver u v (obj_congr w.w d) n m := by
  apply ((coendClass_class (M := ((graph t).row y)) (N := restrict s (DGModule.corep x))
    (a := d) (represents_rep m) (represents_rep n)).map (BaseChange.collapse w x y)).unique
  rw [BaseChange.collapse_balancedPair]
  exact Represents.mul (A := Morita.IndexedCategory.ofCategory Z) ((represents_rep m).via v)
    (class_join (u := u) (x := x) (x' := s.obj d) (q := v.obj (t.obj d)) (obj_congr w.w d) n)

end

variable {P Q B X Y Z : DG.DGCat}
  {h : SplitSquare A T D P X} {j : SplitSquare A T D Q Y}
  {u : P ⟶ B} {v : Q ⟶ B}
  {L : X ⟶ Z} {R : Y ⟶ Z}

/-- Read the span bridge for any twin mark. -/
def CompatiblePair.join (p : CompatiblePair h j) (b : BeckChevalley h.entry j.entry L R) :
    GrassmannHomH Z (L.obj h.point) (R.obj j.point) :=
  composeOver L R (obj_congr b.sq.w p.span.center) p.span.leftClass p.span.rightClass

theorem trace_equiv_of_baseChange {S : Type*} (p : S → CompatiblePair h j)
    (ff : QuasiFullyFaithful h.split) (fg : QuasiFullyFaithful j.split)
    (d : D ⟶ A ⊗ J)
    (wd : WeakEq d) (wh : WeakEq h.fork)
    (w : (h.fork ≫ (A ◁ d)) ≫ swapFirstTwo A J = j.fork ≫ (A ◁ d))
    (sun : BeckChevalley h.step j.step u v)
    (moon : BeckChevalley h.entry j.entry L R) :
    MarkedEquiv
      ⟨Z.homComplex (L.obj h.point) (R.obj j.point), fun i => (p i).join moon⟩
      (markedTrace (coefficients j.insertPoint (h.insertPoint ≫ u) v)
        (fun i => (p i).graphTerm.center.2) (fun i => composeClass sun (p i).graphTerm)) := by
  refine MarkedEquiv.trans ?_
    ((match_derivedCoend p ff fg (insertion_preservesCoendOnHP S d wd wh w)).trans
      (composeClass_markedEquiv sun (fun i => (p i).graphTerm)))
  exact MarkedEquiv.symm (derivedCoend.sound _ _
    (BaseChange.collapse moon.sq h.point j.point) (moon.isDerivedTensor h.point j.point)
    (fun i => coendClass_composeOver moon.sq
      (x := h.point) (y := j.point) (p i).span.center (p i).span.rightClass (p i).span.leftClass))

end BarGluing.TraceFormula

end

end OAI.CategoryTheory.DG
