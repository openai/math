import OAI.CategoryTheory.DG.BarGluing.CoendFubini

/-!
Inserting diagonal bimodules into a coend preserves its value on homotopically projective inputs by
Fubini and Yoneda.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing
open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule

abbrev envelopingCat (A : DG.DGCat) := opp.obj A ⊗ A

structure DiagonalInsertion (A D W : DG.DGCat) where
  positiveMap : W ⟶ envelopingCat A ⊗ D
  negativeMap : W ⟶ envelopingCat A ⊗ D

namespace DiagonalInsertion

variable {A J D W : DG.DGCat} (H : DiagonalInsertion A D W)

def diagonal (A : DG.DGCat) : DGModule (envelopingCat A) :=
  restrict (β_ _ _).hom (TotalKernel.diagonal A)

def opDiagonal (A : DG.DGCat) : DGModule (opp.obj (envelopingCat A)) :=
  restrict (opp.map (β_ _ _).hom) (revDiag A)

section
open Grassmann

variable {a a' b b' : A.Obj}

lemma act_diagonal (x : GrassmannHom A a' a) (y : GrassmannHom A b b') (k : GrassmannHom A a b) :
    act (diagonal A) (tensorHom (op x) y) k = y ⋄ₛ k ⋄ₛ x := by
  unfold diagonal
  rw [act_restrict, via_braiding, TotalKernel.act_diagonal, unop_op]

lemma act_opDiagonal (x : GrassmannHom A a' a) (y : GrassmannHom A b b')
    (k : GrassmannHom A b' a') :
    act (opDiagonal A) (op (tensorHom (op x) y)) k = x ⋄ₛ k ⋄ₛ y := by
  unfold opDiagonal
  erw [act_restrict, via_opp_op, via_braiding]
  exact act_revDiag y x k

end

def opNegative : opp.obj W ⟶ opp.obj (envelopingCat A) ⊗ opp.obj D :=
  opp.map H.negativeMap ≫ OplaxMonoidal.δ opp _ _

def leftModule (N : DGModule D) : DGModule W :=
  restrict H.positiveMap ((diagonal A).externalTensor N)

def rightModule (M : DGModule (opp.obj D)) : DGModule (opp.obj W) :=
  restrict H.opNegative ((opDiagonal A).externalTensor M)

structure MarkedTerm (M : DGModule (opp.obj D)) (N : DGModule D) where
  term : CoendTerm M N
  a : A.Obj
  w : W.Obj
  positiveMap : H.positiveMap.obj w = ((a, a), term.center)
  negativeMap : H.negativeMap.obj w = ((a, a), term.center)

def castClass {C : DG.DGCat} (L : DGModule C) {x y : C.Obj} (e : x = y) :
    GrassmannH (L.C y) → GrassmannH (L.C x) := e ▸ id

variable {H} {M : DGModule (opp.obj D)} {N : DGModule D}

def MarkedTerm.cast (u : H.MarkedTerm M N) : CoendTerm (H.rightModule M) (H.leftModule N) where
  center := u.w
  rightClass := castClass ((opDiagonal A).externalTensor M)
    (x := H.opNegative.obj u.w) u.negativeMap
    (GrassmannH.pair (GrassmannH.ident A u.a) u.term.rightClass)
  leftClass := castClass ((diagonal A).externalTensor N) u.positiveMap
    (GrassmannH.pair (GrassmannH.ident A u.a) u.term.leftClass)

def PreservesCoend {S : Type*} (u : S → H.MarkedTerm M N) : Prop :=
  MarkedEquiv (derivedCoend (fun s => (u s).term)) (derivedCoend (fun s => (u s).cast))

/-! ## Invariance -/

section shuttle
variable {C C' : DG.DGCat}

lemma castClass_mul (L : DGModule C) {x y z : C.Obj} (e : x = y) (f : y = z) (m) :
    castClass L e (castClass L f m) = castClass L (e.trans f) m := by
  subst y z; rfl

lemma mapH_castClass {F : C ⟶ C'} {L : DGModule C} {R : DGModule C'}
    (f : L ⟶ restrict F R) {x y} (e : x = y) (m) :
    BarGluing.mapH f x (castClass L e m) =
    castClass R (congrArg F.obj e) (BarGluing.mapH f y m) := by
  subst y; rfl

lemma mapH_swap {F G : C ⟶ C'} (e : F = G) (R : DGModule C') (x) (m) :
    BarGluing.mapH (restrictCast e R) x m = castClass R (obj_congr e x).symm m := by
  subst G
  exact BarGluing.mapH_id _

lemma weakEq_swap {F G : C ⟶ C'} (e : F = G) (R : DGModule C') : WeakEq (restrictCast e R) := by
  subst G
  exact WeakEq.id _

variable {D' W' : DG.DGCat} {s : W ⟶ C ⊗ D} {t : W' ⟶ C ⊗ D'}
  {j : W ⟶ W'} {i : D ⟶ D'}
  (c : s ≫ (𝟙 C ⊗ₘ i) = j ≫ t) (K : DGModule C) {N' : DGModule D'}
  (f : N ⟶ restrict i N')

def restrictTensorMap :
    restrict s (K.externalTensor N) ⟶ restrict j (restrict t (K.externalTensor N')) :=
  (pull s).map (externalMapOver (f := 𝟙 C) (P := K) (𝟙 K) f) ≫ restrictCast c (K.externalTensor N')

lemma weakEq_restrictTensorMap (w : WeakEq f) : WeakEq (restrictTensorMap c K f) := by
  unfold restrictTensorMap
  refine WeakEq.comp ?_ (weakEq_swap c (K.externalTensor N'))
  intro x
  exact Tensor.quasi _ _ (WeakEq.id (K.C (s.obj x).1)) (w _)

lemma mapH_restrictTensorMap (x) {a : C.Obj} {d : D.Obj} (e : s.obj x = (a, d))
    (e' : t.obj (j.obj x) = (a, i.obj d))
    (k : GrassmannH (K.C a)) (n : GrassmannH (N.C d)) :
    BarGluing.mapH (restrictTensorMap c K f) x (castClass (K.externalTensor N) e
        (GrassmannH.pair k n)) =
      castClass (K.externalTensor N') e' (GrassmannH.pair k (BarGluing.mapH f d n)) := by
  let g := externalMapOver (f := 𝟙 C) (P := K) (𝟙 K) f
  have hg :
      BarGluing.mapH g (a, d) (GrassmannH.pair k n) = GrassmannH.pair k (BarGluing.mapH f d n) :=
    (GrassmannH.arrow_tensorHom (𝟙 (K.C a)) (f.app d) k n).trans
      (congrArg (GrassmannH.pair · (BarGluing.mapH f d n)) (GrassmannH.arrow_id _))
  unfold restrictTensorMap
  rw [BarGluing.mapH_comp]
  erw [mapH_swap]
  change castClass (K.externalTensor N') (obj_congr c x).symm (BarGluing.mapH g (s.obj x)
      (castClass (K.externalTensor N) e (GrassmannH.pair k n))) = _
  erw [mapH_castClass g, hg, castClass_mul]

end shuttle

variable {D' W' : DG.DGCat}

structure Morph (H : DiagonalInsertion A D W) (H' : DiagonalInsertion A D' W') where
  mapBase : D ⟶ D'
  mapSource : W ⟶ W'
  positiveMap : H.positiveMap ≫ (𝟙 _ ⊗ₘ mapBase) = mapSource ≫ H'.positiveMap
  negativeMap : H.negativeMap ≫ (𝟙 _ ⊗ₘ mapBase) = mapSource ≫ H'.negativeMap

namespace Morph

variable {H' : DiagonalInsertion A D' W'} (e : Morph H H')

lemma opNegative :
    H.opNegative ≫ (𝟙 _ ⊗ₘ opp.map e.mapBase) = opp.map e.mapSource ≫ H'.opNegative := by
  unfold DiagonalInsertion.opNegative
  rw [Category.assoc]
  rw [← opp.map_id]
  rw [OplaxMonoidal.δ_natural, ← Category.assoc, ← opp.map_comp, e.negativeMap, opp.map_comp,
      Category.assoc]

variable {M' : DGModule (opp.obj D')} {N' : DGModule D'}
  (f : M ⟶ restrict (opp.map e.mapBase) M')
  (g : N ⟶ restrict e.mapBase N')

def sendMarkedTerm (u : H.MarkedTerm M N) : H'.MarkedTerm M' N' where
  term := u.term.over f g
  a := u.a
  w := e.mapSource.obj u.w
  positiveMap := (obj_congr e.positiveMap u.w).symm.trans (congrArg (𝟙 (envelopingCat A) ⊗ₘ e.mapBase).obj u.positiveMap)
  negativeMap := (obj_congr e.negativeMap u.w).symm.trans (congrArg (𝟙 (envelopingCat A) ⊗ₘ e.mapBase).obj u.negativeMap)

def mapRight : H.rightModule M ⟶ restrict (opp.map e.mapSource) (H'.rightModule M') :=
  restrictTensorMap e.opNegative (opDiagonal A) f

def mapLeft : H.leftModule N ⟶ restrict e.mapSource (H'.leftModule N') :=
  restrictTensorMap e.positiveMap (diagonal A) g

lemma over_cast (u : H.MarkedTerm M N) :
    u.cast.over (e.mapRight f) (e.mapLeft g) = (e.sendMarkedTerm f g u).cast :=
  congr
    (congrArg (CoendTerm.mk (M := H'.rightModule M') (N := H'.leftModule N') (e.mapSource.obj u.w))
      (mapH_restrictTensorMap e.opNegative (opDiagonal A) f u.w
        (a := (u.a, u.a)) (d := u.term.center) u.negativeMap (e.sendMarkedTerm f g u).negativeMap
        (GrassmannH.ident A u.a) u.term.rightClass))
    (mapH_restrictTensorMap e.positiveMap (diagonal A) g u.w
      (a := (u.a, u.a)) (d := u.term.center) u.positiveMap (e.sendMarkedTerm f g u).positiveMap
      (GrassmannH.ident A u.a) u.term.leftClass)

lemma preservesCoend (r : MoritaEquivalence e.mapBase) (s : MoritaEquivalence e.mapSource)
    (wf : WeakEq f) (wg : WeakEq g)
    {S : Type*} (u : S → H.MarkedTerm M N) :
    PreservesCoend u ↔ PreservesCoend (fun i => e.sendMarkedTerm f g (u i)) := by
  have p := derivedCoend.transport (fun i => (u i).term) r f g wf wg
    (fun i => (e.sendMarkedTerm f g (u i)).term) (fun _ => rfl)
  have q := derivedCoend.transport (fun i => (u i).cast) s (e.mapRight f) (e.mapLeft g)
    (weakEq_restrictTensorMap e.opNegative (opDiagonal A) f wf) (weakEq_restrictTensorMap e.positiveMap (diagonal A) g wg)
    _ (fun i => e.over_cast f g (u i))
  unfold PreservesCoend
  exact ⟨fun h => p.symm.trans (h.trans q),
    fun h => p.trans (h.trans q.symm)⟩

def refl (H : DiagonalInsertion A D W) : Morph H H where
  mapBase := 𝟙 _
  mapSource := 𝟙 _
  positiveMap := by simp
  negativeMap := by simp

end Morph

def MarkedTerm.res (u : H.MarkedTerm M N) : H.MarkedTerm (resolveRight M) (resolveRight N) :=
  ⟨⟨u.term.center, liftMark M _ u.term.rightClass, liftMark N _ u.term.leftClass⟩,
   u.a, u.w, u.positiveMap, u.negativeMap⟩

private lemma markedTerm_ext {u v : H.MarkedTerm M N}
    (h : u.term = v.term) (i : u.a = v.a) (j : u.w = v.w) : u = v := by
  rcases u; rcases v; cases h; cases i; cases j; rfl

variable {S : Type*}

lemma preservesCoend_res (u : S → H.MarkedTerm M N)
    (ok : PreservesCoend (fun i => (u i).res)) : PreservesCoend u := by
  let e := Morph.refl H
  have eq : (fun i => e.sendMarkedTerm (M' := M) (N' := N)
      (augment.app M) (augment.app N) (u i).res) = u :=
    funext fun i => markedTerm_ext (congrArg₂ (CoendTerm.mk (M := M) (N := N) (u i).term.center)
      (mapH_liftMark M _ (u i).term.rightClass) (mapH_liftMark N _ (u i).term.leftClass)) rfl rfl
  rw [← eq]
  exact (e.preservesCoend _ _ (WeakEq.id D) (WeakEq.id W) (weakEq_augment M)
      (weakEq_augment N) _).mp ok

def PreservesCoendOnHP (S : Type*) (H : DiagonalInsertion A D W) : Prop :=
  ∀ ⦃M : DGModule (opp.obj D)⦄ ⦃N : DGModule D⦄,
    ProjectivelyCofibrant M → ProjectivelyCofibrant N → ∀ u : S → H.MarkedTerm M N, PreservesCoend u

lemma Morph.preservesCoendOnHP {H' : DiagonalInsertion A D' W'} (e : Morph H H')
    (r : MoritaEquivalence e.mapBase) (s : MoritaEquivalence e.mapSource)
    (works : PreservesCoendOnHP S H') : PreservesCoendOnHP S H := by
  intro M N m n u
  let op := opp.map e.mapBase
  let f : M ⟶ restrict op ((push op).obj M) := (pushPullAdj op).unit.app M
  let g : N ⟶ restrict e.mapBase ((push e.mapBase).obj N) :=
    (pushPullAdj e.mapBase).unit.app N
  apply (e.preservesCoend f g r s (m.weakEq_unit op (fun a b => r.1 b a))
      (n.weakEq_unit _ r.1) u).mpr
  exact works (m.push op) (n.push e.mapBase) _

lemma PreservesCoendOnHP.preservesCoend (works : PreservesCoendOnHP S H)
    (u : S → H.MarkedTerm M N) :
    PreservesCoend u :=
  preservesCoend_res u (works (projCof_resolve M) (projCof_resolve N) _)

end DiagonalInsertion
end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.DiagonalInsertion
open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule

def canonicalInsertion (A J : DG.DGCat) :
    DiagonalInsertion A (A ⊗ J) (envelopingCat A ⊗ (A ⊗ J)) where
  positiveMap := 𝟙 _
  negativeMap := tensorμ _ _ _ _

namespace CanonicalInsertion
open Grassmann CoendFubini

section
variable {X Y : DG.DGCat}

lemma hp_mul {M : DGModule (opp.obj (X ⊗ Y))} (m : ProjectivelyCofibrant M) :
    ProjectivelyCofibrant (restrict (LaxMonoidal.μ opp X Y) M) := by
  intro L R p t f
  let F := pull (OplaxMonoidal.δ opp X Y)
  obtain ⟨g, e⟩ := m (F.map p) (fun x => t x) (F.map f)
  exact ⟨(pull (LaxMonoidal.μ opp X Y)).map g, congrArg (pull (LaxMonoidal.μ opp X Y)).map e⟩

lemma hp_del {M : DGModule (opp.obj X ⊗ opp.obj Y)} (m : ProjectivelyCofibrant M) :
    ProjectivelyCofibrant (restrict (OplaxMonoidal.δ opp X Y) M) := by
  intro L R p t f
  let F := pull (LaxMonoidal.μ opp X Y)
  obtain ⟨g, e⟩ := m (F.map p) (fun x => t x) (F.map f)
  exact ⟨(pull (OplaxMonoidal.δ opp X Y)).map g, congrArg (pull (OplaxMonoidal.δ opp X Y)).map e⟩

end

variable {A J : DG.DGCat} (M : DGModule (opp.obj (A ⊗ J)))
  {a a' b b' c c' : A.Obj} {j j' : J.Obj}

abbrev insertedModule := (canonicalInsertion A J).rightModule M

lemma act_insertedModule
    (x : GrassmannHom A a' a) (y : GrassmannHom A b b')
    (z : GrassmannHom A c c') (r : GrassmannHom J j j')
    (h : GrassmannHom A c' a') (m : GrassmannFiber M (b', j')) :
    act (insertedModule M) (op (tensorHom (tensorHom (op x) y) (tensorHom z r))) (pair h m) =
      pair (x ⋄ₛ h ⋄ₛ z) (act M (op (tensorHom y r)) m) := by
  have e :
      via (canonicalInsertion A J).negativeMap (tensorHom (tensorHom (op x) y) (tensorHom z r)) =
      tensorHom (tensorHom (op x) z) (tensorHom y r) := by
    unfold canonicalInsertion; dsimp only
    unfold tensorμ
    point_spine_rw [via_comp, via_associator, via_whiskerLeft, via_whiskerRight, via_braiding, via_associator_inv]
  have e' : via (canonicalInsertion A J).opNegative
      (op (tensorHom (tensorHom (op x) y) (tensorHom z r))) =
      tensorHom (op (tensorHom (op x) z)) (op (tensorHom y r)) := e
  unfold insertedModule rightModule
  erw [act_restrict, e']
  have eq := act_externalPair (M := opDiagonal A) (N := M)
    (op (tensorHom (op x) z)) (op (tensorHom y r)) h m
  rw [act_opDiagonal] at eq
  exact eq

abbrev moduleRow (c : A.Obj) (j : J.Obj) := (swappedModule (insertedModule M)).row (c, j)

lemma act_moduleRow (x : GrassmannHom A a' a) (y : GrassmannHom A b b')
    (h : GrassmannHom A c a') (m : GrassmannFiber M (b', j)) :
    act (moduleRow M c j) (op (tensorHom (op x) y)) (pair h m) =
      pair (x ⋄ₛ h) (act M (op (tensorHom y (ident J j))) m) := by
  unfold moduleRow
  erw [act_row_swappedModule, ident_tensorHom]
  refine (act_insertedModule M x y (ident A c) (ident J j) h m).trans ?_
  rw [mul_ident h]

def representableTensor (c : A.Obj) (j : J.Obj) :=
  restrict (OplaxMonoidal.δ opp (opp.obj A) A)
    ((corep (A := opp.obj (opp.obj A)) c).externalTensor
      ((restrict (LaxMonoidal.μ opp _ _) M).column j))

lemma act_representableTensor (x : GrassmannHom A a' a) (z : GrassmannHom A b b')
    (h : GrassmannHom A c a') (m : GrassmannFiber M (b', j)) :
    act (representableTensor M c j) (op (tensorHom (op x) z)) (pair h m) =
      pair (x ⋄ₛ h) (act M (op (tensorHom z (ident J j))) m) := by
  unfold representableTensor
  erw [act_restrict, via_oppTensor_inv]
  have eq := act_externalPair
    (M := corep (A := opp.obj (opp.obj A)) c)
    (N := (restrict (LaxMonoidal.μ opp _ _) M).column j)
    (op (op x)) (op z) (op (op h)) m
  refine eq.trans ?_
  unfold Grassmann.externalPair
  refine congrArg₂ pair ?_ ?_
  · change _ = op (op (x ⋄ₛ h))
    rw [op_mul, op_mul]
    rfl
  · erw [act_column, act_restrict, ← op_ident, via_oppTensor, unop_op, unop_op]

lemma agree (c : A.Obj) (j : J.Obj)
    {p q : (opp.obj (envelopingCat A)).Obj} (z : GrassmannHom _ p q)
      (m : GrassmannFiber (representableTensor M c j) p) :
    act (representableTensor M c j) z m = act (moduleRow M c j) z m := by
  obtain ⟨a', b'⟩ := p
  obtain ⟨a, b⟩ := q
  obtain ⟨z, rfl⟩ := op_bijective.2 z
  revert z
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x y
  obtain ⟨x, rfl⟩ := op_bijective.2 x
  change Grassmann (A.homComplex c a' ⊗ M.C (b', j)) at m
  revert m
  refine Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  exact fun h m => (act_representableTensor M x y h m).trans (act_moduleRow M x y h m).symm

def representableTensorIso (c : A.Obj) (j : J.Obj) : representableTensor M c j ≅ moduleRow M c j :=
  assembleIso (representableTensor M c j) (moduleRow M c j)
    (fun p => CategoryTheory.Iso.refl ((representableTensor M c j).C p))
    (fun {_ _} z m => (Grassmann.map_id _).trans ((agree M c j z m).trans
      (congrArg (act (moduleRow M c j) z) (Grassmann.map_id m).symm)))

lemma hp_rows (m : ProjectivelyCofibrant M) (d : (A ⊗ J).Obj) :
    ProjectivelyCofibrant ((swappedModule (insertedModule M)).row d) :=
  ProjectivelyCofibrant.transfer (representableTensorIso M d.1 d.2)
    (hp_del (ProjectivelyCofibrant.externalTensor (projCof_corep (A := opp.obj (opp.obj A)) d.1)
        (ProjectivelyCofibrant.column (hp_mul m) d.2)))

/-! ## Evaluator at a row -/

def productAction (z : GrassmannHom A c c') (r : GrassmannHom J j j')
    (m : GrassmannFiber M (c', j')) : GrassmannFiber M (c, j) :=
  act M (op (tensorHom z r)) m

@[fun_prop] lemma evenLinear_productAction_x (m : GrassmannFiber M (c', j'))
    (r : GrassmannHom J j j') :
    EvenLinear (fun z : GrassmannHom A c c' => productAction M z r m) := by unfold productAction; point_spine_rw

@[fun_prop] lemma evenLinear_productAction_m (z : GrassmannHom A c c') (r : GrassmannHom J j j') :
    EvenLinear (productAction M z r) := evenLinear_act_right ..

lemma productAction_productAction {j'' : J.Obj}
    (z : GrassmannHom A b c) (z' : GrassmannHom A c c') (r : GrassmannHom J j j')
      (r' : GrassmannHom J j' j'')
    (m : GrassmannFiber M (c', j'')) :
    productAction M z r (productAction M z' r' m) = productAction M (z' ⋄ₛ z) (r' ⋄ₛ r) m := by
  unfold productAction
  erw [← act_mul, ← op_mul, mul_tensorHom]

lemma productAction_ident (m : GrassmannFiber M (c, j)) :
    productAction M (ident A c) (ident J j) m = m := by
  unfold productAction; rw [← ident_tensorHom, op_ident, act_ident]

lemma turn_productAction (t : Symmetry) (z : GrassmannHom A c c') (r : GrassmannHom J j j')
    (m : GrassmannFiber M (c', j')) :
    transform t (productAction M z r m) = productAction M (transform t z) (transform t r)
      (transform t m) := by
  unfold productAction; point_spine_rw [transform_act, transform_op, transform_tensorHom]

def evaluatePair (c : A.Obj) (j : J.Obj) (p : (envelopingCat A).Obj)
    (k : GrassmannHom A p.1 p.2) :
    Grassmann (A.homComplex c p.1 ⊗ M.C (p.2, j)) → GrassmannFiber M (c, j) :=
  tensorLift (fun h : GrassmannHom A c p.1 => productAction M (k ⋄ₛ h) (ident J j))
    (by point_spine_rw) (by point_spine_rw)

lemma evaluatePair_pair (k : GrassmannHom A a b) (h : GrassmannHom A c a)
    (m : GrassmannFiber M (b, j)) :
    evaluatePair M c j (a, b) k (pair h m) = productAction M (k ⋄ₛ h) (ident J j) m :=
  tensorLift_pair ..

@[fun_prop] lemma evenLinear_evaluatePair (c j p k) : EvenLinear (evaluatePair M c j p k) :=
  evenLinear_tensorLift ..

@[fun_prop] lemma evenLinear_evaluatePair_k (c j p v) :
    EvenLinear (fun k => evaluatePair M c j p k v) :=
  pair_determining.external (evaluatePair M c j p) (evenLinear_evaluatePair M c j p)
    (fun _ => by rcases p with ⟨a, b⟩; simp only [evaluatePair_pair]; point_spine_rw) v

lemma turn_evaluatePair (t c j p k) (v : GrassmannFiber (moduleRow M c j) p) :
    transform t (evaluatePair M c j p k v) = evaluatePair M c j p (transform t k) (transform t v) :=
  pair_determining.transform_ext t (evenLinear_evaluatePair M c j p k)
    (evenLinear_evaluatePair M c j p (transform t k))
    (fun _ => by
      rcases p with ⟨a, b⟩
      rw [evaluatePair_pair, transform_pair, evaluatePair_pair, turn_productAction, transform_ident, transform_mul]) v

lemma evaluatePair_balanced (c j) :
    balancedTensor.Balanced (moduleRow M c j) (diagonal A)
      (fun p v k => evaluatePair M c j p k v) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ z v k
  revert z
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x y
  obtain ⟨x, rfl⟩ := op_bijective.2 x
  change Grassmann (A.homComplex c a' ⊗ M.C (b', j)) at v
  revert v
  refine Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro h m
  have vw : act (moduleRow M c j) (op (tensorHom (op x) y)) (pair h m) =
      pair (x ⋄ₛ h) (productAction M y (ident J j) m) := act_moduleRow M x y h m
  point_spine_rw [vw, act_diagonal, evaluatePair_pair, productAction_productAction, mul_ident, Grassmann.mul_assoc]

def evaluate (c j) : balancedTensor (moduleRow M c j) (diagonal A) ⟶ M.C (c, j) :=
  balancedTensor.liftPairing _ _ (fun p v k => evaluatePair M c j p k v)
    (evenLinear_evaluatePair M c j) (evenLinear_evaluatePair_k M c j) (evaluatePair_balanced M c j)
    (fun t p v k => turn_evaluatePair M t c j p k v)

def tripleClass (h : GrassmannHom A c a) (m : GrassmannFiber M (b, j)) (k : GrassmannHom A a b) :
    Grassmann (balancedTensor (moduleRow M c j) (diagonal A)) :=
  balancedPair (moduleRow M c j) (diagonal A) (a, b) (pair h m) k

lemma evaluate_tripleClass (h : GrassmannHom A c a) (m : GrassmannFiber M (b, j))
    (k : GrassmannHom A a b) :
    Grassmann.map (evaluate M c j) (tripleClass M h m k) = productAction M (k ⋄ₛ h)
      (ident J j) m := by
  rw [tripleClass, evaluate, balancedTensor.liftPairing_balancedPair]
  exact evaluatePair_pair M k h m

lemma slide (x : GrassmannHom A a' a) (y : GrassmannHom A b b')
    (h : GrassmannHom A c a') (m : GrassmannFiber M (b', j)) (k : GrassmannHom A a b) :
    tripleClass M (x ⋄ₛ h) (productAction M y (ident J j) m) k =
      tripleClass M h m (y ⋄ₛ k ⋄ₛ x) := by
  have e := balancedPair_balance (moduleRow M c j) (diagonal A) (tensorHom (op x) y) (pair h m) k
  erw [act_moduleRow M] at e
  exact e.trans (congrArg (balancedPair _ _ _ _) (act_diagonal x y k))

lemma tripleClass_normal (h : GrassmannHom A c a) (m : GrassmannFiber M (b, j))
    (k : GrassmannHom A a b) :
    tripleClass M h m k =
      tripleClass M (ident A c) (productAction M (k ⋄ₛ h) (ident J j) m) (ident A c) := by
  have i := slide M h (ident A b) (ident A c) m k
  have e := slide M (ident A c) (k ⋄ₛ h) (ident A c) m (ident A c)
  rw [productAction_ident, mul_ident, ident_mul] at i
  rw [mul_ident, mul_ident] at e
  exact i.trans e.symm

lemma tripleClass_ext {T : Cochain} {f g : Grassmann (balancedTensor (moduleRow M c j)
        (diagonal A)) → Grassmann T}
    (sf : EvenLinear f) (sg : EvenLinear g)
    (h : ∀ {a b : A.Obj} (u : GrassmannHom A c a) (m : GrassmannFiber M (b, j))
        (k : GrassmannHom A a b),
      f (tripleClass M u m k) = g (tripleClass M u m k)) :
    ∀ v, f v = g v := by
  refine balancedPair_ext sf sg ?_
  rintro ⟨a, b⟩ v k
  change Grassmann (A.homComplex c a ⊗ M.C (b, j)) at v
  revert v
  refine Grassmann.pair_ext (sf.comp (evenLinear_balancedPair_left (moduleRow M c j) (diagonal A)
        (a, b) k)) (sg.comp (evenLinear_balancedPair_left (moduleRow M c j) (diagonal A) (a, b) k))
    ?_
  exact fun u m => h u m k

def insertIds (c j) : M.C (c, j) ⟶ balancedTensor (moduleRow M c j) (diagonal A) :=
  form (fun m => tripleClass M (ident A c) m (ident A c))
    (by unfold tripleClass; point_spine_rw)
    (by intro t m; unfold tripleClass; point_spine_rw [transform_balancedPair, transform_pair, transform_ident])

lemma insertIds_map (m : GrassmannFiber M (c, j)) :
    Grassmann.map (insertIds M c j) m = tripleClass M (ident A c) m (ident A c) :=
  map_form ..

def fiberIso (c j) : balancedTensor (moduleRow M c j) (diagonal A) ≅ M.C (c, j) where
  hom := evaluate M c j
  inv := insertIds M c j
  hom_inv_id := faithful (tripleClass_ext M (evenLinear_map _) (evenLinear_map _) (by
    intro a b h m k
    rw [Grassmann.map_comp, evaluate_tripleClass, insertIds_map, Grassmann.map_id]
    exact (tripleClass_normal M h m k).symm))
  inv_hom_id := faithful (by
    intro m; rw [Grassmann.map_comp, insertIds_map, evaluate_tripleClass, mul_ident, productAction_ident, Grassmann.map_id])

abbrev partialCoend := CoendFubini.partialCoend (insertedModule M) (diagonal A)

lemma act_partialCoend (z : GrassmannHom A c c') (r : GrassmannHom J j j')
    (h : GrassmannHom A c' a) (m : GrassmannFiber M (b, j')) (k : GrassmannHom A a b) :
    act (CanonicalInsertion.partialCoend M) (op (tensorHom z r)) (tripleClass M h m k) =
    tripleClass M (h ⋄ₛ z) (productAction M (ident A b) r m) k := by
  let K := swappedModule (insertedModule M)
  have vw : act (K.column (a, b)) (op (tensorHom z r)) (pair h m) =
      pair (h ⋄ₛ z) (productAction M (ident A b) r m) := by
    unfold K
    erw [act_column_swappedModule, ident_tensorHom, ← op_ident]
    refine (act_insertedModule M (ident A a) (ident A b) z r h m).trans ?_
    rw [ident_mul]
    rfl
  exact (act_convolve K (diagonal A) (op (tensorHom z r)) (a, b) (pair h m) k).trans
    (congrArg (fun v => balancedPair (K.row (c, j)) (diagonal A) (a, b) v k) vw)

lemma evaluate_natural (z : GrassmannHom A c c') (r : GrassmannHom J j j')
    (v : GrassmannFiber (CanonicalInsertion.partialCoend M) (c', j')) :
    Grassmann.map (evaluate M c j) (act (CanonicalInsertion.partialCoend M)
        (op (tensorHom z r)) v) =
      productAction M z r (Grassmann.map (evaluate M c' j') v) := by
  revert v
  refine tripleClass_ext M (c := c') (j := j') (by point_spine_rw) (by point_spine_rw) ?_
  intro a b h m k
  erw [act_partialCoend M]
  rw [evaluate_tripleClass, evaluate_tripleClass, productAction_productAction,
      productAction_productAction, Grassmann.mul_assoc]
  rw [ident_mul, mul_ident, ident_mul]

lemma all_natural {p q : (opp.obj (A ⊗ J)).Obj} (e : GrassmannHom _ p q)
    (v : GrassmannFiber (CanonicalInsertion.partialCoend M) p) :
    Grassmann.map (evaluate M q.1 q.2) (act (CanonicalInsertion.partialCoend M) e v) =
    act M e (Grassmann.map (evaluate M p.1 p.2) v) := by
  rcases p with ⟨c', j'⟩
  rcases q with ⟨c, j⟩
  obtain ⟨e, rfl⟩ := op_bijective.2 e
  revert e
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  exact fun z r => evaluate_natural M z r v

def yonedaIso : CanonicalInsertion.partialCoend M ≅ M :=
  assembleIso (CanonicalInsertion.partialCoend M) M (fun p => fiberIso M p.1 p.2) (all_natural M)

lemma yonedaIso_inverse (c j) (x : GrassmannH (M.C (c, j))) :
    BarGluing.mapH (yonedaIso M).inv (c, j) x =
      coendClass (moduleRow M c j) (diagonal A) (c, c)
        (GrassmannH.pair (GrassmannH.ident A c) x) (GrassmannH.ident A c) := by
  change GrassmannH.arrow (insertIds M c j) x = _
  apply ((GrassmannH.represents_rep x).map (insertIds M c j)).unique
  rw [insertIds_map]
  have h : GrassmannH.Represents (ident A c) (GrassmannH.ident A c) :=
    GrassmannH.represents_one (Morita.IndexedCategory.ofCategory A) c
  exact coendClass_class (M := moduleRow M c j) (N := diagonal A) (a := (c, c))
    (h.pair (GrassmannH.represents_rep x)) h

variable (N : DGModule (A ⊗ J))

lemma row_match (u : (canonicalInsertion A J).MarkedTerm M N) :
    ∃ (p : (envelopingCat A).Obj) (d : (A ⊗ J).Obj)
        (v : GrassmannH ((insertedModule M).C (p, d))) (k : GrassmannH ((diagonal A).C p))
        (b : GrassmannH (N.C d)),
      u.cast = ⟨(p, d), v, GrassmannH.pair k b⟩ ∧
      u.term.map (yonedaIso M).inv (𝟙 N) =
        ⟨d, coendClass ((swappedModule (insertedModule M)).row d) (diagonal A) p v k, b⟩ := by
  rcases u with ⟨⟨⟨c, j⟩, x, b⟩, a, w, r, s⟩
  change w = ((a, a), (c, j)) at r
  subst w
  have e : c = a := congrArg (fun z => z.1.2) s
  subst a
  exact ⟨(c, c), (c, j), GrassmannH.pair (GrassmannH.ident A c) x, GrassmannH.ident A c, b,
    rfl, congrArg₂ (CoendTerm.mk (M := CanonicalInsertion.partialCoend M) (N := N) (c, j))
      (yonedaIso_inverse M c j x) (BarGluing.mapH_id (M := N) b)⟩

end CanonicalInsertion

open CanonicalInsertion

theorem preservesCoendOnHP_canonicalInsertion (S : Type*) (A J : DG.DGCat) :
    PreservesCoendOnHP S (canonicalInsertion A J) := by
  intro M N m n u
  refine (derivedCoend.weakEq_step (fun i => (u i).term)
    (yonedaIso M).inv (𝟙 N) (WeakEq.iso _) (WeakEq.id N) _ (fun i => rfl)).trans ?_
  exact (CoendFubini.derivedFubini (insertedModule M) (diagonal A) N (hp_rows M m) n
    (fun i => (u i).cast) _ (fun i => row_match M N (u i))).symm

end BarGluing.DiagonalInsertion

end

end OAI.CategoryTheory.DG
