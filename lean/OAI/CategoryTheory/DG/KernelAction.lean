import OAI.CategoryTheory.DG.SegalKernel.VertexAction
import OAI.CategoryTheory.DG.Transposition

/-!
Transposition identifies the action on a kernel class with the action obtained by evaluating the
module cocone.
-/

/-! ## The cohomological action formula in linear transposition -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

/-! ## Action formula along a trail -/

section

variable {V : Type} {A : AlgebraDiagram V DG.DGCat}
  {X : ModuleDiagram A} {K L R : AlgebraRep A} {x : VertexString V} {i : (A.obj x).Obj}
  {u : (X.atVertex x.finalColor).Obj} {v : (X.atVertex x.initial).Obj}

namespace WeakZigzag

private lemma hElement_fwd (r : WeakZigzag K L) {f : L ⟶ R} (h : WeakEq f) (a : K.HElement x i) :
    (r.fwd h).transportH a = f.mapH (r.transportH a) :=
  (r.transportH_append (forward h) a).trans (transportH_forward h _)

private lemma hElement_bwd (r : WeakZigzag K L) {f : R ⟶ L} (h : WeakEq f) (a : K.HElement x i) :
    f.mapH ((r.bwd h).transportH a) = r.transportH a := by
  change f.mapH ((r.append (forward h).symm).transportH a) = _
  rw [transportH_append, ← transportH_forward h, symm_transportH]

end WeakZigzag

namespace SegalRep.LiftsZigzag

variable {D : Type 1} [Category.{1} D]
  {M : D ⥤ SegalRep K X} {N : D ⥤ SegalRep L X} {P : D ⥤ SegalRep R X} {r : WeakZigzag K L}
  (E : D) {p : V} {m : (X.atVertex p).Obj}

def send (t : LiftsZigzag r M N) (b : (M.obj E).HElement p m) : (N.obj E).HElement p m :=
  DerivedHom.mapModuleH ((t.showAtVertex p).hom.app E) b

private lemma forward {f : L ⟶ R} {h : WeakEq f}
    (t : LiftsZigzag (r.fwd h) M P) (b : (M.obj E).HElement p m) :
    t.send E b = (t.2.2.cell E).mapH (send E t.2.1 b) := by
  have z := DerivedHom.mapModuleH_comp ((showAtVertex t.2.1 p).hom.app E)
    ((t.2.2.showHere p).hom.app E) b
  exact z

private lemma backward {f : R ⟶ L} {h : WeakEq f}
    (t : LiftsZigzag (r.bwd h) M P) (b : (M.obj E).HElement p m) :
    (t.2.2.cell E).mapH (t.send E b) = send E t.2.1 b := by
  let a := (showAtVertex t.2.1 p).hom.app E
  let j := (t.2.2.showHere p).app E
  change DerivedHom.mapModuleH j.hom (DerivedHom.mapModuleH (a ≫ j.inv) b) = _
  rw [← DerivedHom.mapModuleH_comp, assoc, j.inv_hom_id, comp_id]
  rfl

lemma send_actOnH (t : LiftsZigzag r M N) (s : X.ActionInput x i u v) (a : K.HElement x i)
    (b : (M.obj E).HElement _ u) :
    t.send E ((M.obj E).actOnH s a b) =
      (N.obj E).actOnH s (r.transportH a) (t.send E b) := by
  induction r with
  | refl =>
    rw [WeakZigzag.transportH_refl]
    exact SegalRep.mapH_actOnH ((show M ≅ N from t).hom.app E) s a b
  | fwd r h ih =>
    rw [forward, forward, WeakZigzag.hElement_fwd, ih]
    exact SegalRep.DerivedMap.mapH_actOnH (t.2.2.cell E) s (r.transportH a) (send E t.2.1 b)
  | bwd r h ih =>
    have hinj : Function.Injective (ModuleRep.DerivedMap.mapH (t.2.2.cell E) (m := v)) :=
      have := t.2.2.vertexIso E x.initial
      (DerivedHom.mapModuleH_bij_of_iso ((t.2.2.cell E).atVertex x.initial)).injective
    apply hinj
    rw [backward, SegalRep.DerivedMap.mapH_actOnH, backward, WeakZigzag.hElement_bwd, ih]
    rfl

end SegalRep.LiftsZigzag

end

/-! ## Points at a derived object -/

namespace Ho

variable {A : DG.DGCat} {P Q R : Ho (DGModule A)}

abbrev grassmannCohomology (P : Ho (DGModule A)) (a : A.Obj) :=
  GrassmannH (P.obj.C a)

@[elab_without_expected_type]
def markedBimoduleAt (a : A.Obj) (f : P ⟶ Q) (x : P.grassmannCohomology a) :
    Q.grassmannCohomology a :=
  DerivedHom.mapModuleH f x

lemma markedBimoduleAt_comp (a : A.Obj) (f : P ⟶ Q) (g : Q ⟶ R) (x : P.grassmannCohomology a) :
    markedBimoduleAt a (f ≫ g) x = markedBimoduleAt a g (markedBimoduleAt a f x) :=
  DerivedHom.mapModuleH_comp f g x

def markedBimoduleIso (a : A.Obj) (i : P ≅ Q) :
    P.grassmannCohomology a ≃ Q.grassmannCohomology a where
  toFun := markedBimoduleAt a i.hom
  invFun := markedBimoduleAt a i.inv
  left_inv x := DerivedHom.mapModuleH_hom_inv_eq i x
  right_inv x := DerivedHom.mapModuleH_inv_hom_eq i x

end Ho

variable {V W : Type} {j : V → W}
  {B : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep B} {K' : AlgebraRep B'}
  {F : ModuleDiagram B} {F' : ModuleDiagram B'} {Z Z' : DG.DGCat}
  {b : AlgebraDiagram.Map j B B'}
  {c : AlgebraRep.Map b K K'} {f : ModuleDiagram.Map b F F'} {z : Z ⟶ Z'}
  {x : VertexString V} {i : (B.obj x).Obj} {u : (F.atVertex x.finalColor).Obj}
    {v : (F.atVertex x.initial).Obj}
variable {e : V → ℤ} {p : V}

open GrassmannH

namespace ModuleCocone

/-- Tilt equivalence at a note. -/
def shiftFiberH (C : ModuleCocone K F Z) (e : V → ℤ) (E : DGModule Z) (m : (F.atVertex p).Obj) :
    C.FiberH E m ≃ ((C.shiftedRestriction e p).obj (.of E)).grassmannCohomology m :=
  let f :=
    (show GrassmannH (E.C ((C.leg p).obj m)) ≃ GrassmannH (BigradedDG.Morita.quantumShift
          (e p) _) from
    ⟨shift (e p), unshift (e p), unshift_shift (e p), shift_unshift (e p)⟩)
  f

namespace LiftsToSegalRep

variable {C : ModuleCocone K F Z} (h : C.LiftsToSegalRep)

def liftClass (e : V → ℤ) (E : DGModule Z) (m : (F.atVertex p).Obj)
    (b : C.FiberH E m) :
    ((h.twistedLift e).obj (.of E)).HElement p m :=
  SegalRep.shiftH e (P := h.lift.obj (.of E)) (C.ofFiberH E m b)

lemma mapClass_twistedLift (e : V → ℤ) (E : DGModule Z) (m : (F.atVertex p).Obj)
    (b : C.FiberH E m) :
    Ho.markedBimoduleAt m ((h.twistedLiftShow e p).inv.app (.of E)) (C.shiftFiberH e E m b) =
      h.liftClass e E m b := by
  have hdot := DerivedHom.mapModuleH_ho (C.twistedEvalIso e p E).inv
    (a := m) (C.shiftFiberH e E m b)
  have ht := arrow_shiftQMap_shift (rfl (a := e p)) (C.chainIso E m).inv b
  exact hdot.trans ht

lemma liftClass_realizesAction (e : V → ℤ) (E : DGModule Z) {s : F.ActionInput x i u v} {a b d}
    (g : C.RealizesAction E s a b d) :
    h.liftClass e E v d =
      ((h.twistedLift e).obj (.of E)).actOnH s (AlgebraRep.shiftH e a) (h.liftClass e E u b) :=
  (SegalRep.actOnH_eq ((h.twistedLift e).obj (.of E)) (ModuleRep.Carries.twist e g)).symm

end LiftsToSegalRep

end ModuleCocone

variable {A : AlgebraDiagram V DG.DGCat} {X Y : ModuleDiagram A}
  {S : Transposition K F Z e X Y}

namespace Transposition

abbrev KernelFiberH (S : Transposition K F Z e X Y) (P : SegalKernel Y X)
    (m : (F.atVertex p).Obj) :=
  SegalKernel.VertexClass P p ((S.split.atVertex p).obj m).1 ((S.split.atVertex p).obj m).2

namespace EquivalenceData

variable (t : S.EquivalenceData)

abbrev image (E : DGModule Z) :=
  t.theta.obj (.of E)

def fiberEquiv (E : DGModule Z) (m : (F.atVertex p).Obj) :
    S.KernelFiberH (t.image E) m ≃ S.cocone.FiberH E m :=
  let f := Ho.markedBimoduleIso m ((t.evalIso p).app (.of E))
  f.trans (S.cocone.shiftFiberH e E m).symm

@[elab_without_expected_type]
def evalFiber (E : DGModule Z) (m : (F.atVertex p).Obj) (b : S.KernelFiberH (t.image E) m) :
    S.cocone.FiberH E m :=
  t.fiberEquiv E m b

lemma mapH_beta (E : DGModule Z) (m : (F.atVertex p).Obj) (b : S.KernelFiberH (t.image E) m) :
    Ho.markedBimoduleAt m (t.beta p E).hom b =
      S.cocone.shiftFiberH e E m (t.evalFiber E m b) := by
  let x := Ho.markedBimoduleAt m ((t.evalIso p).hom.app (.of E)) b
  exact ((S.cocone.shiftFiberH e E m).apply_symm_apply x).symm

end EquivalenceData

namespace Factorization

variable {theta : Ho (DGModule Z) ⥤ SegalKernel Y X}
    (r : S.Factorization theta) (E : DGModule Z)

def forward (m : (F.atVertex p).Obj) (b : S.cocone.FiberH E m) :
    S.KernelFiberH (theta.obj (.of E)) m :=
  let t := Ho.of E
  let y := r.liftsZigzag.send t (r.valid.liftClass e E m b)
  let z := (r.finish.cell t).mapH y
  z

lemma mapClass_forward (m : (F.atVertex p).Obj) (b : S.cocone.FiberH E m) :
    Ho.markedBimoduleAt m ((r.evalIso p).inv.app (.of E)) (S.cocone.shiftFiberH e E m b) =
      r.forward E m b := by
  simp only [evalIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  rw [Ho.markedBimoduleAt_comp, Ho.markedBimoduleAt_comp, r.valid.mapClass_twistedLift]
  rfl

end Factorization

@[elab_without_expected_type]
def diagonalClass (S : Transposition K F Z e X Y) (a : K.HElement x i) :
    GrassmannHomH (A.obj x)
      ((S.diagonalComparison.pair.app x).obj i).2 ((S.diagonalComparison.pair.app x).obj i).1 :=
  let b := S.diagonalComparison.path.transportH (AlgebraRep.shiftH e a)
  b

@[elab_without_expected_type]
def actOnKernel (S : Transposition K F Z e X Y) (P : SegalKernel Y X)
    (s : F.ActionInput x i u v) (a : K.HElement x i) (b : S.KernelFiberH P u) :
    S.KernelFiberH P v :=
  let sy := (s.map S.split).fst
  let sx := (s.map S.split).snd.unopp
  P.actOnClass sy sx (S.diagonalClass a) b

namespace Factorization

variable {theta : Ho (DGModule Z) ⥤ SegalKernel Y X}
    (r : S.Factorization theta) (E : DGModule Z)

lemma actOnKernel_forward {s : F.ActionInput x i u v} {a b d}
    (g : S.cocone.RealizesAction E s a b d) :
    r.forward E v d =
      S.actOnKernel (theta.obj (.of E)) s a (r.forward E u b) := by
  dsimp only [forward]
  rw [r.valid.liftClass_realizesAction e E g, SegalRep.LiftsZigzag.send_actOnH,
      SegalRep.DerivedMap.mapH_actOnH]
  unfold DiagonalComparison.restrictionMap
  rw [AlgebraRep.Map.mapH_resMap]
  rfl

end Factorization

namespace EquivalenceData

variable (t : S.EquivalenceData)

lemma fiberEquiv_symm_actOnH (E : DGModule Z) {s : F.ActionInput x i u v} {a b d}
    (g : S.cocone.RealizesAction E s a b d) :
    (t.fiberEquiv E v).symm d =
      S.actOnKernel (t.image E) s a ((t.fiberEquiv E u).symm b) := by
  obtain ⟨r, hr⟩ := t.realizes
  have w (p : V) (m : (F.atVertex p).Obj) (z : S.cocone.FiberH E m) :
      (t.fiberEquiv E m).symm z = r.forward E m z := by
    rw [fiberEquiv, hr]
    exact r.mapClass_forward E m z
  rw [w, w]
  exact r.actOnKernel_forward E g

/-- Action formula for beta. -/
lemma evalFiber_actOnH (E : DGModule Z) (s : F.ActionInput x i u v) (a : K.HElement x i)
    (b : S.KernelFiberH (t.image E) u) :
    S.cocone.RealizesAction E s a (t.evalFiber E u b)
      (t.evalFiber E v (S.actOnKernel (t.image E) s a b)) := by
  unfold evalFiber
  obtain ⟨d, gd, -⟩ :=
    t.hypotheses.equivalence.toLiftsToSegalRep.realizesAction_existsUnique E s a
      (t.fiberEquiv E u b)
  have g := t.fiberEquiv_symm_actOnH E gd
  rw [Equiv.symm_apply_apply] at g
  rw [← g, Equiv.apply_symm_apply]
  exact gd

end EquivalenceData

end Transposition

lemma SegalKernel.actOnClass_heq (P : SegalKernel Y X)
    {j k j' k' : (A.obj x).Obj}
    {uy uy' : (Y.atVertex x.finalColor).Obj} {vy vy' : (Y.atVertex x.initial).Obj}
    {ux ux' : (X.atVertex x.finalColor).Obj} {vx vx' : (X.atVertex x.initial).Obj}
    {t : Y.ActionInput x j uy vy} {r : X.ActionInput x k ux vx}
    {t' : Y.ActionInput x j' uy' vy'} {r' : X.ActionInput x k' ux' vx'}
    (ht : t.entry = t'.entry) (hr : r.entry = r'.entry)
    {a : GrassmannHomH (A.obj x) k j} {a' : GrassmannHomH (A.obj x) k' j'}
    {b : P.VertexClass _ uy ux} {b' : P.VertexClass _ uy' ux'}
    (ha : HEq a a') (hb : HEq b b') :
    HEq (P.actOnClass t r a b) (P.actOnClass t' r' a' b') := by
  cases t using ModuleDiagram.ActionInput.casesChosen
  cases t' using ModuleDiagram.ActionInput.casesChosen
  cases r using ModuleDiagram.ActionInput.casesChosen
  cases r' using ModuleDiagram.ActionInput.casesChosen
  cases ht; cases hr
  cases ha; cases hb; rfl

namespace Transposition

lemma actOnKernel_heq (S : Transposition K F Z e X Y) (P : SegalKernel Y X)
    (s : F.ActionInput x i u v)
    {j k : (A.obj x).Obj}
    {uy : (Y.atVertex x.finalColor).Obj} {vy : (Y.atVertex x.initial).Obj}
    {ux : (X.atVertex x.finalColor).Obj} {vx : (X.atVertex x.initial).Obj}
    (t : Y.ActionInput x j uy vy) (r : X.ActionInput x k ux vx)
    (he : (S.split.app x).obj s.entry = (t.entry, r.entry))
    {a : K.HElement x i} {d : GrassmannHomH (A.obj x) k j}
    {b : S.KernelFiberH P u} {c : P.VertexClass _ uy ux}
    (ha : HEq (S.diagonalClass a) d)
    (hb : HEq b c) :
    HEq (S.actOnKernel P s a b) (P.actOnClass t r d c) := by
  let t₀ : Y.ActionInput x _ _ _ := (s.map S.split).fst
  let r₀ : X.ActionInput x _ _ _ := (s.map S.split).snd.unopp
  have ht : t₀.entry = t.entry := congrArg Prod.fst he
  have hr : r₀.entry = r.entry := congrArg Prod.snd he

  have h := SegalKernel.actOnClass_heq P ht hr ha hb
  exact h

end Transposition

end

end OAI.CategoryTheory.DG
