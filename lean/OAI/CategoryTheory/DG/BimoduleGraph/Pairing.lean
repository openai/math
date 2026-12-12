import OAI.CategoryTheory.DG.BimoduleGraph.Graph

/-!
A representable pairing and its coevaluation determine a marked mate into the opposite category
after a quantum shift.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

variable {ι : Type} {A B : DG.DGCat}

def corepresentable (i : A.Obj) : DGModule A where
  C j := A.homComplex i j
  act j k := A.comp i j k
  assoc' := A.assoc'
  unit := fun _ _ => A.comp_id _

def identityClass (i : A.Obj) : FiberClass (corepresentable i) := ⟨i, A.marked.dg.one i⟩

namespace Evaluate
open Grassmann

variable (n : DGModule (A ⊗ B)) (j : B.Obj)

def fiberMap (p : (A ⊗ B).Obj) :
    ((n.column j).externalTensor (corepresentable j)).C p ⟶ n.C p :=
  tensorLiftOfPair ((n.row p.1).act j p.2).braided

attribute [local irreducible] Grassmann.map

lemma map_externalPair {a : A.Obj} {b : B.Obj}
    (m : GrassmannFiber (n.column j) a) (f : GrassmannHom B j b) :
    Grassmann.map (fiberMap n j (a, b)) (externalPair (n.column j) (corepresentable j) m f) =
      Grassmann.act (n.row a) f m :=
  bi_transform ((n.row a).act j b) f m

lemma corepresentable_action {a b : B.Obj} (g : GrassmannHom B a b) (f : GrassmannHom B j a) :
    Grassmann.act (corepresentable j) g f = g ⋄ₛ f := rfl

attribute [local irreducible] Grassmann.act

def eval : (n.column j).externalTensor (corepresentable j) ⟶ n :=
  assemble (fiberMap n j) (natural_tensorHom _ (fun _ => evenLinear_map _) (by
    intro a c b d x y
    apply externalPair_ext (by fun_prop) (by fun_prop)
    intro m f
    rw [act_externalPair, map_externalPair, map_externalPair, corepresentable_action,
      act_mul, act_tensorHom' n x y, commute]))

private lemma exchange_left {X Y Z : Cochain} (p : Pairing X Y Z)
    (x : X) (hx : x ∈ X.G 0) (y : Y) :
    p.braided.e y x = p.e x y := by
  induction y using Y.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ h => rw [p.braided_apply hx h, zero_koszulSign, one_smul]

private lemma eval_identity (m : DGModule B) (y : fiber m j) :
    mapH (Tensor.lift (m.act j j).braided) (tensorClass y (B.marked.dg.one j)) = y := by
  obtain ⟨v, _, rfl⟩ := (m.C j).surj y
  exact Cochain.cl_congr _ ((exchange_left _ _ B.unit_deg v).trans (m.unit j v))

lemma eval_identityClass (a : A.Obj) (y : fiber n (a, j)) :
    ((⟨a, y⟩ : FiberClass (n.column j)).pair (identityClass j)).map (eval n j) = ⟨_, y⟩ :=
  congrArg (@FiberClass.mk _ n (a, j)) (eval_identity j (n.row a) y)

lemma classZigzag {m : DGModule A} (x : ι → FiberClass m)
    (y : ι → FiberClass n) (h : RelatesClasses (strict (alongA A j)) x y) :
    ClassZigzag (fun k => (x k).pair (identityClass j)) y := by
  obtain ⟨a, rfl, p⟩ := (relatesClasses_strict _ _ _ _).mp h
  refine (p.pair₁ (fun _ => identityClass j)).trans (.forward (eval n j) ?_)
  intro k
  exact eval_identityClass n j _ (a k)

lemma along (A : DG.DGCat) :
    alongA A j =
      (ρ_ A).inv ≫ A ◁ (B.marked.dg.scalar j) := by
  apply GrassmannArrow.hom_ext
  rintro ⟨a, b, z⟩
  dsimp only [GrassmannArrow.map]
  rw [via_alongA, via_comp, via_rightUnitor_inv, via_whiskerLeft, via_ident]

  rfl

lemma edge (A : DG.DGCat) :
    strict (alongA A j) =
      (ρ_ A.marked).inv ≫ A.marked ◁ B.marked.point j := by
  rewrite [along, strict_comp, strict_whiskerLeft]
  rfl

end Evaluate

attribute [local irreducible] Morita.Bimodule.comp Morita.barPairing

variable {X Y Z : MarkedDG}

lemma relate_with_identity (j : Y.Obj) (f : X ⊗ Y ⟶ Z)
    {m : DGModule X.dgCat} {n : DGModule Z.dgCat}
    (x : ι → FiberClass m) (z : ι → FiberClass n)
    (h : RelatesClasses (((ρ_ X).inv ≫ X ◁ Y.point j) ≫ f) x z) :
    RelatesClasses f (fun k => (x k).pair (identityClass (A := Y.dgCat) j)) z := by
  have e := Evaluate.edge (B := Y.dgCat) j X.dgCat
  rewrite [← e] at h
  induction f using MarkedDG.induction with | named f F =>
  obtain ⟨a, rfl⟩ := exists_fiberValues z _ h.index
  have p :=
    (postcomp_iff (strict (Grassmann.alongA X.dgCat (B := Y.dgCat) j)) F (column n) x
        (fun k => ((x k).obj, j))
    (fun _ => rfl) a).mpr h
  have pe :=
    Evaluate.classZigzag (A := X.dgCat) (B := Y.dgCat) (rep (F.bimodule ⊚ column n)) j x _ p
  exact (relatesClasses_marked_mk F (column n) (fun k => (x k).pair
        (identityClass (A := Y.dgCat) j)) a).mpr pe

end BimoduleGraph

end

end OAI.CategoryTheory.DG

/-! External product of split kernels. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

variable {A B C D : DG.DGCat}

lemma paired_interchange {X Y Z W : MarkedDG} (a : PresentsObject A X) (b : PresentsObject B Y)
    (c : PresentsObject C Z) (d : PresentsObject D W) :
    PresentsMorphism (tensorδ A B C D) (tensorδ X Y Z W) := by
  have e : PresentsMorphism (β_ B C).inv (β_ Y Z).inv := by
    cases b; cases c; exact ⟨rfl, rfl, .rfl⟩
  exact (a.assoc c (b.tensor d)).comp <|
    (a.whisker (c.assocInv b d)).comp <|
    (a.whisker (e.right d)).comp <|
    (a.whisker (b.assoc c d)).comp <|
    (a.assocInv b (c.tensor d))

lemma strict_interchange (X Y Z W : MarkedDG) :
    strict (tensorδ X.dgCat Y.dgCat Z.dgCat W.dgCat) = tensorδ X Y Z W :=
  eq_of_heq (paired_interchange (presentsObject X) (presentsObject Y) (presentsObject Z)
      (presentsObject W)).eq

namespace ExternalTensor

open Grassmann

variable (m : DGModule (A ⊗ B)) (n : DGModule (C ⊗ D))

def modulePair : DGModule ((A ⊗ C) ⊗ (B ⊗ D)) :=
  DGModule.restrict (tensorδ A B C D) (m.externalTensor n)

def pair {i : A.Obj} {j : B.Obj} {k : C.Obj} {l : D.Obj}
    (x : GrassmannFiber m (i, j)) (y : GrassmannFiber n (k, l)) :
    GrassmannFiber (modulePair m n) ((i, k), (j, l)) :=
  externalPair m n x y

variable {i i' : A.Obj} {j j' : B.Obj} {k k' : C.Obj} {l l' : D.Obj}

attribute [local irreducible] Grassmann.act Grassmann.map Grassmann.via

lemma act_pair (a : GrassmannHom A i i') (b : GrassmannHom B j j')
    (c : GrassmannHom C k k') (d : GrassmannHom D l l') (x : GrassmannFiber m (i, j))
      (y : GrassmannFiber n (k, l)) :
    Grassmann.act (modulePair m n) (Grassmann.tensorHom (Grassmann.tensorHom a c)
        (Grassmann.tensorHom b d)) (ExternalTensor.pair m n x y) =
      ExternalTensor.pair m n (Grassmann.act m (Grassmann.tensorHom a b) x)
        (Grassmann.act n (Grassmann.tensorHom c d) y) := by

  have ed (a : GrassmannArrow A) (b : GrassmannArrow B) (c : GrassmannArrow C)
      (d : GrassmannArrow D) :
      GrassmannArrow.map (tensorδ A B C D) ((a.tensor c).tensor (b.tensor d)) =
        (a.tensor b).tensor (c.tensor d) := by simp [tensorδ]
  have ee :
      Grassmann.via (tensorδ A B C D) (Grassmann.tensorHom (Grassmann.tensorHom a c)
          (Grassmann.tensorHom b d)) =
      Grassmann.tensorHom (Grassmann.tensorHom a b) (Grassmann.tensorHom c d) :=
    GrassmannArrow.val_ext (ed ⟨_, _, a⟩ ⟨_, _, b⟩ ⟨_, _, c⟩ ⟨_, _, d⟩)
  unfold modulePair
  rewrite [act_restrict, ee]
  exact act_externalPair (M := m) (N := n) _ _ x y

open OplaxMonoidal

def restrictPair :=
  BimoduleGraph.res (𝟙 (A ⊗ C)) (δ DGCat.opp B D) ((toBimodule m).tensor (toBimodule n))

lemma lact_tensor (a : GrassmannHom A i i') (c : GrassmannHom C k k')
    (x : GrassmannFiber m (i, j)) (y : GrassmannFiber n (k, l)) :
    leftAct (restrictPair m n) (j := (j, l)) (Grassmann.tensorHom a c)
      (ExternalTensor.pair m n x y) =
      ExternalTensor.pair m n (i := i') (k := k') (j := j) (l := l)
        (leftAct (toBimodule m) (j := j) a x) (leftAct (toBimodule n) (j := l) c y) :=
  bi_tensor_pair ((toBimodule m).pairLeft i i' j) ((toBimodule n).pairLeft k k' l) a c x y

lemma ract_tensor (b : GrassmannHom B j j') (d : GrassmannHom D l l')
    (x : GrassmannFiber m (i, j)) (y : GrassmannFiber n (k, l)) :
    rightAct (restrictPair m n) (i := (i, k)) (ExternalTensor.pair m n x y)
      (op (Grassmann.tensorHom b d)) =
      ExternalTensor.pair m n (i := i) (k := k) (j := j') (l := l')
        (rightAct (toBimodule m) (i := i) x (op b)) (rightAct (toBimodule n) (i := k) y (op d)) :=
  bi_tensor_pair ((toBimodule m).pairRight i j j') ((toBimodule n).pairRight k l l') x y (op b)
    (op d)

attribute [local irreducible] leftAct rightAct

lemma left (a : GrassmannHom A i i') (c : GrassmannHom C k k')
    (x : GrassmannFiber m (i, j)) (y : GrassmannFiber n (k, l)) :
    leftAct (toBimodule (modulePair m n)) (j := (j, l)) (Grassmann.tensorHom a c)
      (ExternalTensor.pair m n x y) =
      leftAct (restrictPair m n) (j := (j, l)) (Grassmann.tensorHom a c)
        (ExternalTensor.pair m n x y) := by
  have L :=
    toBimodule_l (modulePair m n) (j, l) (Grassmann.tensorHom a c) (ExternalTensor.pair m n x y)
  erw [ident_tensorHom, act_pair m n] at L
  have E := lact_tensor m n a c x y
  erw [toBimodule_l m, toBimodule_l n] at E
  exact L.trans E.symm

lemma right (b : GrassmannHom B j j') (d : GrassmannHom D l l')
    (x : GrassmannFiber m (i, j)) (y : GrassmannFiber n (k, l)) :
    rightAct (toBimodule (modulePair m n)) (i := (i, k)) (ExternalTensor.pair m n x y)
      (op (Grassmann.tensorHom b d)) =
      rightAct (restrictPair m n) (i := (i, k)) (ExternalTensor.pair m n x y)
        (op (Grassmann.tensorHom b d)) := by
  have L :=
    toBimodule_r (modulePair m n) (i, k) (ExternalTensor.pair m n x y) (Grassmann.tensorHom b d)
  erw [ident_tensorHom, act_pair m n] at L
  have E := ract_tensor m n b d x y
  erw [toBimodule_r m, toBimodule_r n] at E
  exact L.trans E.symm

private lemma ext₂ {U V W : Cochain} {α β : Type}
    (P Q : Pairing U V W) {u : α → Grassmann U} {v : β → Grassmann V}
    (hu : Determining u) (hv : Determining v)
    (h : ∀ a b, bi P (u a) (v b) = bi Q (u a) (v b)) :
    HEq (bi P) (bi Q) :=
  heq_of_eq (funext fun x => funext fun y =>
    hv (evenLinear_bi_right P x) (evenLinear_bi_right Q x)
      (fun b => hu (evenLinear_bi_left P _) (evenLinear_bi_left Q _) (fun a => h a b) x) y)

lemma toBimodule_modulePair : toBimodule (modulePair m n) = restrictPair m n := by
  refine mat_ext rfl ?_ ?_
  · rintro ⟨i, k⟩ ⟨i', k'⟩ ⟨j, l⟩
    unfold leftAct
    refine ext₂ ( (toBimodule (modulePair m n)).pairLeft (i, k) (i', k') (j, l))
      ((restrictPair m n).pairLeft (i, k) (i', k') (j, l))
      (tensorHom_determining (A := A) (B := C) (p := (i, k)) (q := (i', k')))
      (externalPair_determining m n (p := ((i, j), (k, l)))) ?_
    intro p q
    have e := left m n p.1 p.2 q.1 q.2
    unfold leftAct at e
    exact e

  · rintro ⟨i, k⟩ ⟨j, l⟩ ⟨j', l'⟩
    unfold rightAct
    refine ext₂ ((toBimodule (modulePair m n)).pairRight (i, k) (j, l) (j', l'))
      ((restrictPair m n).pairRight (i, k) (j, l) (j', l'))
      (externalPair_determining m n (p := ((i, j), (k, l))))
      (tensorHom_determining (A := B) (B := D) (p := (j, l)) (q := (j', l'))) ?_
    intro p q
    have e := right m n q.1 q.2 p.1 p.2
    unfold rightAct at e
    exact e

end ExternalTensor

end BimoduleGraph

end

end OAI.CategoryTheory.DG

/-! External product form of the graph rule. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

namespace Graph
open LaxMonoidal OplaxMonoidal

variable {X Y Z W D E : MarkedDG}

/-- General criterion with codomain and domain twists. -/
lemma twisted
    (m : DGModule W.dgCat) (r : X.Obj → Y.Obj)
    (d : X.dgCat ⊗ Y.dgCat ⟶ W.dgCat)
    (c : W ⟶ X ⊗ Y) (ec : strict d ≫ c = 𝟙 _)
    (x : ∀ i, fiber m (d.obj (i, r i)))
    (g : Morita.DGFunctor (opp.obj Y).dg Z.dg) (μ : Z ⟶ opp.obj Y)
    (iso : IsIso μ) (e : strict g ≫ μ = 𝟙 _)
    (Q : Morita.QuasiFunctor X.dg Z.dg (fun i => g.obj (r i)))
    (es : toBimodule (DGModule.restrict d m) = Q.bimodule.resR g) (mark : HEq x Q.mark)
    (t : X ⟶ Z) (ht : Q.markedMap = t)
    (a : X ⟶ D) (b : Y ⟶ E) (R : Graph D E)
    (h : RelatesClasses (c ≫ (a ⊗ₘ b)) (fun i => (⟨_, x i⟩ : FiberClass m))
        (fun i => R.fiberClass (a.obj i))) :
    ((t ≫ μ) ≫ opp.map b) = a ≫ R.hom := by
  have eg : strict g = inv μ := (cancel_mono μ).mp (by rw [e, IsIso.inv_hom_id])
  have ff : QuasiFullyFaithful (strict g) := eg.symm ▸ qff_of_iso _
  let p : Graph X Y := ⟨DGModule.restrict d m, r, x,
    presents_back (toBimodule (DGModule.restrict d m)) r x g ff Q es mark⟩
  have c : p.hom ≫ strict g = t :=
    (post_of_restriction p.arrow g Q es mark).trans ht
  rw [← c, assoc p.hom (strict g) μ, e, comp_id]
  apply rule a b p R
  have l := (restrictClass_canonicalLift d m (fun i => (i, r i)) x).comp h
  rw [← assoc, ec, id_comp] at l
  exact l

lemma strict_opTensor_comp (Y W : MarkedDG) :
    strict (δ DGCat.opp Y.dgCat W.dgCat) ≫ μ opp Y W = 𝟙 _ :=
  Monoidal.δ_μ opp Y W

lemma strict_interchange_comp (X Y Z W : MarkedDG) :
    strict (tensorδ X.dgCat Y.dgCat Z.dgCat W.dgCat) ≫ tensorμ X Y Z W = 𝟙 _ := by
  rw [strict_interchange, tensorδ_tensorμ]
  rfl

theorem tensorRule (p : Graph X Y) (q : Graph Z W) (R : Graph D E)
    (a : X ⊗ Z ⟶ D) (b : Y ⊗ W ⟶ E)
    (h : RelatesClasses (tensorμ X Y Z W ≫ (a ⊗ₘ b))
      (fun i : (X ⊗ Z).Obj => (p.fiberClass i.1).pair (q.fiberClass i.2))
      (fun i => R.fiberClass (a.obj i))) :
    (((p.hom ⊗ₘ q.hom) ≫ μ opp Y W) ≫ opp.map b) = a ≫ R.hom :=
  twisted (X := X ⊗ Z) (Y := Y ⊗ W) (W := (X ⊗ Y) ⊗ (Z ⊗ W))
    (Z := opp.obj Y ⊗ opp.obj W)
    (p.rep.externalTensor q.rep) (fun i => (p.obj i.1, q.obj i.2))
    (tensorδ X.dgCat Y.dgCat Z.dgCat W.dgCat) (tensorμ X Y Z W) (strict_interchange_comp X Y Z W)
    (fun i => tensorClass (p.generator i.1) (q.generator i.2))
    (toFun (δ DGCat.opp Y.dgCat W.dgCat)) (μ opp Y W) inferInstance (strict_opTensor_comp Y W)
    (p.arrow.tensor q.arrow) (ExternalTensor.toBimodule_modulePair p.rep q.rep) HEq.rfl
    (p.hom ⊗ₘ q.hom) (marked_box p.arrow q.arrow) a b R h

end Graph
end BimoduleGraph

end

end OAI.CategoryTheory.DG

/-!
## Mate to a pairing

Given a unit and representability for a pairing on histories, the mate functor lifts to a
named arrow.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] OAI.CategoryTheory.BigradedDG.tensor

variable {I : Type} {X Y Z : MarkedDG}

def ofMorphism {z w : Z.Obj} (x : Z.dg.cohomHom z w) :
    FiberClass (corepresentable (A := Z.dgCat) z) := ⟨w, x⟩

structure Pairing (X Y Z : MarkedDG) where
  pairing : X ⊗ Y ⟶ Z
  baseObj : Z.Obj
  dualObj : X.Obj → Y.Obj
  degree : ℤ
  coevaluation (x : X.Obj) : Z.dg.cohomHom baseObj (pairing.obj (x, dualObj x))
  unit_degree (x : X.Obj) : Morita.Homogeneous (0, degree) (coevaluation x)
  universal (x : X.Obj) (y : Y.Obj) : Bijective (fun a : Y.dg.cohomHom (dualObj x) y =>
    pairing.map (pair (X.dg.one x) a) ⋄ coevaluation x)

namespace Pairing

lemma shiftClass_bij (s : ℤ) (v : Cochain) : Bijective (shiftClass (v := v) s) :=
  Function.bijective_id

attribute [local irreducible] Morita.Bimodule.comp Morita.barPairing Cochain.coh

variable (p : BimoduleGraph.Pairing X Y Z)

def kernel : DGModule (X ⊗ Y).dgCat :=
  rep (p.pairing.rep.bimodule ⊚ column (corepresentable (A := Z.dgCat) p.baseObj))

private lemma rep_h {f : X ⟶ Y} {i j} (a : X.dg.cohomHom i j) :
    f.rep.mapCohomology a = f.map a := by
  rw [← marked_map]
  apply ArrowMonoid.tag_inj
  exact congrArg (fun g => ArrowMonoid.tag (g.map a)) (rep_marked f)

def toKernel {i : (X ⊗ Y).Obj} (a : Z.dg.cohomHom p.baseObj (p.pairing.obj i)) : fiber p.kernel i :=
  Morita.barPairing (Q := column (corepresentable (A := Z.dgCat) p.baseObj)) (k := ())
    (p.pairing.rep.mark i) a

lemma act_toKernel {i j : (X ⊗ Y).Obj}
    (x : (X ⊗ Y).dg.cohomHom i j) (a : Z.dg.cohomHom p.baseObj (p.pairing.obj i)) :
    act (m := p.kernel) x (p.toKernel a) = p.toKernel (p.pairing.map x ⋄ a) := by
  rw [← rep_h]
  exact lift_act p.pairing.rep (column (corepresentable (A := Z.dgCat) p.baseObj)) x a

def mark (x : X.Obj) : FiberClass p.kernel := ⟨(x, p.dualObj x), p.toKernel (p.coevaluation x)⟩

lemma relates_unit :
    RelatesClasses p.pairing p.mark (fun i => ofMorphism (Z := Z) (p.coevaluation i)) := by
  have h :=
    canonicalLift p.pairing.rep (column (corepresentable (A := Z.dgCat) p.baseObj))
      (fun i => (i, p.dualObj i)) p.coevaluation
  rw [rep_marked] at h
  exact h

lemma relates_iff_comp {S : MarkedDG} (f : S ⟶ X ⊗ Y)
    {m : DGModule S.dgCat} (a : I → FiberClass m)
    (w : I → X.Obj) (hw : ∀ i, (w i, p.dualObj (w i)) = f.obj (a i).obj) :
    RelatesClasses f a (fun i => p.mark (w i)) ↔
      RelatesClasses (f ≫ p.pairing) a (fun i => ofMorphism (Z := Z) (p.coevaluation (w i))) := by

  have h :=
    postcomp_iff f p.pairing.rep (column (corepresentable (A := Z.dgCat) p.baseObj)) a _ hw
      (fun i => p.coevaluation (w i))
  rw [rep_marked] at h
  exact h

def graph : Graph X Y where
  rep := p.kernel.shiftQ (-p.degree)
  obj := p.dualObj
  generator x := shiftClass (-p.degree) (p.toKernel (p.coevaluation x))
  presents := by
    apply presents X Y
    · intro x
      rw [shiftClass_gr, show (0 : Degree) - (0, -p.degree) = (0, p.degree) by ext <;> simp]
      have h :=
        (p.pairing.rep.degree_mark (x, p.dualObj x)).barPairing
          (Q := column (corepresentable (A := Z.dgCat) p.baseObj)) (k := ()) (p.unit_degree x)
      rw [zero_add] at h
      exact h
    · intro x y
      simp_rw [shiftClass_act, act_toKernel]
      exact (shiftClass_bij (-p.degree) (p.kernel.C (x, y))).comp
        ((p.pairing.rep.barPairing_bij (column (corepresentable (A := Z.dgCat) p.baseObj)) (x, y) ()).comp (p.universal x y))

lemma mate {x y} (a : X.dg.cohomHom x y) (b : Y.dg.cohomHom (p.dualObj y) (p.dualObj x))
    (h : p.pairing.map (pair a (Y.dg.one (p.dualObj x))) ⋄ p.coevaluation x =
      p.pairing.map (pair (X.dg.one y) b) ⋄ p.coevaluation y) :
    p.graph.hom.map a = Morita.opposite Y.dg b := by
  apply p.graph.map_eq
  dsimp only [graph]
  rw [shiftClass_act, act_toKernel, shiftClass_act, act_toKernel, h]

end Pairing

def externalProduct (X Y : MarkedDG) (m : DGModule X.dgCat) (n : DGModule Y.dgCat) :
    DGModule (X ⊗ Y).dgCat := m.externalTensor n

def tensorClass (X Y : MarkedDG) {m : DGModule X.dgCat} {n : DGModule Y.dgCat}
    (x : FiberClass m) (y : FiberClass n) : FiberClass (externalProduct X Y m n) := x.pair y

lemma shiftQTensorClass {s t u} (d : s+t = u) (f : X ⊗ Y ⟶ Z)
    {m : DGModule X.dgCat} {n : DGModule Y.dgCat} {p : DGModule Z.dgCat}
    (x : I → FiberClass m) (y : I → FiberClass n) (z : I → FiberClass p)
    (h : RelatesClasses f (fun k => BimoduleGraph.tensorClass X Y (x k) (y k)) z) :
    RelatesClasses f (fun k => BimoduleGraph.tensorClass X Y ((x k).shiftQ s) ((y k).shiftQ t))
      (fun k => (z k).shiftQ u) :=
  shiftQ_pair d f x y z h

namespace Pairing
open LaxMonoidal

variable {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : MarkedDG}

lemma obj_μ (i : ((X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)).Obj) :
    (tensorμ X₁ Y₁ X₂ Y₂).obj i = ((i.1.1, i.2.1), (i.1.2, i.2.2)) := rfl

lemma obj_leg (a : X₁ ⊗ X₂ ⟶ X) (b : Y₁ ⊗ Y₂ ⟶ Y)
    (i : ((X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)).Obj) :
    (tensorμ X₁ Y₁ X₂ Y₂ ≫ (a ⊗ₘ b)).obj i =
      (a.obj (i.1.1, i.2.1), b.obj (i.1.2, i.2.2)) := by
  change (a ⊗ₘ b).obj ((tensorμ X₁ Y₁ X₂ Y₂).obj i) = _
  rw [obj_μ]
  rfl

def representation (p : Graph X Y) : DGModule (X ⊗ Y).dgCat := p.rep

def classOfObj (p : Graph X Y) (x : X.Obj) : FiberClass (representation p) := p.fiberClass x

lemma tensorAdapter (p : Graph X₁ Y₁) (q : Graph X₂ Y₂) (r : Graph X Y)
    (a : X₁ ⊗ X₂ ⟶ X) (b : Y₁ ⊗ Y₂ ⟶ Y)
    (h : RelatesClasses (tensorμ X₁ Y₁ X₂ Y₂ ≫ (a ⊗ₘ b))
      (fun i : (X₁ ⊗ X₂).Obj => BimoduleGraph.tensorClass (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (classOfObj p i.1)
          (classOfObj q i.2))
      (fun i => classOfObj r (a.obj i))) :
    (((p.hom ⊗ₘ q.hom) ≫ μ opp Y₁ Y₂) ≫ opp.map b) =
      a ≫ r.hom :=
  Graph.tensorRule p q r a b h

lemma tensorRule
    (p : BimoduleGraph.Pairing X₁ Y₁ Z₁) (q : BimoduleGraph.Pairing X₂ Y₂ Z₂)
      (r : BimoduleGraph.Pairing X Y Z)
    (a : X₁ ⊗ X₂ ⟶ X) (b : Y₁ ⊗ Y₂ ⟶ Y)
    (d : p.degree + q.degree = r.degree)
    (matchObj : ∀ x y, r.dualObj (a.obj (x, y)) = b.obj (p.dualObj x, q.dualObj y))
    (h : RelatesClasses ((tensorμ X₁ Y₁ X₂ Y₂ ≫ (a ⊗ₘ b)) ≫ r.pairing)
      (fun i : (X₁ ⊗ X₂).Obj => BimoduleGraph.tensorClass (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (p.mark i.1)
          (q.mark i.2))
      (fun i => ofMorphism (Z := Z) (r.coevaluation (a.obj i)))) :
    (((p.graph.hom ⊗ₘ q.graph.hom) ≫ μ opp Y₁ Y₂) ≫ opp.map b) =
      a ≫ r.graph.hom := by
  apply tensorAdapter
  let f := tensorμ X₁ Y₁ X₂ Y₂ ≫ (a ⊗ₘ b)
  have hw (i : (X₁ ⊗ X₂).Obj) :
      (a.obj i, r.dualObj (a.obj i)) = f.obj ((i.1, p.dualObj i.1), (i.2, q.dualObj i.2)) :=
    Eq.trans (congrArg (Prod.mk (a.obj i)) (matchObj i.1 i.2))
      (obj_leg a b ((i.1, p.dualObj i.1), (i.2, q.dualObj i.2))).symm
  have h₀ :=
    (r.relates_iff_comp f (fun i : (X₁ ⊗ X₂).Obj => BimoduleGraph.tensorClass (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)
          (p.mark i.1) (q.mark i.2))
    a.obj hw).mpr h
  have c : -p.degree + -q.degree = -r.degree := by omega
  exact shiftQTensorClass c f (fun i : (X₁ ⊗ X₂).Obj => p.mark i.1)
    (fun i => q.mark i.2) (fun i => r.mark (a.obj i)) h₀

end Pairing

end BimoduleGraph

end

end OAI.CategoryTheory.DG
