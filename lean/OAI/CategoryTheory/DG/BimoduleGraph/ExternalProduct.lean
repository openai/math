import OAI.CategoryTheory.DG.BimoduleGraph.ClassZigzag
import OAI.CategoryTheory.DG.QuantumShift
import OAI.CategoryTheory.DG.StrictSpan

/-!
Transport of distinguished module classes along marked arrows respects external products and quantum
shifts.
-/

/-! External tensor of flows. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

variable {ι : Type} {A B C D : DG.DGCat}

def FiberClass.pair {m : DGModule A} {n : DGModule B} (x : FiberClass m) (y : FiberClass n) :
    FiberClass (m.externalTensor n) :=
  ⟨(x.obj, y.obj), tensorClass x.val y.val⟩

lemma map_id (m : DGModule A) (x : FiberClass m) : x.map (𝟙 m) = x :=
  congrArg (FiberClass.mk _) (Morita.BimoduleMap.id_h (P := column m) (j := ()) x.val)

lemma map_pairClass {u v w z : Cochain} (f : BigradedDG.Hom u w) (g : BigradedDG.Hom v z)
    (x : Morita.Cohomology u) (y : Morita.Cohomology v) :
    mapH (Tensor.map f g) (tensorClass x y) = tensorClass (mapH f x) (mapH g y) := by
  obtain ⟨_, _, rfl⟩ := u.surj x
  obtain ⟨_, _, rfl⟩ := v.surj y
  exact Cochain.cl_congr _ (Tensor.map_prod ..)

section
variable {m p : DGModule A} {n q : DGModule B}

def tensorHom (f : m ⟶ p) (g : n ⟶ q) : m.externalTensor n ⟶ p.externalTensor q where
  app _ := Tensor.map (f.app _) (g.app _)
  linear {a b} x y := by
    have h := DGModule.interchange
      (A.homComplex a.1 b.1).id _ _ (B.homComplex a.2 b.2).id _ _
      f.linear g.linear x y
    rewrite [Tensor.id] at h
    exact h

lemma weakEq_tensorHom {f : m ⟶ p} {g : n ⟶ q} (hf : WeakEq f) (hg : WeakEq g) :
    WeakEq (tensorHom f g) := fun _ => Tensor.quasi _ _ (hf _) (hg _)

lemma tensorHom_pair (f : m ⟶ p) (g : n ⟶ q) (x : FiberClass m) (y : FiberClass n) :
    (x.pair y).map (tensorHom f g) = (x.map f).pair (y.map g) :=
  congrArg (FiberClass.mk _) (map_pairClass (f.app _) (g.app _) x.val y.val)

variable {x : ι → FiberClass m} {y : ι → FiberClass n} {u : ι → FiberClass p} {v : ι → FiberClass q}

lemma ClassZigzag.pair₁ (h : ClassZigzag x u) (y : ι → FiberClass n) :
    ClassZigzag (fun k => (x k).pair (y k)) (fun k => (u k).pair (y k)) := by
  induction h with
  | fwd f =>
    apply forward (tensorHom f (𝟙 n))
    intro k; simp only [tensorHom_pair, map_id]
  | bwd f w =>
    apply backward _ (weakEq_tensorHom w (.id n))
    intro k; simp only [tensorHom_pair, map_id]
  | trans _ _ i j => exact i.trans j

lemma ClassZigzag.pair₂ (x : ι → FiberClass m) (h : ClassZigzag y v) :
    ClassZigzag (fun k => (x k).pair (y k)) (fun k => (x k).pair (v k)) := by
  induction h with
  | fwd f =>
    apply forward (tensorHom (𝟙 m) f)
    intro k; simp only [tensorHom_pair, map_id]
  | bwd f w =>
    apply backward _ (weakEq_tensorHom (.id m) w)
    intro k; simp only [tensorHom_pair, map_id]
  | trans _ _ i j => exact i.trans j

lemma ClassZigzag.pair (h : ClassZigzag x u) (g : ClassZigzag y v) :
    ClassZigzag (fun k => (x k).pair (y k)) (fun k => (u k).pair (v k)) :=
  (h.pair₁ y).trans (g.pair₂ u)

end

variable {X Y X' Y' : MarkedDG}

lemma relatesClasses_strict_mk (f : A ⟶ B)
    {m : DGModule A} (n : DGModule B) (x : ι → FiberClass m)
    (a : ∀ k, fiber n (f.obj (x k).obj)) :
    RelatesClasses (strict f) x (fun k => (⟨_, a k⟩ : FiberClass n)) ↔
      ClassZigzag x (fun k => restrictClass f n _ (a k)) := by
  rewrite [relatesClasses_strict f n]
  constructor
  · rintro ⟨a', e, h⟩
    obtain rfl : a = a' := funext fun k => val_inj (m := n) (i := f.obj (x k).obj) (congrFun e k)
    exact h
  · exact fun h => ⟨a, rfl, h⟩

lemma iff_roofZigzag {f : X ⟶ Y} (c : StrictLeftRoof f)
    {m : DGModule X.dgCat} (n : DGModule Y.dgCat) (x : ι → FiberClass m)
    (a : ∀ k, fiber n (f.obj (x k).obj)) :
    RelatesClasses f x (fun k => (⟨_, a k⟩ : FiberClass n)) ↔
      ClassZigzag (fun k => restrictClass c.left m (x k).obj (x k).val)
        (fun k => restrictClass c.right n (x k).obj (a k)) := by
  have := c.isIso
  refine (precomp_strict c.left m (fun k => (x k).obj) (fun k => (x k).val) f
    (fun k => (⟨_, a k⟩ : FiberClass n))).trans ?_
  rewrite [c.comm]
  exact relatesClasses_strict_mk _ _ _ _

def tensorRoof {f : X ⟶ Y} {g : X' ⟶ Y'} (c : StrictLeftRoof f) (d : StrictLeftRoof g) :
    StrictLeftRoof (f ⊗ₘ g) := by
  have hf : QuasiFullyFaithful (strict (c.left ⊗ₘ d.left)) := by
    rewrite [strict_tensor]
    exact c.qff.tensor d.qff
  have he : strict (c.left ⊗ₘ d.left) ≫ (f ⊗ₘ g) = strict (c.right ⊗ₘ d.right) := by
    rw [strict_tensor, strict_tensor, tensorHom_comp_tensorHom, c.comm, d.comm]
  exact ⟨c.dg.tensor d.dg, Span.leg (c.left ⊗ₘ d.left), Span.leg (c.right ⊗ₘ d.right), hf, he⟩

lemma classZigzag_same {m n : DGModule A} (e : m = n) (i : ι → A.Obj)
    (a : ∀ k, fiber m (i k)) (b : ∀ k, fiber n (i k)) (h : HEq a b) :
    let x := fun k => (⟨_, a k⟩ : FiberClass m)
    let y := fun k => (⟨_, b k⟩ : FiberClass n)
    ClassZigzag x y ∧ ClassZigzag y x := by
  subst e; obtain rfl := eq_of_heq h
  exact ⟨.refl _, .refl _⟩

section
open DGModule

variable (f : A ⟶ C) (g : B ⟶ D) (m : DGModule C) (n : DGModule D)

lemma restrictClass_pair (i : ι → A.Obj) (j : ι → B.Obj)
    (a : ∀ k, fiber m (f.obj (i k))) (b : ∀ k, fiber n (g.obj (j k))) :
    let x := fun k => (restrictClass f m (i k) (a k)).pair (restrictClass g n (j k) (b k))
    let y :=
      fun k => restrictClass (f ⊗ₘ g) (m.externalTensor n) (i k, j k) (tensorClass (a k) (b k))
    ClassZigzag x y ∧ ClassZigzag y x := by
  let p := fun k => tensorClass (a k) (b k)
  have h := classZigzag_same (externalTensor_restrict f g m n) (fun k => (i k, j k)) p p HEq.rfl
  exact h

end

lemma RelatesClasses.pair {f : X ⟶ Y} {g : X' ⟶ Y'}
    {m : DGModule X.dgCat} {n : DGModule Y.dgCat} {m' : DGModule X'.dgCat} {n' : DGModule Y'.dgCat}
    {x : ι → FiberClass m} {y : ι → FiberClass n} {u : ι → FiberClass m'} {v : ι → FiberClass n'}
    (h : RelatesClasses f x y) (h' : RelatesClasses g u v) :
    RelatesClasses (f ⊗ₘ g) (fun k => (x k).pair (u k)) (fun k => (y k).pair (v k)) := by
  obtain ⟨c⟩ := strictLeftRoof f
  obtain ⟨d⟩ := strictLeftRoof g
  obtain ⟨a, rfl⟩ := exists_fiberValues y _ h.index
  obtain ⟨b, rfl⟩ := exists_fiberValues v _ h'.index
  have s := ((iff_roofZigzag c n x a).mp h).pair ((iff_roofZigzag d n' u b).mp h')
  have t := (restrictClass_pair c.left d.left m m' (fun k => (x k).obj) (fun k => (u k).obj)
    (fun k => (x k).val) (fun k => (u k).val)).2.trans s
  have w := t.trans (restrictClass_pair c.right d.right n n'
    (fun k => (x k).obj) (fun k => (u k).obj) a b).1
  exact (iff_roofZigzag (tensorRoof c d) (n.externalTensor n') (fun k => (x k).pair (u k))
    (fun k => tensorClass (a k) (b k))).mpr w

end BimoduleGraph

end

end OAI.CategoryTheory.DG

/-! Quantum shift of flows. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

variable {ι : Type} {A B : DG.DGCat} {s t u : ℤ}

def shiftClass (s : ℤ) {v : Cochain} (x : Morita.Cohomology v) :
    Morita.Cohomology (Morita.quantumShift s v) := x

def FiberClass.shiftQ (s : ℤ) {m : DGModule A} (x : FiberClass m) : FiberClass (m.shiftQ s) :=
  ⟨x.obj, shiftClass s x.val⟩

lemma shiftClass_gr (s : ℤ) {v : Cochain} (x : Morita.Cohomology v) (r : Degree) :
    Morita.Homogeneous r (shiftClass s x) ↔ Morita.Homogeneous (r - (0, s)) x := .rfl

lemma shiftClass_cl (s : ℤ) {v : Cochain} (x : v) (h : v.d x = 0) :
    shiftClass s (v.cl x h) = (Morita.quantumShift s v).cl (QDegree.shiftElement s x) h := rfl

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

lemma shiftClass_map {v w : Cochain} (e : s = t) (f : BigradedDG.Hom v w)
    (x : Morita.Cohomology v) :
    mapH (QDegree.shiftQMap e f) (shiftClass s x) = shiftClass t (mapH f x) := by
  obtain ⟨_, _, rfl⟩ := v.surj x
  simp only [shiftClass_cl, mapH_cl]
  exact Cochain.cl_congr _ (QDegree.shiftElement_map ..)

lemma shiftClass_apply {v w z : Cochain} (s : ℤ) (p : Pairing v w z) (a : Morita.Cohomology v)
    (x : Morita.Cohomology w) :
    (Morita.shiftPairRight s p).H.e a (shiftClass s x) = shiftClass s (p.H.e a x) := by
  obtain ⟨_, _, rfl⟩ := v.surj a
  obtain ⟨_, _, rfl⟩ := w.surj x
  simp only [shiftClass_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (QDegree.shiftQTensor_shiftElement ..)

lemma shiftQ_map {m n : DGModule A} (e : s = t) (f : m ⟶ n) (x : FiberClass m) :
    (x.shiftQ s).map (DGModule.shiftQMap e f) = (x.map f).shiftQ t :=
  congrArg (FiberClass.mk _) (shiftClass_map e (f.app x.obj) x.val)

lemma shiftClass_act {m : DGModule A} {i j : A.Obj} (s : ℤ) (a : A.marked.dg.cohomHom i j)
    (x : fiber m i) :
    act (m := m.shiftQ s) a (shiftClass s x) = shiftClass s (act (m := m) a x) :=
  shiftClass_apply s (m.act i j) a x

lemma ClassZigzag.shiftQ (s : ℤ) {m n : DGModule A}
    {x : ι → FiberClass m} {y : ι → FiberClass n} (h : ClassZigzag x y) :
    ClassZigzag (fun k => (x k).shiftQ s) (fun k => (y k).shiftQ s) := by
  induction h with
  | fwd f => exact .forward _ (fun _ => shiftQ_map rfl f _)
  | bwd f w =>
    exact .backward _ ((DGModule.weakEq_shiftQMap_iff rfl _).mpr w) (fun _ => shiftQ_map rfl f _)
  | trans _ _ i j => exact i.trans j

lemma shiftClass_pairs {v w z : Cochain} (h : s+t = u)
    (p : Pairing v w z) (x : Morita.Cohomology v) (y : Morita.Cohomology w) :
    (QDegree.shiftQPair h p).H.e (shiftClass s x) (shiftClass t y) = shiftClass u (p.H.e x y) := by
  obtain ⟨_, _, rfl⟩ := v.surj x
  obtain ⟨_, _, rfl⟩ := w.surj y
  simp only [shiftClass_cl, Pairing.H_cl]
  rfl

lemma lift_pairClass {v w z : Cochain} (p : Pairing v w z) (x : Morita.Cohomology v)
    (y : Morita.Cohomology w) :
    mapH (Tensor.lift p) (tensorClass x y) = p.H.e x y := by
  obtain ⟨_, _, rfl⟩ := v.surj x
  obtain ⟨_, _, rfl⟩ := w.surj y
  rfl

lemma shiftClass_pair (h : s+t = u) {v w : Cochain} (x : Morita.Cohomology v)
    (y : Morita.Cohomology w) :
    mapH (QDegree.shiftQTensorMap h v w) (tensorClass (shiftClass s x) (shiftClass t y)) =
      shiftClass u (tensorClass x y) := by
  exact (lift_pairClass (QDegree.shiftQPair h (product v w)) _ _).trans
    (shiftClass_pairs h (product v w) x y)

lemma classZigzag_shiftClass_pair (h : s+t = u) {m : DGModule A} {n : DGModule B}
    (x : ι → FiberClass m) (y : ι → FiberClass n) :
    ClassZigzag (fun k => ((x k).shiftQ s).pair ((y k).shiftQ t))
      (fun k => ((x k).pair (y k)).shiftQ u) :=
  .forward (DGModule.shiftQExternalTensor h m n).hom
    (fun k => congrArg (FiberClass.mk _) (shiftClass_pair h (x k).val (y k).val))

variable {X Y Z : MarkedDG}

lemma RelatesClasses.shiftQ (s : ℤ) {f : X ⟶ Y} {m : DGModule X.dgCat} {n : DGModule Y.dgCat}
    {x : ι → FiberClass m} {y : ι → FiberClass n} (h : RelatesClasses f x y) :
    RelatesClasses f (fun k => (x k).shiftQ s) (fun k => (y k).shiftQ s) := by
  obtain ⟨a, rfl⟩ := exists_fiberValues y _ h.index
  obtain ⟨c⟩ := strictLeftRoof f
  exact (iff_roofZigzag c (n.shiftQ s) (fun k => (x k).shiftQ s) (fun k => shiftClass s (a k))).mpr
    (((iff_roofZigzag c n x a).mp h).shiftQ s)

lemma RelatesClasses.pre {f : X ⟶ Y} {m n : DGModule X.dgCat} {p : DGModule Y.dgCat}
    {x : ι → FiberClass m} {y : ι → FiberClass n} {z : ι → FiberClass p}
    (e : ClassZigzag x y) (h : RelatesClasses f y z) : RelatesClasses f x z := by
  simpa only [id_comp] using ((relatesClasses_id (X := X) x y).mpr e).comp h

lemma shiftQ_pair (d : s+t = u) (f : X ⊗ Y ⟶ Z)
    {m : DGModule X.dgCat} {n : DGModule Y.dgCat} {p : DGModule Z.dgCat}
    (x : ι → FiberClass m) (y : ι → FiberClass n) (z : ι → FiberClass p)
    (h : RelatesClasses f (fun k => (x k).pair (y k)) z) :
    RelatesClasses f (fun k => ((x k).shiftQ s).pair ((y k).shiftQ t))
      (fun k => (z k).shiftQ u) :=
  (h.shiftQ u).pre (classZigzag_shiftClass_pair d x y)

end BimoduleGraph

end

end OAI.CategoryTheory.DG
