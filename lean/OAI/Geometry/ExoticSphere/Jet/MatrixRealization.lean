import OAI.Geometry.ExoticSphere.Jet.MarkedGap

/-!
We recover a matrix from its marked class and transport it along a realization.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

open OAI.CategoryTheory.DG.Truncation.SupportCone AnnularWords
  OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing

lemma code_map {C D : DGCat} (f : C ⟶ D) :
    (Truncation.ZeroCohomology.arrowMonoidMap D).comp (strict f).monoidMap =
      (strict (Truncation.zeroCohomology.map f)).monoidMap.comp
        (Truncation.ZeroCohomology.arrowMonoidMap C) := by
  apply ArrowMonoid.hom_ext
  intro i j x
  change Truncation.ZeroCohomology.arrowMonoidMap D ((strict f).monoidMap
      (Truncation.ZeroCohomology.arrow C x)) =
    (strict (Truncation.zeroCohomology.map f)).monoidMap (Truncation.ZeroCohomology.arrowMonoidMap C (Truncation.ZeroCohomology.arrow C x))
  rw [Truncation.ZeroCohomology.strict_arrow, Truncation.ZeroCohomology.arrowMonoidMap_arrow,
      Truncation.ZeroCohomology.arrowMonoidMap_arrow, Truncation.ZeroCohomology.strict_arrow]
  exact congrArg _ (Truncation.ZeroCohomology.onClasses_map f x)

local notation "Pond" => (JetRealization.diskMatrixLabels J)
local notation "Cup" x:max => (MatrixLabels.scalarCategory (JetRealization.diskMatrixLabels J) x)

variable {X : SplitDiagram J DGCat}

namespace DiskComparison

variable (c : DiskComparison X) (x : J)

abbrev component : Truncation.zeroCohomology.obj (X.obj x) ⟶ Cup x := c.diskComparison.app x

abbrev key : (X.obj x).Obj → (Pond).Label x := (c.diskComparison.app x).obj

def mappedCodes :
    Truncation.ZeroCohomology.arrowMonoid (X.obj x) →* Truncation.ZeroCohomology.arrowMonoid
      (Cup x) :=
  (strict (c.component x)).monoidMap.comp (Truncation.ZeroCohomology.arrowMonoidMap (X.obj x))

lemma mappedCodes_tag {i j : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex i j)) :
    c.mappedCodes x (Truncation.ZeroCohomology.arrow _ u) = Truncation.ZeroCohomology.arrow (Cup x)
      (mapH ((c.diskComparison.app x).map i j) (Truncation.ZeroCohomology.onClasses
            (X.obj x) u)) := by
  rw [mappedCodes, MonoidHom.comp_apply, Truncation.ZeroCohomology.arrowMonoidMap_arrow]
  exact Truncation.ZeroCohomology.strict_arrow _ _

lemma tone_inj {i j : (X.obj x).Obj} {p q : ArrowUnit (X.obj x).marked.dg}
    (hp : ArrowUnit.RepresentsIso i j p) (hq : ArrowUnit.RepresentsIso i j q)
    (e : c.mappedCodes x p = c.mappedCodes x q) : p = q := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨v, rfl⟩ := hq
  change c.mappedCodes x (Truncation.ZeroCohomology.arrow _ u.val) = c.mappedCodes x
    (Truncation.ZeroCohomology.arrow _ v.val) at e
  rw [mappedCodes_tag, mappedCodes_tag] at e
  have a := ArrowMonoid.tag_inj e
  erw [← strict_map, ← strict_map] at a
  apply Units.ext
  exact congrArg ArrowMonoid.tag (Truncation.ZeroCohomology.onClasses_inj
      (c.weakSegal.cohomologicallySupported x) u.degree v.degree
    ((((dk_strict _).mpr (c.weakEquivalence x)).qff i j).1 a))

end DiskComparison

lemma Aligns.mappedCodes {f : A.X ⟶ B.X} (h : Aligns A B f) (x : J)
    (u : Truncation.ZeroCohomology.arrowMonoid (A.X.obj x)) :
    B.data.mappedCodes x ((strict (f.app x)).monoidMap u) = A.data.mappedCodes x u := by
  have e : Truncation.zeroCohomology.map (f.app x) ≫ B.data.component x = A.data.component x :=
    congrArg (fun a => a.app x) h.diskComparison
  rw [DiskComparison.mappedCodes, DiskComparison.mappedCodes, MonoidHom.comp_apply,
      ← MonoidHom.comp_apply (Truncation.ZeroCohomology.arrowMonoidMap _) _ u]
  rw [code_map, ← e, strict_comp]
  exact (comp_monoidMap _ _ _).symm

lemma like_of_blip {D : DGCat} (p : lexNonnegative.CohomologicallySupported D) {i j : D.Obj}
    (u : (Truncation.zeroCohomology.obj D).bundled.Iso i j) : D.bundled.Isomorphic i j := by
  obtain ⟨x, hx, rx⟩ := Truncation.ZeroCohomology.onClasses_surj u.val
  obtain ⟨y, hy, ry⟩ := Truncation.ZeroCohomology.onClasses_surj u.inv
  exact ⟨{
    val := x
    inv := y
    degree := hx
    inv_degree := hy
    inverse_laws := ⟨Truncation.ZeroCohomology.onClasses_inj p (Morita.Homogeneous.mul (A := D.bundled.underlying) hx hy) (D.bundled.underlying.one_degree j)
        ((Truncation.ZeroCohomology.onClasses_mul x y).trans ((congrArg₂ (fun s t => s ⋄ t) rx ry).trans
          (u.inverse_laws.1.trans Truncation.ZeroCohomology.onClasses_one.symm))),
      Truncation.ZeroCohomology.onClasses_inj p (Morita.Homogeneous.mul (A := D.bundled.underlying) hy hx) (D.bundled.underlying.one_degree i)
        ((Truncation.ZeroCohomology.onClasses_mul y x).trans ((congrArg₂ (fun s t => s ⋄ t) ry rx).trans
          (u.inverse_laws.2.trans Truncation.ZeroCohomology.onClasses_one.symm)))⟩
  }⟩

lemma DiskComparison.like (c : DiskComparison X) {x} {i j : (X.obj x).Obj}
    (e : c.key x i = c.key x j) : (X.obj x).bundled.Isomorphic i j := by
  let a := strict (c.diskComparison.app x)
  have h : ArrowUnit.RepresentsIso (a.obj i) (a.obj j) (1 : ArrowUnit (Cup x).marked.dg) :=
    ArrowUnit.representsIso_one.mpr e
  have ff : QuasiFullyFaithful a :=
    ((dk_strict (c.diskComparison.app x)).mpr (c.weakEquivalence x)).qff
  obtain ⟨_, t, _⟩ := ff.arrowUnit_surj h
  exact like_of_blip (c.weakSegal.cohomologicallySupported x) t.iso

lemma MarkedDiagram.essentiallySurjective (A : MarkedDiagram P) (i : (A.X.obj P.one).Obj) :
    ∃ x, (A.X.obj P.one).bundled.Isomorphic (A.labelLifts.label x) i :=
  have := P.slot
  ⟨(A.data.key _ i).w, A.data.like ((A.labelLifts.single _).trans (LabelledWord.point_w ..))⟩

section

variable {x : J}

abbrev matrixClass {s t : (Pond).Label x} (w : (Cup x).homComplex s t) :
    Truncation.ZeroCohomology.arrowMonoid (Cup x) :=
  Truncation.ZeroCohomology.arrow _ (((Cup x).homComplex s t).cl w
      (((Pond).concentrated _).differential_eq_zero _))

lemma matrixClass_inj {s t : (Pond).Label x} :
    Injective (matrixClass (s := s) (t := t)) := by
  have p := (Pond).concentrated x
  have q : lexNonnegative.Supported (Cup x) :=
    p.mono (by rintro i (rfl : i = 0); exact lexNonnegative.zero)
  intro w v e
  exact q.classOf_inj (p.zeroCone w) (p.zeroCone v) (ArrowMonoid.tag_inj e)

def RepresentsMatrix (s t : (Pond).Label x) (k : Truncation.ZeroCohomology.arrowMonoid (Cup x))
    (M : Matrix ((Pond).idx t) ((Pond).idx s) ℂ) : Prop :=
  ∃ w : (Cup x).homComplex s t, matrixClass w = k ∧ (Pond).matrix w = M

lemma RepresentsMatrix.unique {s t : (Pond).Label x} {k} {M N}
    (m : RepresentsMatrix s t k M) (n : RepresentsMatrix s t k N) : M = N := by
  obtain ⟨w, rfl, rfl⟩ := m
  obtain ⟨v, e, rfl⟩ := n
  rw [matrixClass_inj e]

lemma RepresentsMatrix.cast {s t s' t' : (Pond).Label x} {k M}
    (m : RepresentsMatrix s t k M) (e : s' = s) (f : t' = t) :
    RepresentsMatrix s' t' k (Matrix.of fun j i => M ((Pond).transportIndex f j)
        ((Pond).transportIndex e i)) := by
  cases e; cases f; exact m

open scoped Classical in
lemma RepresentsMatrix.k_one {s t : (Pond).Label x} {k M}
    (m : RepresentsMatrix s t k M) (e : s = t)
    (h : ∀ i j, M ((Pond).transportIndex e j) i = if j = i then 1 else 0) : k = 1 := by
  cases e
  obtain ⟨w, rfl, rfl⟩ := m
  have t : w = (Cup x).unit s := (Pond).matrix_inj (Matrix.ext fun j i =>
    (h i j).trans (by rw [MatrixLabels.matrix_unit,Matrix.one_apply]))
  rw [t]
  exact ArrowMonoid.tag_one _

end

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {r : P.DiskDiagram D X}

lemma SegalComparison.representsMatrix (g : SegalComparison r) {x : J} {i j : (X.obj x).Obj}
    (u : Morita.Cohomology ((X.obj x).homComplex i j)) :
    RepresentsMatrix (r.scalarRealization.label i) (r.scalarRealization.label j)
      (g.actual.data.mappedCodes x (Truncation.ZeroCohomology.arrow _ u))
        (r.scalarRealization.read u) := by
  refine ⟨_, ?_, r.scalarRealization.zeroComparison_projection r.segal u⟩
  rw [DiskComparison.mappedCodes_tag, Truncation.ZeroCohomology.onClasses_eq]
  rfl

lemma SegalComparison.identity (g : SegalComparison r) (x y)
    {t : ArrowUnit (X.obj P.one).marked.dg}
    (s : ArrowUnit.RepresentsIso ((X.map P.stack).obj (r.marks.side x y))
        (r.marks.atWord (x.append y)) t)
    (e : g.actual.data.mappedCodes P.one t.val = 1) :
    t = ArrowUnit.ofIso (r.marks.appendIso x y) := by
  refine g.actual.data.tone_inj P.one s (ArrowUnit.representsIso_ofIso _) (e.trans (Eq.symm ?_))
  exact (g.representsMatrix _).k_one (r.preservesLabels.stitch_key P x y)
    (r.preservesLabels.stitch x y _)

lemma SegalComparison.matrix (g : SegalComparison r) (x y)
    (u : Morita.Cohomology ((X.obj P.one).homComplex (r.marks.atWord x) (r.marks.atWord y)))
    (v : (D.model .lifted).words.hom R x y)
    (h : r.K.monoidMap (Truncation.ZeroCohomology.arrow _ u) = ArrowMonoid.tag v) :
    RepresentsMatrix (P.single x) (P.single y)
      (g.actual.data.mappedCodes P.one (Truncation.ZeroCohomology.arrow _ u))
        ((D.model .lifted).matrices.map v) := by
  have m :=
    (g.representsMatrix u).cast (r.preservesLabels.single x).symm (r.preservesLabels.single y).symm
  exact Eq.mp (congrArg _ (Matrix.ext fun j i => (r.read u v h i j).symm)) m

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

/-! Transport a realization along a marked comparison. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

open MonoidalCategory AnnularWords JetBounds

section
variable {U V W : MarkedDG} {f : U ⟶ V} {g : V ⟶ W} {i j : U.Obj} {n : ℤ}

lemma gapAt_post (hg : QuasiFullyFaithful g) : GapAt n (f ≫ g) i j ↔ GapAt n f i j :=
  ⟨fun h => h.post (Morita.ConeBound.of_bij (g.map.inv_bijective (hg (f.obj i) (f.obj j))))
      fun x => by
    rw [comp_map]; exact g.map.inv_apply _ _,
    fun h => gapAt_comp h (Morita.ConeBound.of_bij (hg _ _))⟩

lemma gapAt_pre (hf : QuasiFullyFaithful f) : GapAt n (f ≫ g) i j ↔ GapAt n g (f.obj i) (f.obj j) :=
  ⟨fun h => (Morita.ConeBound.of_bij (f.map.inv_bijective (hf i j))).post h fun x => by
    exact (comp_map _ _ _).trans (congrArg g.map (f.map.apply_inv _ _)),
    fun h => gapAt_comp (Morita.ConeBound.of_bij (hf _ _)) h⟩

end

abbrev canonicalProduct (C : TensorModel) : C.dg.indexed ⊗ C.dg.indexed ⟶ C.dg.indexed :=
  C.product.markedMap

namespace MarkedDiagram
variable (A)

abbrev unary := (A.X.obj P.one).marked

abbrev binary := (A.X.obj P.two).marked

abbrev splitMap : A.binary ⟶ A.unary ⊗ A.unary := strict (A.X.split P.cut)

abbrev stackMap : A.binary ⟶ A.unary := strict (A.X.map P.stack)

end MarkedDiagram

structure Realization (A : MarkedDiagram P) (C : TensorModel) (f : C.dg.indexed ⟶ A.unary) :
    Prop where
  single (x) : f.obj x = A.labelLifts.label x
  evaluates {x y} (u : C.dg.cohomHom x y) : RepresentsMatrix (P.single x) (P.single y)
    (A.data.mappedCodes P.one (f.monoidMap (ArrowMonoid.tag u))) (C.forgetCoefficients u)
  gap (x y) : GapAt 2 f x y
  pair : ∃ l : C.dg.indexed ⊗ C.dg.indexed ⟶ A.binary,
    (∀ x y, l.obj (x, y) = A.labelLifts.pairLabel x y) ∧
    l ≫ A.splitMap = (f ⊗ₘ f) ∧
    ∃ t, Comparison (l ≫ A.stackMap) (canonicalProduct C ≫ f) t ∧
      ∀ i, A.data.mappedCodes P.one (t i).val = 1

namespace ComponentComparison
variable (A B) (m : A.X ⟶ B.X)

abbrev unary : A.unary ⟶ B.unary := strict (m.app P.one)

abbrev binary : A.binary ⟶ B.binary := strict (m.app P.two)

lemma commutes_stack :
    A.stackMap ≫ unary A B m = binary A B m ≫ B.stackMap := by
  rw [MarkedDiagram.stackMap, unary, binary, MarkedDiagram.stackMap, ← strict_comp, m.natural]
  exact strict_comp ..

lemma commutes_split :
    A.splitMap ≫ (unary A B m ⊗ₘ unary A B m) = binary A B m ≫ B.splitMap := by
  rw [MarkedDiagram.splitMap, unary, binary, MarkedDiagram.splitMap, ← strict_tensor]
  erw [← strict_comp, ← m.split]
  exact strict_comp ..

end ComponentComparison

namespace Realization
open ComponentComparison

variable {C : TensorModel} {f : C.dg.indexed ⟶ A.unary}
variable {m : A.X ⟶ B.X} (a : Aligns A B m)

include a

lemma post (gap : ∀ i j, GapAt 2 (unary A B m) i j) (h : Realization A C f) :
    Realization B C (f ≫ unary A B m) where
  single x := by
    rw [comp_obj, Function.comp_apply, h.single]
    exact a.single x
  evaluates u := by
    rw [comp_monoidMap, unary, a.mappedCodes]
    exact h.evaluates u
  gap x y := gapAt_comp (h.gap x y) (gap _ _)
  pair := by
    obtain ⟨l, hl, e, t, v, s⟩ := h.pair
    have r := v.post (unary A B m)
    rw [assoc, assoc, commutes_stack, ← assoc] at r
    refine ⟨_, ?_, ?_, _, r, fun i => (a.mappedCodes _ _).trans (s i)⟩
    · intro x y
      rw [comp_obj, Function.comp_apply, hl]
      exact a.double x y
    · rw [assoc, ← commutes_split, ← assoc, e, tensorHom_comp_tensorHom]

lemma lift (w : WeakEq m)
    (u : ∀ x, f.obj x = A.labelLifts.label x) (h : Realization B C (f ≫ unary A B m)) :
    Realization A C f :=
  have s : QuasiFullyFaithful (unary A B m) := ((dk_strict _).mpr (w P.one)).qff
  have t : QuasiFullyFaithful (binary A B m) := ((dk_strict _).mpr (w P.two)).qff
  {
    single := u
    evaluates x := by
      have v := h.evaluates x
      rwa [comp_monoidMap, unary, a.mappedCodes] at v
    gap x y := (gapAt_post s).mp (h.gap x y)
    pair := by
      obtain ⟨k, r, e, p, v, q⟩ := h.pair
      obtain ⟨l, d, rfl⟩ := t.lift_exists k (fun i => A.labelLifts.pairLabel i.1 i.2)
        (fun (x, y) => (r x y).trans (a.double x y).symm)
      refine ⟨l, by intros; rw [d], (s.tensor s).cancel ?_ ?_, ?_⟩
      · rintro ⟨x, y⟩
        rw [comp_obj, d, MarkedDG.tensor_obj]
        change A.splitMap.obj (A.labelLifts.pairLabel x y) = (f.obj x, f.obj y)
        rw [u, u]
        exact A.labelLifts.pair x y
      · rw [assoc, commutes_split, ← assoc, e, tensorHom_comp_tensorHom]
      · rw [assoc, ← commutes_stack, ← assoc, ← assoc] at v
        obtain ⟨t, i, j⟩ := s.comparison_lift v
        refine ⟨_, i, fun x => (a.mappedCodes P.one _).symm.trans ?_⟩
        change B.data.mappedCodes _ ((unary A B m).arrowUnit (t x)).val = 1
        rw [j, q]
  }

end Realization

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
