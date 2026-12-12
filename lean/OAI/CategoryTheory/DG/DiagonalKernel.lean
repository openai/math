import OAI.CategoryTheory.DG.DiagonalDiagram
import OAI.CategoryTheory.DG.LabelReflection
import OAI.CategoryTheory.DG.RepDiagram
import OAI.CategoryTheory.DG.TotalKernel.Birepresentability

/-!
The diagonal bimodule gives a kernel diagram. A common model for a birepresentable kernel compares
it with the diagonal.
-/

/-! ## The diagonal kernel `SplitDiagram` -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

attribute [local instance] DGCat.relativeDK

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

namespace DGCat

variable {A B : DG.DGCat}

def opUnopMap (f : A ⟶ opp.obj B) : opp.obj A ⟶ B :=
  opp.map f ≫ oppSquare.inv.app B

def unopOpMap (f : opp.obj A ⟶ B) : A ⟶ opp.obj B :=
  oppSquare.hom.app A ≫ opp.map f

lemma dk_opUnopMap (f : A ⟶ opp.obj B) :
    DKEquivalence (opUnopMap f) ↔ DKEquivalence f :=
  (WeakEq.left (f := opp.map f) (WeakEq.iso (oppSquare.inv.app B))).trans (dk_opp_iff f)

lemma dk_unopOpMap (f : opp.obj A ⟶ B) :
    DKEquivalence (unopOpMap f) ↔ DKEquivalence f :=
  (WeakEq.right (g := opp.map f) (WeakEq.iso (oppSquare.hom.app A))).trans (dk_opp_iff f)

end DGCat

namespace SplitDiagram
open Functor.OplaxMonoidal

private def componentIso {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {X Y : SplitDiagram J C} (e : ∀ i, X.obj i ≅ Y.obj i)
    (h : X.splitData.Coherent Y.splitData (fun i => (e i).hom)) : X ≅ Y := by
  let f : X ⟶ Y := ⟨_, h.natural, h.unit, h.split⟩
  have : IsIso f := SplitDiagram.iso_of_pointwise fun i => (e i).isIso_hom
  have ha (i : J) : (inv f).app i = (e i).inv := by
    apply (cancel_epi (e i).hom).mp
    rw [Iso.hom_inv_id]
    exact congrArg (fun k => Hom.app k i) (IsIso.hom_inv_id f)
  have k : Y.splitData.Coherent X.splitData (fun i => (e i).inv) :=
    funext ha ▸ (inv f).coherent
  exact
    { hom := f
      inv := ⟨_, k.natural, k.unit, k.split⟩
      hom_inv_id := Hom.ext (funext fun i => (e i).hom_inv_id)
      inv_hom_id := Hom.ext (funext fun i => (e i).inv_hom_id) }

abbrev opp (A : SplitDiagram J DG.DGCat) := (post J DGCat.opp).obj A

variable {A B : SplitDiagram J DG.DGCat}

abbrev Hom.opp (f : A ⟶ B) : A.opp ⟶ B.opp := (post J DGCat.opp).map f

private def identityInvolution : CutInvolution J := ⟨𝟭 _, PreservesCuts.id _, rfl⟩

def doubleOpp (A : SplitDiagram J DG.DGCat) : A ≅ A.opp.opp :=

  componentIso (fun i => DGCat.oppSquare.app (A.obj i))
    (DGCat.opInvolution.diagramStep identityInvolution A).coherent

def Hom.transposeOpp (f : A ⟶ B.opp) : A.opp ⟶ B :=
  f.opp ≫ (doubleOpp B).inv

def Hom.transposeOpp' (f : A.opp ⟶ B) : A ⟶ B.opp :=
  (doubleOpp A).hom ≫ f.opp

lemma weakEq_transposeOpp (f : A ⟶ B.opp) :
    WeakEq f.transposeOpp ↔ WeakEq f :=
  forall_congr' fun i => DGCat.dk_opUnopMap (f.app i)

lemma weakEq_transposeOpp' (f : A.opp ⟶ B) :
    WeakEq f.transposeOpp' ↔ WeakEq f :=
  forall_congr' fun i => DGCat.dk_unopOpMap (f.app i)

end SplitDiagram

namespace RepDiagram

open TotalRepOver

variable {D : Type*} [Category* D]
  {Q : D ⥤ DG.DGCat} {X Y : TotalRepOver Q}

private lemma exists_homOver {u : X.base ⟶ Y.base}
    (f : X ⟶ Y) (h : f.base = u) : ∃ a : HomOver X Y u, toArrow a = f := by
  subst u
  exact ⟨f.hom, rfl⟩

/-- Build an `IsoOver` with prescribed forward arrow. -/
def IsoOver.ofHom (e : X.base ≅ Y.base)
    (f : HomOver X Y e.hom) (h : IsIso (toArrow f)) :
    IsoOver X Y e := by
  have r := exists_homOver (u := e.inv) (CategoryTheory.inv (toArrow f))
    (by
      apply (cancel_epi e.hom).mp
      rw [Iso.hom_inv_id]
      exact congrArg TotalRepOver.Hom.base (IsIso.hom_inv_id (toArrow f)))
  exact
    { hom := f
      inv := r.choose
      left := by rw [r.choose_spec, IsIso.hom_inv_id]
      right := by rw [r.choose_spec, IsIso.inv_hom_id] }

end RepDiagram

/-- `RepDiagram` of kernels on two bases. -/
abbrev KernelDiagram (A B : SplitDiagram J DG.DGCat) :=
  RepDiagram (tensor DG.DGCat) (A.zip B)

namespace SplitDiagram
open TotalKernel

variable {A B : SplitDiagram J DG.DGCat}

private def diagonalSheet (A : SplitDiagram J DG.DGCat) :
    RepDiagram.StructureMaps (Q := tensor DG.DGCat) (A.zip A.opp).splitData
      (fun i => TotalKernel.diagonal (A.obj i)) where
  map hf := (diag.map (A.map hf)).hom
  unit he := RepDiagram.IsoOver.ofHom _ (diagFormula.unitMap (A.unit he).hom).hom (by
    change IsIso (diagFormula.unitMap (A.unit he).hom)
    rw [diagFormula.unitMap_eq]
    infer_instance)
  split c := (diagFormula.splitMap (A.split c)).hom

private theorem diagonalSheet_splitData (A : SplitDiagram J DG.DGCat) :
    A.diagonalSheet.total = ((post J diag).obj A).splitData := by
  apply SplitData.ext
  · intros; rfl
  · intro _ he
    change diagFormula.unitMap _ = _
    rw [diagFormula.unitMap_eq]
    rfl
  · intro _ _ _ _ _ c
    change diagFormula.splitMap _ = _
    rw [diagFormula.splitMap_eq]
    rfl

def diagonal (A : SplitDiagram J DG.DGCat) : KernelDiagram A A.opp :=
  ⟨_, A.diagonalSheet, by rw [diagonalSheet_splitData]; exact laws _⟩

theorem diagonal_splitData (A : SplitDiagram J DG.DGCat) :
    A.diagonal.total.splitData = ((post J diag).obj A).splitData :=
  diagonalSheet_splitData A

/-- Constructor switching between postcomposition variance. -/
def asDiagonal {X : SplitDiagram J TotalKernel} (f : X ⟶ (post J diag).obj B) :
    X ⟶ B.diagonal.total := by
  have h : X.splitData.Coherent B.diagonal.total.splitData f.app := by
    rw [diagonal_splitData]
    exact f.coherent
  exact ⟨f.app, h.natural, h.unit, h.split⟩

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open TotalRepOver

attribute [local instance] DGCat.relativeDK

namespace TotalKernel

variable {X Y : TotalKernel}

lemma dkEquivalence_iso (f : X ⟶ Y) [IsIso f] : DKEquivalence f where
  fst := WeakEq.iso (((TotalRepOver.π (tensor DG.DGCat)) ⋙ CategoryTheory.Prod.fst DG.DGCat DG.DGCat).map f)
  snd := WeakEq.iso (((TotalRepOver.π (tensor DG.DGCat)) ⋙ CategoryTheory.Prod.snd DG.DGCat DG.DGCat).map f)
  quasi := FiberQuasi.ofIso f

end TotalKernel

open TotalKernel

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J] {A B : SplitDiagram J DG.DGCat}

structure TotalKernel.BirepresentableDiagram (K : SplitDiagram J TotalKernel) : Prop where
  split {i j k : J} {p : i ⟶ j} {q : i ⟶ k} (c : Cuts p q) : FiberQuasi (K.split c)
  birepresentable (x : J) : (K.obj x).Birepresentable
  preservesBiuniversal {x y : J} {f : x ⟶ y} (hf : Active f) : PreservesBiuniversal (K.map hf)

lemma TotalKernel.BirepresentableDiagram.pre {K L : SplitDiagram J TotalKernel}
    (h : BirepresentableDiagram L) (f : K ⟶ L)
    (p : ∀ x, DKEquivalence (f.app x)) : BirepresentableDiagram K where
  split c := by
    have b (x : J) : FiberQuasi (f.app x) := (p x).quasi
    apply ((b _).tensor (b _)).cancel
    rw [← f.split]
    exact (b _).comp (h.split c)
  birepresentable x := (p x).birepresentable.mp (h.birepresentable x)
  preservesBiuniversal hf := by
    apply (p _).post.mp
    rw [f.natural]
    exact (p _).preservesBiuniversal.comp (h.preservesBiuniversal hf)

lemma TotalKernel.BirepresentableDiagram.dkEquivalence_split {K : KernelDiagram A B}
    (h : BirepresentableDiagram K.total)
    (a : A.Segal) (b : B.Segal)
    {i j k : J} {p : i ⟶ j} {q : i ⟶ k} (c : Cuts p q) :
    DKEquivalence (K.total.split c) :=
  ⟨a c, b c, h.split c⟩

namespace KernelDiagram

structure CommonModel (K : KernelDiagram A B) where
  T : SplitDiagram J DG.DGCat
  leftMap : A ⟶ T
  rightMap : B.opp ⟶ T
  weakEq_leftMap : WeakEq leftMap
  weakEq_rightMap : WeakEq rightMap
  resolution : KernelDiagram A B
  toOriginal : resolution ⟶ K
  toDiagonal : resolution.Hom T.diagonal (leftMap.zip rightMap.transposeOpp')
  toOriginal_quasi (x : J) : WeakEq (toOriginal.app x)
  toDiagonal_quasi (x : J) : WeakEq (toDiagonal.app x)

end KernelDiagram

end

end OAI.CategoryTheory.DG
