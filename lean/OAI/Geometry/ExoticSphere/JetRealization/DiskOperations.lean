import OAI.CategoryTheory.GroupoidCoefficients.LabelledWords
import OAI.RepresentationTheory.Graded.ScalarDiagram

/-!
Tensor operations on phased words and their rigidity under extraction of individual disk labels.
-/

/-! Marked data for reading binary products. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Classical
open Module

namespace JetRealization
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]

open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

attribute [local instance] DGCat.relativeDK

abbrev PhasedWord := Word .lifted

abbrev diskMatrixLabels (J : Type u) [Category.{v} J] [HasProjections J] :=
  LabelledWord.wordRepresentations .lifted (RepresentationTheory.Graded.SlotSystem.slots J)

structure DiskOperations (J : Type u) [Category.{v} J] [HasProjections J] where
  one : J
  slot : Unique (Slot one)
  zero : J
  empty_slots : IsEmpty (Slot zero)
  two : J
  p : two ⟶ one
  q : two ⟶ one
  cut : Cuts p q
  m : two ⟶ one
  stack : Active m
  η : zero ⟶ one
  active_unit : Active η

namespace DiskOperations

variable (P : DiskOperations J)

abbrev single (x : PhasedWord) : LabelledWord .lifted (Slot P.one) :=
  LabelledWord.point x P.slot.default

abbrev double (x y : PhasedWord) : LabelledWord .lifted (Slot P.two) :=
  LabelledWord.assemble (RepresentationTheory.Graded.SlotSystem.slots J) P.cut (P.single x)
    (P.single y)

def blankObj (Y : SplitDiagram J DGCat) : (Y.obj P.one).Obj :=
  ((Y.unit P.empty_slots).inv ≫ Y.map P.active_unit).obj ()

structure Marks (Y : SplitDiagram J DGCat) where
  atWord (x : PhasedWord) : (Y.obj P.one).Obj
  at_empty : atWord Word.nil = P.blankObj Y
  side (x y : PhasedWord) : (Y.obj P.two).Obj
  pair (x y) : (Y.split P.cut).obj (side x y) = (atWord x, atWord y)
  appendIso (x y) : (Y.obj P.one).bundled.Iso
    ((Y.map P.stack).obj (side x y)) (atWord (x.append y))

theorem stack_key (x y : PhasedWord) :
    (diskMatrixLabels J).tag P.m (P.double x y) = P.single (x.append y) := by
  rw [LabelledWord.tag_active (RepresentationTheory.Graded.SlotSystem.slots J) P.stack
      (P.double x y)]
  refine LabelledWord.ext rfl (fun _ => rfl) fun _ => ?_
  have := P.slot
  exact Subsingleton.elim (α := Slot P.one) ..

structure PreservesLabels {Y : SplitDiagram J DGCat}
    (r : (diskMatrixLabels J).ScalarRealization Y) (m : P.Marks Y) : Prop where
  single (x) : r.label (m.atWord x) = P.single x
  double (x y) : r.label (m.side x y) = P.double x y
  stitch (x y) (e : r.label ((Y.map P.stack).obj (m.side x y)) = r.label (m.atWord (x.append y)))
      (i j) :
    r.read (m.appendIso x y).val ((diskMatrixLabels J).transportIndex e j) i =
      if j = i then 1 else 0

theorem PreservesLabels.stitch_key {Y : SplitDiagram J DGCat}
    {r : (diskMatrixLabels J).ScalarRealization Y} {m : P.Marks Y}
    (t : P.PreservesLabels r m) (x y : PhasedWord) :
    r.label ((Y.map P.stack).obj (m.side x y)) = r.label (m.atWord (x.append y)) := by
  rw [← r.map_label, t.double, t.single, P.stack_key]

universe u' v'

def move {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}
    (h : PreservesCuts F) (s : Unique (Slot (F.obj P.one))) : DiskOperations K where
  one := F.obj P.one
  slot := s
  zero := F.obj P.zero
  empty_slots := h.blank _ P.empty_slots
  two := F.obj P.two
  p := F.map P.p
  q := F.map P.q
  cut := h.cuts P.cut
  m := F.map P.m
  stack := h.active P.stack
  η := F.map P.η
  active_unit := h.active P.active_unit

end DiskOperations

end JetRealization

end

end OAI.Geometry.ExoticSphere

/-! ## Span and rigidity -/

namespace OAI

/-! `LabelledWord` coefficients span the coordinate ring on vertices. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.RepresentationTheory.Graded OAI.CategoryTheory.GroupoidCoefficients
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]

namespace CategoryTheory.GroupoidCoefficients.LabelledWord

theorem spans (h : PhaseMode) (V : Type) :
    MatrixKernel.SpansCoordinates (representation (h := h) (V := V)) := by
  unfold MatrixKernel.SpansCoordinates
  rw [gaugeMatrix_span]
  apply Submodule.span_mono
  rintro _ ⟨i, a, b, rfl⟩
  exact ⟨i, a, b, rfl⟩

theorem wordRepresentations_spans (h : PhaseMode) (L : SlotSystem J) (x : J) :
    MatrixKernel.SpansCoordinates ((wordRepresentations h L).matrixModules x) :=
  spans h (L.slotsAt x)

end CategoryTheory.GroupoidCoefficients.LabelledWord

theorem Geometry.ExoticSphere.JetRealization.disk_spans (x : J) :
    MatrixKernel.SpansCoordinates ((Geometry.ExoticSphere.JetRealization.diskMatrixLabels
          J).matrixModules x) :=
  LabelledWord.wordRepresentations_spans .lifted _ x

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical

namespace Geometry.ExoticSphere.JetRealization.DiskOperations
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords
universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
local notation "Dpal" => diskMatrixLabels J

section
variable (P : DiskOperations J)

abbrev cellCoords := RepresentationTheory.Graded.powers (wordCoordinates .lifted) (Slot P.one)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RationalRep P.cellCoords V)

abbrev cellMat (s t : (Dpal).Label P.one) :=
  ((Dpal).matrixModule s).hom ((Dpal).matrixModule t) ρ

abbrev cellNet := (s t : (Dpal).Label P.one) → Submodule ℂ (P.cellMat ρ s t)

variable {P ρ}

/-- Subspace generated by all entries of a matrix system. -/
def entrySpan (N : P.cellNet ρ) : Submodule ℂ V :=
  Submodule.span ℂ { v | ∃ s t, ∃ u : P.cellMat ρ s t, ∃ i j,
    u ∈ N s t ∧ u.val i j = v }

theorem enters_entrySpan (N : P.cellNet ρ)
    {s t} {u : P.cellMat ρ s t} (h : u ∈ N s t) (i j) :
    u.val i j ∈ entrySpan N :=
  Submodule.subset_span ⟨_, _, u, i, j, h, rfl⟩

structure ScalarStable (N : P.cellNet ρ) : Prop where
  left {r s t} (u : P.cellMat ρ r s) (v : (Dpal).scalarHom s t) (w : P.cellMat ρ r t) :
    u ∈ N r s → w.val = RepresentationTheory.Graded.Entry.left v.val u.val → w ∈ N r t
  right {r s t} (u : P.cellMat ρ s t) (v : (Dpal).scalarHom r s) (w : P.cellMat ρ r t) :
    u ∈ N s t → w.val = RepresentationTheory.Graded.Entry.right v.val u.val → w ∈ N r t
  stack (s t : (Dpal).Label P.two)
      (u : P.cellMat ρ ((Dpal).tag P.p s) ((Dpal).tag P.p t))
      (v : (Dpal).scalarHom ((Dpal).tag P.q s) ((Dpal).tag P.q t))
      (w : P.cellMat ρ ((Dpal).tag P.m s) ((Dpal).tag P.m t)) :
    u ∈ N _ _ →
    (∀ (i : (Dpal).idx t) (j : (Dpal).idx s),
      w.val ((Dpal).col P.m i) ((Dpal).col P.m j) =
        v.val ((Dpal).col P.q i) ((Dpal).col P.q j) •
          u.val ((Dpal).col P.p i) ((Dpal).col P.p j)) →
    w ∈ N _ _

end

def Rigid (P : DiskOperations J) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : RationalRep P.cellCoords V}
    (N : P.cellNet ρ), ScalarStable N →
    ∀ {s t} (u : P.cellMat ρ s t), (∀ i j, u.val i j ∈ entrySpan N) → u ∈ N s t

end Geometry.ExoticSphere.JetRealization.DiskOperations

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical

namespace Geometry.ExoticSphere.JetRealization.FirstDiagonal
open OAI.RepresentationTheory.Algebraic

variable {G : Type} [Group G] {O : CoordinateRing G}

structure TensorLabel (A B C : RepresentationTheory.Graded.MatrixModule O) where
  indices : C.indices ≃ A.indices × B.indices
  matrix_eq (g : G) (i j : C.indices) :
    C.m g i j = A.m g (indices i).1 (indices j).1 * B.m g (indices i).2 (indices j).2

structure DualTensorLabel (A B C : RepresentationTheory.Graded.MatrixModule O) where
  indices : C.indices ≃ A.indices × B.indices
  matrix_eq (g : G) (i j : C.indices) :
    C.m g i j = A.m g⁻¹ (indices j).1 (indices i).1 * B.m g (indices i).2 (indices j).2

variable {A B D S T AD BD : RepresentationTheory.Graded.MatrixModule O}
    (e : TensorLabel A D AD) (f : TensorLabel B D BD)
    (d : DualTensorLabel A S D)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : RationalRep O V}

def tensorId (u : A.hom B ρ) : AD.hom BD ρ :=
  ⟨Matrix.of (fun i j => (1 : Matrix D.indices D.indices ℂ) (f.indices i).2 (e.indices j).2 •
      u.val (f.indices i).1 (e.indices j).1), by
    rw [RepresentationTheory.Graded.MatrixModule.mem_hom]
    intro g
    ext i j
    rw [RepresentationTheory.Graded.Entry.right_apply, RepresentationTheory.Graded.Entry.left_apply,
        ← e.indices.symm.sum_comp,
      ← f.indices.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [RepresentationTheory.Graded.Entry.map_apply, Matrix.of_apply, map_smul, smul_smul,
        e.matrix_eq, f.matrix_eq,
      Equiv.apply_symm_apply]
    have h := congrArg (fun M => M (f.indices i).1 (e.indices j).1)
      ((A.mem_hom _).mp u.property g)
    simp only [RepresentationTheory.Graded.Entry.left_apply,
        RepresentationTheory.Graded.Entry.right_apply,
        RepresentationTheory.Graded.Entry.map_apply] at h
    have k := congrArg (D.m g (f.indices i).2 (e.indices j).2 • ·) h
    simpa [Matrix.one_apply, mul_ite, ite_smul, Finset.smul_sum,
      smul_smul, mul_comm] using k⟩

theorem tensorId_val (u : A.hom B ρ) (i j) :
    (tensorId e f u).val i j = (1 : Matrix D.indices D.indices ℂ) (f.indices i).2 (e.indices j).2 •
      u.val (f.indices i).1 (e.indices j).1 :=
  rfl

def cup : S.scalar AD :=
  ⟨Matrix.of (fun i j =>
      if (d.indices (e.indices i).2).1 = (e.indices i).1 then
        (1 : Matrix S.indices S.indices ℂ) (d.indices (e.indices i).2).2 j else 0), by
    rw [RepresentationTheory.Graded.MatrixModule.mem_scalar]
    intro g
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.indices.symm.sum_comp,
      Fintype.sum_prod_type]
    simp_rw [← d.indices.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, e.matrix_eq, d.matrix_eq, Equiv.apply_symm_apply,
      Matrix.one_apply]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply, A.mul_inv,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp only [eq_comm]⟩

theorem cup_val (i j) :
    (cup e d).val i j =
      if (d.indices (e.indices i).2).1 = (e.indices i).1 then
        (1 : Matrix S.indices S.indices ℂ) (d.indices (e.indices i).2).2 j else 0 :=
  rfl

theorem contract_entry (u : A.hom B ρ) (i : B.indices) (a : A.indices) (k j : S.indices) :
    RepresentationTheory.Graded.Entry.right (cup e d).val (tensorId e f u).val
      (f.indices.symm (i, d.indices.symm (a, k))) j =
      if k = j then u.val i a else 0 := by
  rw [RepresentationTheory.Graded.Entry.right_apply, ← e.indices.symm.sum_comp,
      Fintype.sum_prod_type]
  simp only [tensorId_val, Matrix.one_apply, Equiv.apply_symm_apply,
    ite_smul, zero_smul]
  simp [cup_val, Matrix.one_apply, ite_smul]

theorem exists_extraction (u : A.hom B ρ) (i : B.indices) (a : A.indices) (k : S.indices)
    (j : T.indices) :
    ∃ z : BD.mats T ℂ,
      RepresentationTheory.Graded.Entry.left z (RepresentationTheory.Graded.Entry.right
          (cup e d).val (tensorId e f u).val) =
        Matrix.single j k (u.val i a) := by
  refine ⟨Matrix.single j (f.indices.symm (i, d.indices.symm (a, k))) 1, ?_⟩
  ext j' k'
  by_cases h : j = j'
  · subst j'
    simp [RepresentationTheory.Graded.Entry.left_apply, Matrix.single, ite_smul, contract_entry]
  · simp [RepresentationTheory.Graded.Entry.left_apply, Matrix.single, h]

variable (R : Reductive O)

def reynolds (α : RationalRep O V) (A B : RepresentationTheory.Graded.MatrixModule O) :
    A.mats B V →ₗ[ℂ] A.hom B α :=
  ((A.act B R.toRegularGroup α).project R.mean).codRestrict _
    (R.project_mem (A.act B R.toRegularGroup α))

theorem reynolds_fix (u : A.hom B ρ) :
    reynolds R ρ A B u.val = u :=
  Subtype.ext (R.project_of_mem (A.act B R.toRegularGroup ρ) u.property)

theorem reynolds_left (u : A.hom B ρ) (z : B.mats T ℂ) :
    (reynolds R ρ A T (RepresentationTheory.Graded.Entry.left z u.val)).val =
      RepresentationTheory.Graded.Entry.left (reynolds R (RationalRep.trivial O ℂ) B T z).val
        u.val := by
  have h : (B.act T R.toRegularGroup (RationalRep.trivial O ℂ)).Intertwines
      (A.act T R.toRegularGroup ρ) (RepresentationTheory.Graded.Entry.left.flip u.val) := by
    intro g z
    have hg :
        RepresentationTheory.Graded.MatrixModule.EquiPair (RationalRep.trivial O ℂ) ρ ρ
          (LinearMap.lsmul ℂ V) :=
      fun _ _ _ => map_smul ..
    have e := A.conjugateAction_pair B T hg g z u.val
    rw [u.property g] at e
    exact e.symm
  exact (h.project R.mean z).symm

end Geometry.ExoticSphere.JetRealization.FirstDiagonal

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical

namespace Geometry.ExoticSphere.JetRealization.DiskOperations
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords FirstDiagonal
universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
local notation "pal" => diskMatrixLabels J
local notation "X" => RepresentationTheory.Graded.MatrixLabels.matrixModule pal
local notation "locs" => RepresentationTheory.Graded.SlotSystem.slots J

variable (P : DiskOperations J)

private theorem exists_tensorLabel
    (a s : LabelledWord .lifted (Slot P.one)) :
    ∃ d : (pal).Label P.one, Nonempty (DualTensorLabel (X a) (X s) (X d)) := by
  let := P.slot
  refine ⟨P.single ((dual a.w).append s.w), ⟨(appendEquiv _ _).symm, ?_⟩⟩
  have e (z) (g : Slot P.one → GL2.G) :
      (X z).m g = act (LabelledWord.w z) (g P.slot.default) :=
    (congrArg (X z).m (show g = fun _ => g P.slot.default from funext fun _ =>
      congrArg g (Subsingleton.elim ..))).trans (LabelledWord.gaugeMatrix_constant z _)
  intro g i j
  rw [e, e, e]
  change act ((dual a.w).append s.w) _ _ _ = _
  rw [act_cat, act_dual]
  rfl

private theorem exists_tensorReindexing (s : (pal).Label P.two) :
    ∃ e : TensorLabel (X ((pal).tag P.p s)) (X ((pal).tag P.q s)) (X ((pal).tag P.m s)),
      ∀ i : (pal).idx s, e.indices ((pal).col P.m i) =
        ((pal).col P.p i, (pal).col P.q i) := by
  let := P.slot
  let h := ((pal).shift P.stack s).symm.trans ((pal).splitIndices P.cut s)
  have hh : ∀ i : (pal).idx s, h ((pal).col P.m i) =
      ((pal).col P.p i, (pal).col P.q i) := fun i =>
    congrArg ((pal).splitIndices P.cut s) (((pal).shift P.stack s).symm_apply_apply i)
  refine ⟨⟨h, ?_⟩, hh⟩
  intro g i j
  obtain ⟨i, rfl⟩ := ((pal).col_active P.stack s).2 i
  obtain ⟨j, rfl⟩ := ((pal).col_active P.stack s).2 j
  rw [hh, hh, (pal).m_active P.stack, (pal).m_cuts P.cut]
  have hf : (locs).part P.cut.fst ((locs).pull P.stack g) = g :=
    funext fun _ => congrArg g (@Subsingleton.elim (Slot P.one) _ _ _)
  have hs : (locs).part P.cut.snd ((locs).pull P.stack g) = g :=
    funext fun _ => congrArg g (@Subsingleton.elim (Slot P.one) _ _ _)
  rw [hf, hs]

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : RationalRep P.cellCoords V} {N : P.cellNet ρ}

private theorem stable_tensor (h : ScalarStable N)
    (a b d d' : (pal).Label P.one) :
    ∃ x y : (pal).Label P.one,
      ∃ e : TensorLabel (X a) (X d) (X x),
      ∃ f : TensorLabel (X b) (X d') (X y),
      ∀ (u : P.cellMat ρ a b) (v : (pal).scalarHom d d') (w : P.cellMat ρ x y),
        u ∈ N a b →
        (∀ i j, w.val i j = v.val (f.indices i).2 (e.indices j).2 •
          u.val (f.indices i).1 (e.indices j).1) →
        w ∈ N x y := by
  obtain ⟨s, hs⟩ := LabelledWord.tag_surjective (locs) .lifted P.cut (a, d)
  obtain ⟨t, ht⟩ := LabelledWord.tag_surjective (locs) .lifted P.cut (b, d')
  rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
  rcases Prod.mk.inj ht with ⟨rfl, rfl⟩
  obtain ⟨e, he⟩ := P.exists_tensorReindexing s
  obtain ⟨f, hf⟩ := P.exists_tensorReindexing t
  refine ⟨_, _, e, f, fun u v w hu hw => h.stack s t u v w hu ?_⟩
  intro i j
  rw [hw, he, hf]

private theorem stable_single (h : ScalarStable N) (R : Reductive P.cellCoords)
    (s t : (pal).Label P.one) (i : (X t).indices) (j : (X s).indices)
    {v} (hv : v ∈ entrySpan N) :
    reynolds R ρ (X s) (X t) (Matrix.single i j v) ∈ N s t := by
  change v ∈ (N s t).comap
    (reynolds R ρ (X s) (X t) ∘ₗ Matrix.singleLinearMap ℂ i j)
  refine SetLike.le_def.mp (show entrySpan N ≤ _ from Submodule.span_le.mpr ?_) hv
  rintro _ ⟨a, b, u, k, l, hu, rfl⟩
  change reynolds R ρ (X s) (X t) (Matrix.single i j (u.val k l)) ∈ N s t
  obtain ⟨d, ⟨σ⟩⟩ := P.exists_tensorLabel a s
  obtain ⟨x, y, e, f, ok⟩ := stable_tensor h a b d d
  have h₁ : tensorId e f u ∈ N x y :=
    ok u ⟨1, (RepresentationTheory.Graded.MatrixModule.mem_scalar ..).mpr (by simp)⟩ _ hu (tensorId_val e f u)
  let w : P.cellMat ρ s y :=
    ⟨RepresentationTheory.Graded.Entry.right (cup e σ).val (tensorId e f u).val,
      RepresentationTheory.Graded.MatrixKernel.right_mem (cup e σ).property (tensorId e f u).property⟩
  have hw : w ∈ N s y :=
    h.right _ (cup e σ) w h₁ rfl

  obtain ⟨z, hz⟩ := exists_extraction (T := X t) e f σ u k l j i
  rw [← hz]
  exact h.left w (reynolds R (RationalRep.trivial _ ℂ) (X y) (X t) z) _ hw
    (reynolds_left R w z)

theorem rigid (P : DiskOperations J) : P.Rigid := by
  intro V _ _ ρ N h s t u hu
  let R : Reductive P.cellCoords := LabelledWord.reductive .lifted _
  rw [← reynolds_fix R u, Matrix.matrix_eq_sum_single u.val]
  simp only [map_sum]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    stable_single h R s t _ _ (hu _ _)

end Geometry.ExoticSphere.JetRealization.DiskOperations

end

end OAI
