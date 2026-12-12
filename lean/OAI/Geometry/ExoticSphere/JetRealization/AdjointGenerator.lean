import OAI.Geometry.ExoticSphere.Disk.EquivariantAssembly
import OAI.Geometry.ExoticSphere.Jet.DiskTransport
import OAI.Geometry.ExoticSphere.JetRealization.CycleKernel
import OAI.RepresentationTheory.CurrentAlgebra.AdjointSummand

/-!
Trace contraction with a generating matrix identifies the one-slot coefficient space with the
traceless adjoint representation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical

namespace JetRealization.FirstDiagonal
open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.CurrentAlgebra Skein.EnhancedSewing AnnularWords
  OAI.CategoryTheory.GroupoidCoefficients

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem injective_of_adjoint {ρ : RationalRep (wordCoordinates .lifted) W}
    {f : TracelessMatrix →ₗ[ℂ] W} (hf : adjL.Intertwines ρ f) (h : f ≠ 0) :
    Function.Injective f := by
  have hd : f ∘ₗ basisEquiv.toLinearMap ≠ 0 := fun he => h (LinearMap.ext fun v =>
    let ⟨x, hx⟩ := basisEquiv.surjective v
    hx ▸ LinearMap.congr_fun he x)
  have hk := (weyl _).simple_injective _ (hf.comp maps_unpackL) hd
  intro x y e
  obtain ⟨x, rfl⟩ := basisEquiv.surjective x
  obtain ⟨y, rfl⟩ := basisEquiv.surjective y
  exact congrArg basisEquiv (hk e)

/-- The residual reflection on the singleton. -/
theorem schur_reflection {ρ : RationalRep (wordCoordinates .lifted) W}
    {f : TracelessMatrix ≃ₗ[ℂ] W} (hf : adjL.Intertwines ρ f.toLinearMap)
    (l : W →ₗ[ℂ] W) (hl : ρ.Intertwines ρ l) (hs : Function.Involutive l) :
    ∃ c : ℂ, c * c = 1 ∧ ∀ w, l w = c • w := by
  let e := basisEquiv.trans f
  have he : (simple (adjointDiffOne _)).Intertwines ρ e.toLinearMap := hf.comp maps_unpackL
  obtain ⟨c, hc⟩ := (weyl _).schur (he.symm.comp (hl.comp he))
  have h w : l w = c • w := by
    obtain ⟨x, rfl⟩ := e.surjective w
    rw [← map_smul]
    exact e.symm_apply_eq.mp (LinearMap.congr_fun hc x)
  have hw : e 1 ≠ 0 := (map_ne_zero_iff _ e.injective).mpr one_ne_zero
  refine ⟨c, smul_left_injective ℂ hw ?_, h⟩
  dsimp only
  rw [one_smul, ← smul_smul, ← h, ← h, hs]

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
variable (P : DiskOperations J)
local notation "Pal" => diskMatrixLabels J

private abbrev vacuumLabel := P.single Word.nil

private abbrev dualLabel := P.single JetBounds.dualPair

private abbrev vacuumIndex : (Pal).idx (vacuumLabel P) := Fin.elim0

private theorem vacuumIndex_unique (i j : (Pal).idx (vacuumLabel P)) : i = j :=
  funext fun a => Fin.elim0 a

private theorem vacuumLabel_matrix (g : G) :
    ((Pal).matrixModule (vacuumLabel P)).m (fun _ => g) = 1 := by
  refine (LabelledWord.gaugeMatrix_constant (vacuumLabel P) g).trans ?_
  refine Matrix.ext fun i j => ?_
  have hij : i = j := vacuumIndex_unique P i j
  subst i
  simp only [Matrix.one_apply_eq]
  change act Word.nil g j j = 1
  rw [act_blank]
  exact Matrix.one_apply_eq ..

variable {P}
variable {ρ : RationalRep P.cellCoords W}

structure AdjointGenerator (P : DiskOperations J) (ρ : RationalRep P.cellCoords W) where
  generator : P.cellMat ρ (P.single Word.nil) (P.single JetBounds.dualPair)
  ne_zero : generator ≠ 0
  factors (x : PhasedWord) (u : P.cellMat ρ (P.single Word.nil) (P.single x)) :
    ∃ A : ((Pal).matrixModule (P.single JetBounds.dualPair)).mats ((Pal).matrixModule (P.single x)) ℂ,
      u.val = RepresentationTheory.Graded.Entry.left A generator.val
  vacuum_eq_zero (u : P.cellMat ρ (P.single Word.nil) (P.single Word.nil)) : u = 0

namespace AdjointGenerator
variable (s : AdjointGenerator P ρ)

/-- First, the entries span. -/
private theorem generator_span (S : Submodule ℂ W) (h : ∀ i j, s.generator.val i j ∈ S) (w : W) :
    w ∈ S := by
  have hh (a : LabelledWord .lifted (Slot P.one)) (u : P.cellMat ρ (vacuumLabel P) a) (i j) :
      u.val i j ∈ S := by
    have : ∃ x, P.single x = a := by
      let := P.slot
      exact ⟨a.w, LabelledWord.ext rfl (fun _ => rfl) (fun _ => Subsingleton.elim
            (α := Slot P.one) ..)⟩

    obtain ⟨x, rfl⟩ := this
    obtain ⟨A, hu⟩ := s.factors x u
    rw [hu, RepresentationTheory.Graded.Entry.left_apply]
    exact S.sum_mem fun _ _ => S.smul_mem _ (h ..)
  have hR :=
    (disk_spans P.one).rows (LabelledWord.reductive .lifted _) ((Pal).matrixModule (vacuumLabel P))
      ρ
  let p := fun A : Matrix Unit ((Pal).idx (vacuumLabel P)) W => A () (vacuumIndex P) ∈ S
  change p (Matrix.of (fun _ _ => w))
  refine hR.induction (p := p) _ (S.zero_mem) (fun _ _ => S.add_mem) ?_
  intro a u f
  change RepresentationTheory.Graded.Entry.left f u.val _ _ ∈ S
  rw [RepresentationTheory.Graded.Entry.left_apply]
  exact S.sum_mem fun _ _ => S.smul_mem _ (hh a u ..)

private theorem not_all_zero (hall : ∀ i j, s.generator.val i j = 0) : False :=
  s.ne_zero (Subtype.ext (Matrix.ext hall))

include s in
private theorem fixed_eq_zero (w : W) (hw : ∀ g : G, ρ (fun _ => g) w = w) : w = 0 := by
  let a : P.cellMat ρ (vacuumLabel P) (vacuumLabel P) :=
    ⟨Matrix.of (fun _ _ => w), by
      rw [RepresentationTheory.Graded.MatrixModule.mem_hom]
      intro g
      have : ∃ k : G, (fun _ => k) = g := by
        let := P.slot
        exact ⟨g P.slot.default, funext fun i =>
          congrArg g (Subsingleton.elim (α := Slot P.one) ..)⟩
      rcases this with ⟨k, rfl⟩
      rw [vacuumLabel_matrix, RepresentationTheory.Graded.Entry.left_one,
          RepresentationTheory.Graded.Entry.right_one]
      exact Matrix.ext fun _ _ => (hw _).symm⟩
  exact congrArg (fun m => m.val (vacuumIndex P) (vacuumIndex P)) (s.vacuum_eq_zero a)

/-- Contract using the trace matrix pairing. -/
private def traceContraction : M →ₗ[ℂ] W :=
  ∑ i : BasisIndex, ∑ j : BasisIndex,
    (Matrix.entryLinearMap ℂ ℂ j i).smulRight (s.generator.val (pairIndexEquiv (i, j))
        (vacuumIndex P))

private theorem traceContraction_apply (X : M) :
    s.traceContraction X = ∑ i : BasisIndex, ∑ j : BasisIndex,
        X j i • s.generator.val (pairIndexEquiv (i, j)) (vacuumIndex P) := by
  simp only [traceContraction, LinearMap.sum_apply]
  rfl

private theorem traceContraction_single (a b : BasisIndex) :
    s.traceContraction (Matrix.single b a 1) = s.generator.val (pairIndexEquiv (a, b))
      (vacuumIndex P) := by
  simp [traceContraction_apply, Matrix.single_apply, ite_and, ite_smul]

private theorem generator_equivariant (g : G) (i j : BasisIndex) :
    ρ (fun _ => g) (s.generator.val (pairIndexEquiv (i, j)) (vacuumIndex P)) =
      ∑ a : BasisIndex, ∑ b : BasisIndex,
        (g.inv i a * g.val b j) • s.generator.val (pairIndexEquiv (a, b)) (vacuumIndex P) := by
  have h := RepresentationTheory.Graded.MatrixKernel.mem_hom.mp s.generator.property (fun _ => g)
  rw [vacuumLabel_matrix, RepresentationTheory.Graded.Entry.right_one] at h
  have hp : ((Pal).matrixModule (dualLabel P)).m ((fun _ => g)⁻¹) = act JetBounds.dualPair g⁻¹ :=
    LabelledWord.gaugeMatrix_constant (dualLabel P) _
  rw [hp] at h
  refine (congrArg (fun x => x (pairIndexEquiv (i, j)) (vacuumIndex P)) h).trans ?_
  rw [RepresentationTheory.Graded.Entry.left_apply]
  change (∑ b : JetBounds.dualPair.cols, act JetBounds.dualPair g⁻¹ (pairIndexEquiv (i, j)) b •
      s.generator.val b (vacuumIndex P)) = _
  rw [← Equiv.sum_comp pairIndexEquiv, Fintype.sum_prod_type]
  simp only [pair_act]
  rfl

private theorem traceContraction_action (g : G) (X : M) :
    ρ (fun _ => g) (s.traceContraction X) = s.traceContraction (Ad g X) := by
  rw [traceContraction_apply, traceContraction_apply]
  simp only [map_sum, map_smul, generator_equivariant, Finset.smul_sum, smul_smul]

  have h {I : Type} [Fintype I] (f : I → I → I → I → W) :
      ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    have : (∑ x : I × I, ∑ y : I × I, f x.1 x.2 y.1 y.2) =
        ∑ y : I × I, ∑ x : I × I, f x.1 x.2 y.1 y.2 := Finset.sum_comm
    simpa only [Fintype.sum_prod_type] using this
  rw [h]
  simp only [Ad_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm (X _ _) (g.inv _ _), mul_comm _ (g.val _ _),
    mul_comm (g.inv _ _) (X _ _), ← mul_assoc]

private theorem traceContraction_one : s.traceContraction 1 = 0 :=
  s.fixed_eq_zero _ fun g => by rw [traceContraction_action, map_one]

private theorem traceContraction_tracelessPart (X : M) :
    s.traceContraction (tracelessPart X).val = s.traceContraction X := by
  change s.traceContraction (X - (1/2 : ℂ) • X.trace • (1 : M)) = _
  rw [map_sub, map_smul, map_smul, traceContraction_one, smul_zero, smul_zero, sub_zero]

include s in

theorem equiv_adjoint :
    ∃ f : TracelessMatrix ≃ₗ[ℂ] W, ∀ (g : G) (v : TracelessMatrix), f (adj g v) =
      ρ (fun _ => g) (f v) := by
  let f := s.traceContraction ∘ₗ traceless.subtype
  have hk (i j) : s.generator.val i j ∈ f.range := by
    obtain ⟨⟨a, b⟩, rfl⟩ := pairIndexEquiv.surjective i
    rw [vacuumIndex_unique P j (vacuumIndex P)]
    exact ⟨tracelessPart (Matrix.single b a 1), (s.traceContraction_tracelessPart _).trans
        (s.traceContraction_single a b)⟩
  have hf : f ≠ 0 := by
    intro h
    rw [h, LinearMap.range_zero] at hk
    exact s.not_all_zero hk
  let σ : RationalRep (wordCoordinates .lifted) W :=
    ρ.along { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
      (IsRegular.pi fun _ => IsRegular.id)
  have h : adjL.Intertwines σ f := fun g v => (s.traceContraction_action g v.val).symm
  refine ⟨LinearEquiv.ofBijective f ⟨injective_of_adjoint h hf, ?_⟩, h⟩
  exact s.generator_span f.range hk

end AdjointGenerator
end JetRealization.FirstDiagonal

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections
local notation "P" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

namespace CycleKernel

variable {p} {i : Degree} (A : CycleKernel p i)
variable {W : Type} [AddCommGroup W] [Module ℂ W]

section

variable {ρ : RationalRep (coordinateAlgebra x) W} {d : A.carrier x →ₗ[ℂ] W}
variable (g : RepresentationTheory.Graded.InducedAction (A.action x) ρ d)
variable {s t u : (P).Label x}

/-- Cycles as invariant matrices under a diagonal representation. -/
def matrixEquiv (g : RepresentationTheory.Graded.InducedAction (A.action x) ρ d)
    (s t : (P).Label x) :
    HomCycles p x i s t ≃ₗ[ℂ] ((P).matrixModule s).hom ((P).matrixModule t) ρ :=
  ((A.realization x).matrixEquiv s t).trans (g.matrix ((P).matrixModule s) ((P).matrixModule t))

lemma matrixEquiv_val (m : HomCycles p x i s t) :
    (A.matrixEquiv g s t m).val = RepresentationTheory.Graded.Entry.map d
      ((A.realization x).matrix s t m) :=
  rfl

lemma matrixEquiv_left (m : ScalarIntertwiner ((P).matrixModules x) t u) (v : HomCycles p x i s t) :
    (A.matrixEquiv g s u ((cycleBimodule p x i).left m v)).val =
      RepresentationTheory.Graded.Entry.left m.val (A.matrixEquiv g s t v).val := by
  rw [A.matrixEquiv_val, A.matrixEquiv_val, (A.realization x).matrix_left,
      RepresentationTheory.Graded.Entry.map_left]

lemma matrixEquiv_right (m : ScalarIntertwiner ((P).matrixModules x) s t)
    (v : HomCycles p x i t u) :
    (A.matrixEquiv g s u ((cycleBimodule p x i).right m v)).val =
      RepresentationTheory.Graded.Entry.right m.val (A.matrixEquiv g t u v).val := by
  rw [A.matrixEquiv_val, A.matrixEquiv_val, (A.realization x).matrix_right,
      RepresentationTheory.Graded.Entry.map_right]

end

lemma nonempty_adjointGenerator (F : CycleKernel p firstDegree)
    {ρ : RationalRep (coordinateAlgebra R.one) W}
    {d : F.carrier R.one →ₗ[ℂ] W} (g : RepresentationTheory.Graded.InducedAction
        (F.action R.one) ρ d) :
    Nonempty (AdjointGenerator R ρ) := by
  let w := R.single Word.nil
  let j := R.single JetBounds.dualPair
  obtain ⟨z, hz⟩ :=
    (GradedCycles.classMap_bijective (p.supported R.one w j) noIncoming_firstDegree).2
    ⟨p.firstGenerator.generator, p.firstGenerator.generator_degree⟩
  have vz : (GradedCycles.classMap z).val = p.firstGenerator.generator := congrArg Subtype.val hz
  refine ⟨⟨F.matrixEquiv g w j z, ?_, ?_, ?_⟩⟩
  · rw [Ne, map_eq_zero_iff _ (F.matrixEquiv g w j).injective]
    intro e
    apply p.firstGenerator.generator_ne_zero
    rw [← vz, e, map_zero]
    rfl
  · intro x u
    obtain ⟨v, rfl⟩ := (F.matrixEquiv g w (R.single x)).surjective u
    obtain ⟨a, ga, ea⟩ :=
      p.firstGenerator.factors x (GradedCycles.classMap v).val (GradedCycles.classMap v).property
    obtain ⟨b, hb⟩ :=
      (GradedCycles.classMap_bijective (p.supported R.one j (R.single x)) noIncoming_zero).2 ⟨a, ga⟩
    obtain ⟨m, rfl⟩ := (scalarCycle p R.one j (R.single x)).surjective b
    rw [← vz, ← show (GradedCycles.classMap (scalarCycle p R.one j (R.single x) m)).val = a from
      congrArg Subtype.val hb] at ea
    have hv : (cycleBimodule p R.one firstDegree).left m z = v :=
      (GradedCycles.classMap_bijective (p.supported R.one w (R.single x)) noIncoming_firstDegree).1 (Subtype.ext ea)
    subst v
    exact ⟨m.val, F.matrixEquiv_left g m z⟩
  · intro u
    obtain ⟨v, rfl⟩ := (F.matrixEquiv g w w).surjective u
    have hv : v = 0 := by
      apply (GradedCycles.classMap_bijective (p.supported R.one w w) noIncoming_firstDegree).1
      rw [map_zero]
      refine Subtype.ext (by_contra fun n => ?_)
      exact (by decide : firstDegree ≠ 0)
        (p.firstGenerator.unit firstDegree (GradedCycles.classMap v).val (GradedCycles.classMap v).property n)
    rw [hv, map_zero]

end CycleKernel
end JetRealization.FirstDiagonal
end

/-! Assemble the first weights. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections

local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

open OAI.RepresentationTheory.CurrentAlgebra OAI.RepresentationTheory.Algebraic.GL2
  Disk.EquivariantModules

abbrev regularGroup : RegularGroup (wordCoordinates .lifted) := regularCoord _

lemma degreeZeroKernel_push (h : Active f) (v : coordinateAlgebra x) :
    (degreeZeroKernel p).activeMap h v = push _ h v :=
  ev_ext fun g => degreeZeroKernel_activeMap p h g v

lemma degreeZeroKernel_fill (c : Cuts l r) (v : coordinateAlgebra a) (w : coordinateAlgebra b) :
    (degreeZeroKernel p).join (degreeZeroKernel p) noIncoming_zero c v w =
      fill _ c.fst v * fill _ c.snd w := by
  apply ev_ext
  intro g
  rw [map_mul]
  exact degreeZeroKernel_join p c g v w

variable {p}

namespace CycleKernel

variable (F : CycleKernel p firstDegree)

def firstOrderSystem : EquivariantDiagram regularGroup F.carrier where
  act := F.action
  map h := F.activeMap h
  join c := F.join (degreeZeroKernel p) noIncoming_firstDegree c
  map_id _ := F.activeMap_id
  map_comp hf hg := F.activeMap_comp hf hg
  map_act h g k := F.activeMap_equivariant h (g, k)
  join_act c g k v φ := (F.join_action (degreeZeroKernel p) noIncoming_firstDegree c (g, k) v φ).symm
  natural cx cy hf hl hm el em k φ := by
    rw [← degreeZeroKernel_push p]
    exact F.natural (degreeZeroKernel p) noIncoming_firstDegree cx cy hf hl hm el em k φ
  unit c h := F.degreeZeroKernel_join_empty noIncoming_firstDegree c h
  assoc d e f g e₁ e₂ e₃ k φ ψ := by
    rw [← degreeZeroKernel_fill p e]
    exact F.assoc (degreeZeroKernel p) noIncoming_firstDegree d e f g e₁ e₂ e₃ k φ ψ

lemma linear : F.firstOrderSystem.Linear where
  subsingleton_empty h := F.subsingleton_empty h
  bijective c := F.joins_bijective (degreeZeroKernel p) c

lemma inverts_reparametrizations : F.firstOrderSystem.TwistedStable :=
  fun x _ q => F.activeMap_bijective noIncoming_firstDegree _
    (Jet.MarkedComparison.prismMap_moon_bij x q)

end CycleKernel

abbrev adjointFamily (x : Dsk) : RationalRep (coordinateAlgebra x) (Slot x → TracelessMatrix) :=
  pointwise adjL x

structure AdjointComparison (F : CycleKernel p firstDegree) where
  reflectionSign : ReflectionSign
  adjointMap (x : Dsk) : F.carrier x →ₗ[ℂ] (Slot x → TracelessMatrix)
  inducedAction (x : Dsk) : RepresentationTheory.Graded.InducedAction (F.action x) (adjointFamily x) (adjointMap x)
  natural {x y : Dsk} {f : x ⟶ y} [Fintype (Slot x)] (h : Active f) (v : F.carrier x) (j : Slot y) :
    adjointMap y (F.activeMap h v) j =
      ∑ i : Slot x, if (Loc).targetSlot h i = j then (reflectionTwist diskReflections reflectionSign).val f • adjointMap x v i else 0
  split_left {x a b : Dsk} {l : x ⟶ a} {r : x ⟶ b} (c : Cuts l r)
      (v : F.carrier a) (φ : coordinateAlgebra b) :
    (Loc).part c.fst (adjointMap x (F.join (degreeZeroKernel p) noIncoming_firstDegree c v φ)) =
      ev 1 φ • adjointMap a v
  split_right {x a b : Dsk} {l : x ⟶ a} {r : x ⟶ b} (c : Cuts l r)
      (v : F.carrier a) (φ : coordinateAlgebra b) :
    (Loc).part c.snd (adjointMap x (F.join (degreeZeroKernel p) noIncoming_firstDegree c v φ)) = 0

private lemma inducedAction_of_equiv {K Y W : Type}
    [AddCommGroup K] [Module ℂ K] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {κ : RationalRep ((coordinateAlgebra x).prod (coordinateAlgebra x)) K}
      {α : RationalRep (coordinateAlgebra x) Y} {β : RationalRep (coordinateAlgebra x) W}
    {d : K →ₗ[ℂ] Y} (h : RepresentationTheory.Graded.InducedAction κ α d) {E : Y ≃ₗ[ℂ] W}
      (he : α.Intertwines β E.toLinearMap) :
    RepresentationTheory.Graded.InducedAction κ β (E.toLinearMap.comp d) where
  intertwinesAlong g v := (congrArg E (h.diag g v)).trans (he g (d v))
  detect k hk := h.detect k fun g => (map_eq_zero_iff _ E.injective).mp (hk g)
  lift _ hf := by
    obtain ⟨k, hk⟩ := h.lift _ (hf.map E.symm.toLinearMap)
    exact ⟨k, fun g => (congrArg E (hk g)).trans (E.apply_symm_apply _)⟩

namespace CycleKernel
variable (F : CycleKernel p firstDegree)

lemma nonempty_adjointComparison : Nonempty (AdjointComparison F) := by
  obtain ⟨t, h⟩ := twistedAssembly F.firstOrderSystem F.inverts_reparametrizations
  obtain ⟨r⟩ := h F.linear R.one R.slot
  obtain ⟨s⟩ := F.nonempty_adjointGenerator (t.invariantProjection R.one).equivariantExtension
  obtain ⟨E, hE⟩ := s.equiv_adjoint
  have hf : adjL.Intertwines (diagonalRep F.firstOrderSystem R.one) E.toLinearMap := hE
  obtain ⟨c, sq, tilt⟩ := schur_reflection hf (t.flip R.one)
    (fun g v => t.flip_act R.one (fun _ => g) v) (t.flip_involutive R.one)
  let T (x : Dsk) := LinearEquiv.piCongrRight (fun _ : Slot x => E.symm)
  refine ⟨{
    reflectionSign := ⟨c, sq⟩
    adjointMap := fun x => (T x).toLinearMap.comp (r.read x)
    inducedAction := fun x => inducedAction_of_equiv (r.equivariantExtension x)
      (fun g v => funext fun i => hf.symm (g i) (v i))
    natural := ?_
    split_left := ?_
    split_right := ?_ }⟩
  · intro x y f _ hf v j
    change E.symm (r.read y (F.firstOrderSystem.map hf v) j) =
      ∑ i : Slot x, if (Loc).targetSlot hf i = j then
        (if ReflectionContexts.flip f then c else 1) • E.symm (r.read x v i) else 0
    rw [r.map hf, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split
    · rw [tilt]
      cases ReflectionContexts.flip f <;> simp
    · rw [map_zero]
  · intro x a b l q c v φ
    exact funext fun i => (congrArg E.symm (r.fst c v φ i)).trans (map_smul _ _ _)
  · intro x a b l q c v φ
    exact funext fun i => (congrArg E.symm (r.snd c v φ i)).trans (map_zero _)

end CycleKernel
end JetRealization.FirstDiagonal

end

end OAI.Geometry.ExoticSphere
