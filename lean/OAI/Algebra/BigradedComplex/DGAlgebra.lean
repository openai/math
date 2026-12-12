import Mathlib.LinearAlgebra.Dimension.LinearMap
import OAI.Algebra.BigradedComplex.Complex

/-!
Graded module actions and products descend to cohomology. A differential on a free basis extends by
the graded Leibniz rule.
-/

/-! ## Differential graded modules -/

namespace OAI.Algebra.BigradedComplex

noncomputable section
variable {k A B M N P : Type*} [Field k] [Ring A] [Ring B] [_root_.Algebra k A] [_root_.Algebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

variable (k A) in
structure DGAlgebra extends Complex k A where
  one_mem : 1 ∈ toGrading.component 0
  mul_mem : ∀ ⦃i j x y⦄, x ∈ toGrading.component i → y ∈ toGrading.component j → x*y ∈ toGrading.component (i+j)
  leibniz : ∀ ⦃i x⦄, x ∈ toGrading.component i → ∀ y, d (x*y) = d x * y + sign k i • (x * d y)

variable (U : DGAlgebra k A) (V : DGAlgebra k B)

@[simp] lemma DGAlgebra.d_one : U.d 1 = 0 := by
  have e := U.leibniz U.one_mem 1; simp at e; exact e

structure DGAlgHom extends A →ₐ[k] B where
  preservesDegree : ∀ ⦃i x⦄, x ∈ U.component i → toAlgHom x ∈ V.component i
  comm x : toAlgHom (U.d x) = V.d (toAlgHom x)

structure RightModule (U : DGAlgebra k A) (M : Type*) [AddCommGroup M]
    [Module k M] extends Complex k M where
  act : M →ₗ[k] A →ₗ[k] M
  unital : ∀ x, act x 1 = x
  assoc : ∀ x a b, act (act x a) b = act x (a*b)
  act_mem : ∀ ⦃x i a j⦄, x ∈ toGrading.component i → a ∈ U.component j → act x a ∈ toGrading.component (i+j)
  leibniz : ∀ ⦃i x⦄, x ∈ toGrading.component i → ∀ a, d (act x a) = act (d x) a + sign k i • act x (U.d a)

structure LeftModule (U : DGAlgebra k A) (M : Type*) [AddCommGroup M]
    [Module k M] extends Complex k M where
  act : A →ₗ[k] M →ₗ[k] M
  unital : ∀ x, act 1 x = x
  assoc : ∀ a b x, act a (act b x) = act (a*b) x
  act_mem : ∀ ⦃x i a j⦄, x ∈ toGrading.component i → a ∈ U.component j → act a x ∈ toGrading.component (j+i)
  leibniz : ∀ ⦃j a⦄, a ∈ U.component j → ∀ x, d (act a x) = act (U.d a) x + sign k j • act a (d x)

def DGAlgebra.right : RightModule U A :=
  { U.toComplex with
    act := LinearMap.mul k A
    unital := mul_one
    assoc := mul_assoc
    act_mem := @fun _ _ _ _ hx hy => U.mul_mem hx hy
    leibniz := @fun _ _ hx => U.leibniz hx }

def DGAlgebra.left : LeftModule U A :=
  { U.toComplex with
    act := LinearMap.mul k A
    unital := one_mul
    assoc := fun a b c => (mul_assoc a b c).symm
    act_mem := @fun _ _ _ _ hx hy => U.mul_mem hy hx
    leibniz := @fun _ _ hx => U.leibniz hx }

variable {U V}

def RightModule.restrict (φ : DGAlgHom U V) (R : RightModule V M) : RightModule U M :=
  { R.toComplex with
    act := (LinearMap.flip (R.act.flip.comp φ.toAlgHom.toLinearMap))
    unital := fun x => by simp [RightModule.unital]
    assoc := fun x a b => by simp [RightModule.assoc]
    act_mem := @fun _ _ _ _ hx ha => R.act_mem hx (φ.preservesDegree ha)
    leibniz := @fun i x hx a => by simpa [DGAlgHom.comm] using R.leibniz hx (φ.toAlgHom a) }

def LeftModule.restrict (φ : DGAlgHom U V) (R : LeftModule V M) : LeftModule U M :=
  { R.toComplex with
    act := R.act.comp φ.toAlgHom.toLinearMap
    unital := fun x => by simp [LeftModule.unital]
    assoc := fun a b x => by simp [LeftModule.assoc]
    act_mem := @fun _ _ _ _ hx ha => R.act_mem hx (φ.preservesDegree ha)
    leibniz := @fun i x hx a => by simpa [DGAlgHom.comm] using R.leibniz (φ.preservesDegree hx) a }

/-- A linear map respecting the right action. -/
def RightLinear (C : RightModule U M) (D : RightModule U N) (f : M →ₗ[k] N) :=
  ∀ p a, f (C.act p a) = D.act (f p) a

structure RightModuleHom (C : RightModule U M)
    (D : RightModule U N) extends CochainMap C.toComplex D.toComplex where
  linear : RightLinear C D map

structure LeftModuleHom (L : LeftModule U M)
    (D : LeftModule U N) extends CochainMap L.toComplex D.toComplex where
  linear : ∀ a x, map (L.act a x) = D.act a (map x)

/-- The underlying map of left modules after restriction of scalars. -/
def DGAlgHom.leftModuleHom (φ : DGAlgHom U V) : LeftModuleHom U.left (V.left.restrict φ) where
  map := φ.toAlgHom.toLinearMap
  comm := φ.comm
  preservesDegree _ _ := fun hx => φ.preservesDegree hx
  linear _ _ := map_mul φ.toAlgHom _ _

namespace RightModuleHom
variable {C : RightModule U M} {D : RightModule U N} {E : RightModule U P}

instance : FunLike (RightModuleHom C D) M N where
  coe f := f.toCochainMap
  coe_injective := fun a b h => by cases a; cases b; congr; exact DFunLike.coe_injective h

instance : Zero (RightModuleHom C D) := ⟨0, by intro p a; change (0 : N) = D.act 0 a; simp⟩

end RightModuleHom
end

end OAI.Algebra.BigradedComplex

/-! ## Differential on a homogeneous free basis -/

namespace OAI.Algebra.BigradedComplex

noncomputable section
open Finsupp
variable {k A M N : Type*} [Field k] [Ring A] [_root_.Algebra k A]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {ι σ : Type*}

def mapCoeffs (f : ι → M →ₗ[k] N) : (ι →₀ M) →ₗ[k] (ι →₀ N) :=
  lsum k (fun i => (lsingle i).comp (f i))

@[simp] lemma mapCoeffs_single (f : ι → M →ₗ[k] N) (i m) :
    mapCoeffs f (single i m) = single i (f i m) := by
  simp [mapCoeffs]

@[simp] lemma mapCoeffs_apply (f : ι → M →ₗ[k] N) (x i) : mapCoeffs f x i = f i (x i) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply] at *; rw [hx,hy]
  | single j y => by_cases e : i = j <;> simp_all

namespace Grading
variable (D : Grading k M) (w : ι → Degree)

def weightedFinsupp : Grading k (ι →₀ M) where
  proj i := mapCoeffs (fun j => D.proj (i-w j))
  proj_idempotent i x := by ext; simp [D.proj_idempotent]
  proj_orthogonal i j x h := by ext; simp; apply D.proj_orthogonal; simpa using h
  spans p a c x := by
    induction x using induction_linear with
    | zero => exact c 0 0 (map_zero _)
    | add x y hx hy => exact a hx hy
    | single i x =>
      induction x using D.induction with
      | H j x hx => exact c (j+w i) (single i x) (by simp [D.mem_component.mp hx])
      | A x y u v => rw [single_add]; exact a u v

lemma mem_weightedFinsupp {x : ι →₀ M} {i} :
    x ∈ (D.weightedFinsupp w).component i ↔ ∀ j, x j ∈ D.component (i-w j) := by
  rw [(D.weightedFinsupp w).mem_component]; simp only [weightedFinsupp, Finsupp.ext_iff, mapCoeffs_apply, D.mem_component]

lemma single_mem_weightedFinsupp (j x i) :
    single j x ∈ (D.weightedFinsupp w).component i ↔ x ∈ D.component (i-w j) := by
  classical
  rw [mem_weightedFinsupp]; constructor
  · intro h; simpa using h j
  intro h r; by_cases e : j = r <;> simp_all

@[elab_as_elim] lemma weightedFinsupp_induction (x : ι →₀ M) {i}
    (hx : x ∈ (D.weightedFinsupp w).component i)
    {p : (ι →₀ M) → Prop} (z : p 0)
    (ss : ∀ j m, m ∈ D.component (i-w j) → p (single j m))
    (add : ∀ x ∈ (D.weightedFinsupp w).component i, ∀ y ∈ (D.weightedFinsupp w).component i,
        p x → p y → p (x+y)) : p x := by
  suffices p ((D.weightedFinsupp w).proj i x) by rwa [(D.weightedFinsupp w).mem_component.mp hx] at this
  clear hx
  induction x using induction_linear with
  | zero => simpa using z
  | add x y a b => rw [map_add]; exact add _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ a b
  | single j x =>
    unfold weightedFinsupp; rw [mapCoeffs_single]; exact ss j _ ⟨_, rfl⟩

end Grading

variable {U : DGAlgebra k A}

structure BasisDifferential (U : DGAlgebra k A) (ι : Type*) where
  weight : ι → Degree
  d : ι → ι →₀ A
  d_mem (i : ι) : d i ∈ (U.weightedFinsupp weight).component (weight i + step)

variable (U) (ι) in
def coeffAction : (ι →₀ A) →ₗ[k] A →ₗ[k] (ι →₀ A) :=
  lsum k (fun i => (LinearMap.llcomp k _ _ _ (lsingle i)).comp (U.right.act))

variable (ι) in
def pure (L : LeftModule U M) : (ι →₀ A) →ₗ[k] M →ₗ[k] (ι →₀ M) :=
  lsum k (fun i => (LinearMap.llcomp k _ _ _ (lsingle i)).comp L.act)

@[simp] lemma pure_single (L : LeftModule U M) (a m) (i : ι) :
    pure ι L (single i a) m = single i (L.act a m) := by
  unfold pure; simp

@[simp] lemma coeffAction_single (u a) (i : ι) :
    coeffAction ι U (single i u) a = single i (u*a) := by
  unfold coeffAction; simp [DGAlgebra.right]

lemma coeffAction_eq_pure (p a) : coeffAction ι U p a = pure ι U.left p a := by rfl

lemma pure_apply (L : LeftModule U M) (x m) (i : ι) : pure ι L x m i = L.act (x i) m := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,Finsupp.add_apply,hx,hy]
  | single j x => by_cases e : i = j <;> simp_all

lemma pure_balance (L : LeftModule U M) (x m a) :
    pure ι L x (L.act a m) = pure ι L (coeffAction ι U x a) m := by
  ext i
  rw [coeffAction_eq_pure, pure_apply, pure_apply, pure_apply, L.assoc]; rfl

namespace BasisDifferential
variable (W : BasisDifferential U ι)
variable (L : LeftModule U M)

abbrev tensorGrading := L.weightedFinsupp W.weight

abbrev freeGrading := U.weightedFinsupp W.weight

lemma pure_degree {x i m j} (hx : x ∈ W.freeGrading.component i) (hm : m ∈ L.component j) :
    pure ι L x m ∈ (W.tensorGrading L).component (i+j) := by
  rw [Grading.mem_weightedFinsupp]; intro r
  rw [pure_apply, show i+j-W.weight r = i-W.weight r+j by abel]
  exact L.act_mem hm ((U.mem_weightedFinsupp W.weight).1 hx r)

def boundary : (ι →₀ M) →ₗ[k] (ι →₀ M) :=
  Finsupp.lsum k (fun i => (pure ι L (W.d i)) + sign k (W.weight i) • ((lsingle i).comp L.d))

lemma boundary_single (i m) : W.boundary L (single i m) = pure ι L (W.d i) m +
    sign k (W.weight i) • single i (L.d m) := by simp [boundary]

lemma boundary_mem (x) {i} (hx : x ∈ (W.tensorGrading L).component i) :
    W.boundary L x ∈ (W.tensorGrading L).component (i+step) := by
  refine L.toGrading.weightedFinsupp_induction W.weight x hx (by simp) ?_ ?_
  · intro j m hm
    rw [W.boundary_single]; apply Submodule.add_mem
    · have h := W.pure_degree L (W.d_mem j) hm; rwa [show W.weight j + step + (i - W.weight j) = i+step by abel] at h
    apply Submodule.smul_mem
    rw [show W.tensorGrading L = L.weightedFinsupp W.weight from rfl,
        L.toGrading.single_mem_weightedFinsupp,
      show i+step-W.weight j = i-W.weight j+step by abel]; exact L.d_mem hm
  · intro x _ y _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv

lemma boundary_basis (i) : W.boundary U.left (single i 1) = W.d i := by
  rw [W.boundary_single]; change pure ι U.left _ _ + sign _ _ • single i (U.d _) = _
  simp only [U.d_one, Finsupp.single_zero, smul_zero, add_zero]; ext j; rw [pure_apply]
  exact mul_one _

/-- Leibniz rule on homogeneous right factor, prior to assuming twisting is square zero. -/
theorem leibniz {p : ι →₀ A} {g : Degree} (hg : p ∈ W.freeGrading.component g) (m) :
    W.boundary L (pure ι L p m) = pure ι L (W.boundary U.left p) m + sign k g • pure ι L p
      (L.d m) := by
  refine U.toGrading.weightedFinsupp_induction W.weight p hg (by simp) ?_ ?_
  · intro i a ha
    have e : sign k (W.weight i) * sign k (g-W.weight i) = sign k g := by rw [← sign_add]; congr 1; abel
    rw [pure_single, W.boundary_single, W.boundary_single, L.leibniz ha, pure_balance,
        coeffAction_eq_pure]
    change _ = pure ι L (pure ι U.left _ _ + sign k (W.weight i) • single i (U.d a)) m + _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, pure_single,
      Finsupp.single_add, smul_add, ← Finsupp.smul_single, smul_smul, e, add_assoc]
  · intro x _ y _ hu hv; simp only [map_add, LinearMap.add_apply, hu, hv, smul_add]; abel

end BasisDifferential
end

end OAI.Algebra.BigradedComplex

/-! ## Based graded-free modules and their tensors -/

namespace OAI.Algebra.BigradedComplex

noncomputable section
open Finsupp
variable {k A M N P : Type*} [Field k] [Ring A] [_root_.Algebra k A]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] {ι σ τ : Type*}
variable {U : DGAlgebra k A} (C : RightModule U M) (L : LeftModule U N)

lemma coeffAction_apply (x a j) : coeffAction ι U x a j = x j * a := pure_apply U.left x a j

structure BasedModule (U : DGAlgebra k A) (ι : Type*) extends BasisDifferential U ι where
  sq_zero (i : ι) : toBasisDifferential.boundary U.left (d i) = 0

namespace BasedModule

variable (W : BasedModule U ι) (V : BasedModule U σ)

def tensor (W : BasedModule U ι) (L : LeftModule U M) : Complex k (ι →₀ M) :=
  { W.tensorGrading L with
    d := W.boundary L
    d_mem := @fun i x hx => W.boundary_mem L x hx
    d_sq := fun p => by
      induction p using induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
      | single i x =>
        rw [W.boundary_single, map_add, W.toBasisDifferential.leibniz L (W.d_mem i), W.sq_zero,
          map_smul, W.boundary_single]
        simp [sign_add, Complex.d_sq, add_comm] }

def free (W : BasedModule U ι) : RightModule U (ι →₀ A) :=
  { W.tensor U.left with
    act := coeffAction ι U
    unital := fun x => by ext; simp [coeffAction_apply]
    assoc := fun x a b => by ext; simp [coeffAction_apply,mul_assoc]
    act_mem := @fun x i a j hx ha => W.pure_degree U.left hx ha
    leibniz := @fun i x hx a => W.toBasisDifferential.leibniz U.left hx a }

def lift (T : ι → M) : (ι →₀ A) →ₗ[k] M := lsum k (fun i => C.act (T i))

lemma lift_single (T : ι → M) (i a) : lift C T (single i a) = C.act (T i) a := by simp [lift]

end BasedModule

end

end OAI.Algebra.BigradedComplex

namespace OAI.Algebra.BigradedComplex

noncomputable section
open Finsupp
variable {k A M N : Type*} [Field k] [Ring A] [_root_.Algebra k A]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {ι : Type*}
variable {U : DGAlgebra k A} (W : BasedModule U ι) {C : LeftModule U M} {D : LeftModule U N}
variable (v : ι → ℕ) (h : ∀ i j, j ∈ (W.d i).support → v j < v i) (g : LeftModuleHom C D)

lemma sign_smul_sign (i : Degree) (x : M) : sign k i • sign k i • x = x := by
  rw [smul_smul, sign_sq, one_smul]

end

end OAI.Algebra.BigradedComplex

/-! ## Actions on degree-zero cohomology -/

namespace OAI.Algebra.BigradedComplex

noncomputable section
open Finsupp BasedModule Function
universe u
variable {k A M N : Type u} [Field k] [Ring A] [_root_.Algebra k A]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
variable {U : DGAlgebra k A} (C : RightModule U M)

namespace RightModule

lemma act_cycles {x y i j} (hx : x ∈ C.cycles i) (hy : y ∈ U.cycles j) :
    C.act x y ∈ C.cycles (i+j) := by
  rw [Complex.mem_cycles]; exact ⟨C.act_mem hx.1 hy.1, by
    rw [C.leibniz (C.mem_cycles.mp hx).1,
      (C.mem_cycles.mp hx).2, (U.mem_cycles.mp hy).2]; simp⟩

lemma act_boundaries_left {x y i j} (hx : x ∈ C.boundaries i) (hy : y ∈ U.cycles j) :
    C.act x y ∈ C.boundaries (i+j) := by
  obtain ⟨x, hx, rfl⟩ := hx
  use C.act x y, (by
    have h := C.act_mem hx hy.1; rwa [show i-step+j=i+j-step by abel] at h)
  rw [C.leibniz hx, (U.mem_cycles.mp hy).2]; simp

lemma act_boundaries_right {x y i j} (hx : x ∈ C.cycles i) (hy : y ∈ U.boundaries j) :
    C.act x y ∈ C.boundaries (i+j) := by
  obtain ⟨y, hy, rfl⟩ := hy
  use sign k i • C.act x y, (C.component _).smul_mem _ (by
    have h := C.act_mem hx.1 hy; rwa [show i+(j-step)=i+j-step by abel] at h)
  rw [map_smul, C.leibniz (C.mem_cycles.mp hx).1, (C.mem_cycles.mp hx).2]; simp [sign_smul_sign]

private def classOfAction (i j r : Degree) (e : r = i+j) :
    C.cycles i →ₗ[k] U.cycles j →ₗ[k] C.Cohomology r :=
  let mul : C.cycles i →ₗ[k] U.cycles j →ₗ[k] C.cycles r := LinearMap.mk₂ k (fun x y =>
    ⟨C.act x.val y.val,e.symm ▸ C.act_cycles x.property y.property⟩) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
  (LinearMap.llcomp k _ _ _ (C.quotientMap r)).comp mul

private def descendRight (i j r : Degree) (e : r = i+j) (x : C.cycles i) :
    U.Cohomology j →ₗ[k] C.Cohomology r :=
  (U.boundariesInCycles j).liftQ (classOfAction C i j r e x) (fun p h =>
    (C.cycleClass_eq_zero_iff (x := C.act x.val p.val) _).mpr (e.symm ▸ C.act_boundaries_right x.property h))

def gradedCohomologyAction (i j r : Degree) (e : r = i+j) :
    C.Cohomology i →ₗ[k] U.Cohomology j →ₗ[k] C.Cohomology r := by
  let f : C.cycles i →ₗ[k] U.Cohomology j →ₗ[k] C.Cohomology r :=
    { toFun := C.descendRight i j r e
      map_add' x y := by
        apply LinearMap.ext; intro p; obtain ⟨p, h, rfl⟩ := U.exists_representative _ p
        exact DFunLike.congr_fun (map_add (classOfAction C i j r e) x y) ⟨p, h⟩
      map_smul' a x := by
        apply LinearMap.ext; intro p; obtain ⟨p, h, rfl⟩ := U.exists_representative _ p
        exact DFunLike.congr_fun (map_smul (classOfAction C i j r e) a x) ⟨p, h⟩ }
  refine (C.boundariesInCycles i).liftQ f ?_
  intro p h
  apply LinearMap.ext ?_
  intro z; obtain ⟨z, hz, rfl⟩ := U.exists_representative _ z
  exact (C.cycleClass_eq_zero_iff (x := C.act p.val z) _).mpr (e.symm ▸ C.act_boundaries_left h hz)

end RightModule

namespace DGAlgebra

def DegreeZero (U : DGAlgebra k A) := U.Cohomology 0

/-- The degree-zero component of cohomology. -/
instance : AddCommGroup U.DegreeZero := inferInstanceAs (AddCommGroup (U.Cohomology 0))

instance : Module k U.DegreeZero := inferInstanceAs (Module k (U.Cohomology 0))

private def degreeZeroProduct (U : DGAlgebra k A) :
    U.DegreeZero →ₗ[k] U.DegreeZero →ₗ[k] U.DegreeZero :=
  U.right.gradedCohomologyAction 0 0 0 (zero_add _).symm

instance degreeZeroMul : Mul U.DegreeZero := ⟨fun x y => U.degreeZeroProduct x y⟩

instance degreeZeroOne : One U.DegreeZero := ⟨(U.cycleClass (i := 0) 1 ⟨U.one_mem, U.d_one⟩)⟩

variable (U) in
abbrev degreeZeroClass (x : A) (h : x ∈ U.cycles 0) : U.DegreeZero := U.cycleClass x h

lemma exists_degreeZeroClass (x : U.DegreeZero) : ∃ y h, U.degreeZeroClass y h = x :=
  U.exists_representative ..

lemma degreeZeroClass_congr {x y hx hy} (h : x = y) :
    U.degreeZeroClass x hx = U.degreeZeroClass y hy := by
  subst x; rfl

lemma degreeZeroClass_mul {x y} (hx : x ∈ U.cycles 0) (hy : y ∈ U.cycles 0) :
    U.degreeZeroClass x hx * U.degreeZeroClass y hy =
    U.degreeZeroClass (x*y) (by have hh := U.right.act_cycles hx hy; rw [zero_add] at hh; exact hh) := rfl

instance ring : Ring U.DegreeZero :=
  { U.degreeZeroMul, U.degreeZeroOne, (inferInstance : AddCommGroup U.DegreeZero) with
    left_distrib x y z := map_add (U.degreeZeroProduct x) y z
    right_distrib x y z := map_add (U.degreeZeroProduct.flip z) x y
    zero_mul x := map_zero (U.degreeZeroProduct.flip x)
    mul_zero x := map_zero (U.degreeZeroProduct x)
    mul_assoc x y z := by
      obtain ⟨u, h, rfl⟩ := exists_degreeZeroClass x; obtain ⟨v, k, rfl⟩ := exists_degreeZeroClass y; obtain ⟨w, q, rfl⟩ := exists_degreeZeroClass z
      rw (transparency := .default) [degreeZeroClass_mul, degreeZeroClass_mul]; exact degreeZeroClass_congr (mul_assoc ..)
    mul_one x := by obtain ⟨z,h,rfl⟩ := exists_degreeZeroClass x
                    change U.degreeZeroClass _ _ * U.degreeZeroClass 1 _ = _ ; erw [degreeZeroClass_mul]; exact degreeZeroClass_congr (mul_one _)
    one_mul x := by obtain ⟨z,h,rfl⟩ := exists_degreeZeroClass x
                    change U.degreeZeroClass 1 _ * U.degreeZeroClass _ _ = _ ; erw [degreeZeroClass_mul]; exact degreeZeroClass_congr (one_mul _) }

instance algebra : Algebra k U.DegreeZero := Algebra.ofModule
    (fun x a b => map_smul (U.degreeZeroProduct.flip b) x a) (fun x a b => map_smul
        (U.degreeZeroProduct a) x b)

end DGAlgebra

end

end OAI.Algebra.BigradedComplex

namespace OAI.Algebra.BigradedComplex

open Function
noncomputable section
variable {k M N A B : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [Ring A] [Ring B] [_root_.Algebra k A] [_root_.Algebra k B]
  {U : DGAlgebra k A} {V : DGAlgebra k B} {x : M} {a : A}

def Complex.descendBilinear {P : Type*} [AddCommGroup P] [Module k P] {C : Complex k M}
    {D : Complex k N} (E : Complex k P)
    (f : M →ₗ[k] N →ₗ[k] P)
    (d : ∀ x ∈ C.totalCycles, ∀ y ∈ D.totalCycles, f x y ∈ E.totalCycles) (l : ∀ x ∈
        C.totalBoundaries, ∀ y ∈ D.totalCycles, f x y ∈ E.totalBoundaries)
    (r : ∀ x ∈ C.totalCycles, ∀ y ∈ D.totalBoundaries, f x y ∈ E.totalBoundaries) :
      C.TotalCohomology →ₗ[k] D.TotalCohomology →ₗ[k] E.TotalCohomology := by
  let F (x : C.totalCycles) :=
    D.totalBoundariesInCycles.mapQ E.totalBoundariesInCycles
      ((f x).restrict (fun _ hy => d _ x.2 _ hy))
    (fun w e => r _ x.2 _ e)
  let G : C.totalCycles →ₗ[k] D.TotalCohomology →ₗ[k] E.TotalCohomology :=
    { toFun := F
      map_add' u v := by
        apply LinearMap.ext; intro y; obtain ⟨y, e, rfl⟩ := D.exists_total_representative y
        change E.totalClass (f (u.val + v.val) y) _ = E.totalClass (f u.val y) _ +
          E.totalClass (f v.val y) _
        rw (transparency := .default) [← Complex.totalClass_add]; exact Complex.totalClass_congr (map_add (f.flip y) u.val v.val)
      map_smul' u v := by
        apply LinearMap.ext; intro y; obtain ⟨y, e, rfl⟩ := D.exists_total_representative y
        change E.totalClass (f (u • v.val) y) _ = u • E.totalClass (f v.val y) _
        rw (transparency := .default) [← Complex.totalClass_smul]; exact Complex.totalClass_congr (map_smul (f.flip y) u v.val) }
  refine C.totalBoundariesInCycles.liftQ G (fun x e => ?_)
  apply LinearMap.ext ?_
  intro y; obtain ⟨y, p, rfl⟩ := D.exists_total_representative y; exact (E.totalClass_eq_zero_iff (x := f x.val y) _).2 (l _ e _ p)

namespace DGAlgebra

def CohomologyRing (U : DGAlgebra k A) := U.toComplex.TotalCohomology

instance : AddCommGroup U.CohomologyRing := inferInstanceAs (AddCommGroup U.TotalCohomology)

instance : Module k U.CohomologyRing := inferInstanceAs (Module k U.TotalCohomology)

end DGAlgebra

namespace RightModule
variable (C : RightModule U M)

lemma d_act (x : M) (a : A) : C.d (C.act x a) = C.act (C.d x) a + C.act (C.koszul x) (U.d a) := by
  induction x using C.toGrading.induction with
  | H i x h => rw [C.leibniz h,C.toGrading.koszul_apply h]; simp
  | A x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]; abel

theorem act_totalCycles (hx : x ∈ C.totalCycles) (ha : a ∈ U.totalCycles) :
    C.act x a ∈ C.totalCycles := by
  apply C.mem_totalCycles.mpr; simp [C.d_act, C.mem_totalCycles.mp hx, U.mem_totalCycles.mp ha]

theorem act_totalBoundaries_left (hx : x ∈ C.totalBoundaries) (ha : a ∈ U.totalCycles) :
    C.act x a ∈ C.totalBoundaries := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨C.act x a, by rw [C.d_act, U.mem_totalCycles.mp ha]; simp⟩

theorem act_totalBoundaries_right (hx : x ∈ C.totalCycles) (ha : a ∈ U.totalBoundaries) :
    C.act x a ∈ C.totalBoundaries := by
  obtain ⟨a, rfl⟩ := ha; exact ⟨C.act (C.koszul x) a, by rw [C.d_act, C.d_koszul, C.mem_totalCycles.mp hx, C.koszul_koszul];simp⟩

def cohomologyAction : C.TotalCohomology →ₗ[k] U.CohomologyRing →ₗ[k] C.TotalCohomology :=
  Complex.descendBilinear C.toComplex C.act
  (fun _ hx _ ha => C.act_totalCycles hx ha) (fun _ hx _ ha => C.act_totalBoundaries_left hx ha)
    (fun _ hx _ ha => C.act_totalBoundaries_right hx ha)

end RightModule

namespace DGAlgebra
variable (U)

abbrev ringClass (a : A) (e : a ∈ U.totalCycles) : U.CohomologyRing := U.totalClass a e

theorem exists_ringClass (a : U.CohomologyRing) : ∃ z p, U.ringClass z p = a :=
  U.exists_total_representative a

private def ringMul : U.CohomologyRing →ₗ[k] U.CohomologyRing →ₗ[k] U.CohomologyRing :=
  U.right.cohomologyAction

instance : Mul U.CohomologyRing := ⟨fun x y => U.ringMul x y⟩

instance : One U.CohomologyRing := ⟨U.ringClass 1 (U.d_one)⟩

variable {U} in
theorem ringClass_congr {a b : A} {p q} (e : a = b) : U.ringClass a p = U.ringClass b q :=
  Complex.totalClass_congr e

theorem ringClass_mul {a b : A} (p : a ∈ U.totalCycles) (q : b ∈ U.totalCycles) :
    U.ringClass a p * U.ringClass b q = U.ringClass (a*b)
    (U.right.act_totalCycles p q) := rfl

def ringGrading : Grading k U.CohomologyRing := U.toComplex.cohomologyGrading

instance : Ring U.CohomologyRing :=
  { (inferInstance : Mul U.CohomologyRing), (inferInstance : One U.CohomologyRing),
    (inferInstance : AddCommGroup U.CohomologyRing) with
    zero_mul x := map_zero (U.ringMul.flip x)
    mul_zero x := map_zero (U.ringMul x)
    left_distrib x y z := (U.ringMul x).map_add y z
    right_distrib x y z := (U.ringMul.flip z).map_add x y
    mul_one x := by
      obtain ⟨x, p, rfl⟩ := U.exists_ringClass x
      exact (U.ringClass_mul p (U.mem_totalCycles.mpr U.d_one)).trans (ringClass_congr (mul_one _))
    one_mul x := by
      obtain ⟨x, p, rfl⟩ := U.exists_ringClass x
      exact (U.ringClass_mul (U.mem_totalCycles.mpr U.d_one) p).trans (ringClass_congr (one_mul _))
    mul_assoc x y z := by
      obtain ⟨x, p, rfl⟩ := U.exists_ringClass x; obtain ⟨y, q, rfl⟩ := U.exists_ringClass y
      obtain ⟨z, r, rfl⟩ := U.exists_ringClass z; rw (transparency := .default) [ringClass_mul, ringClass_mul]; exact ringClass_congr (mul_assoc ..) }

instance : Algebra k U.CohomologyRing := Algebra.ofModule
  (fun s a b => map_smul (U.ringMul.flip b) s a) (fun s a b => map_smul (U.ringMul a) s b)

/-- Include homogeneous cohomology in the cohomology ring. -/
def degreeInclusion (i : Degree) : U.Cohomology i →ₗ[k] U.CohomologyRing := U.includeDegree i

end DGAlgebra

namespace LeftModule
variable (L : LeftModule U M)

theorem d_act (a : A) (x : M) : L.d (L.act a x) = L.act (U.d a) x + L.act (U.koszul a) (L.d x) := by
  induction a using U.toGrading.induction with
  | H i a h => rw [L.leibniz h,U.toGrading.koszul_apply h]; simp
  | A a b h g => simp only [map_add,LinearMap.add_apply,h,g]; abel

theorem act_totalCycles (ha : a ∈ U.totalCycles) (hx : x ∈ L.totalCycles) :
    L.act a x ∈ L.totalCycles := by
  apply L.mem_totalCycles.mpr; simp [L.d_act, L.mem_totalCycles.mp hx, U.mem_totalCycles.mp ha]

theorem act_totalBoundaries_left (ha : a ∈ U.totalBoundaries) (hx : x ∈ L.totalCycles) :
    L.act a x ∈ L.totalBoundaries := by
  obtain ⟨a, rfl⟩ := ha; exact ⟨L.act a x, by rw [L.d_act, L.mem_totalCycles.mp hx]; simp⟩

theorem act_totalBoundaries_right (ha : a ∈ U.totalCycles) (hx : x ∈ L.totalBoundaries) :
    L.act a x ∈ L.totalBoundaries := by
  obtain ⟨x, rfl⟩ := hx; exact ⟨L.act (U.koszul a) x, by rw [L.d_act, U.d_koszul, U.mem_totalCycles.mp ha, U.koszul_koszul];simp⟩

def cohomologyAction : U.CohomologyRing →ₗ[k] L.TotalCohomology →ₗ[k] L.TotalCohomology :=
  Complex.descendBilinear L.toComplex L.act
  (fun _ ha _ hx => L.act_totalCycles ha hx) (fun _ ha _ hx => L.act_totalBoundaries_left ha hx)
    (fun _ ha _ hx => L.act_totalBoundaries_right ha hx)

end LeftModule

namespace DGAlgHom
variable (φ : DGAlgHom U V)

def cochainMap : CochainMap U.toComplex V.toComplex := φ.leftModuleHom.toCochainMap

theorem maps_totalCycles {a : A} (e : a ∈ U.totalCycles) : φ.toAlgHom a ∈ V.totalCycles :=
  φ.cochainMap.maps_totalCycles e

def cohomologyHom : U.CohomologyRing →ₐ[k] V.CohomologyRing :=
  AlgHom.ofLinearMap φ.cochainMap.totalCohomologyMap (by
    exact DGAlgebra.ringClass_congr (map_one φ.toAlgHom)) (by
  intro x y; obtain ⟨x, p, rfl⟩ := U.exists_ringClass x; obtain ⟨y, q, rfl⟩ := U.exists_ringClass y
  change V.ringClass (φ.toAlgHom (x*y)) _ = V.ringClass _ (φ.maps_totalCycles p) *
    V.ringClass _ (φ.maps_totalCycles q)
  rw [V.ringClass_mul]; exact DGAlgebra.ringClass_congr (map_mul ..))

end DGAlgHom

universe u
variable {k A M : Type u} [Field k] [Ring A] [_root_.Algebra k A] {U : DGAlgebra k A}
  [AddCommGroup M] [Module k M]

def DGAlgebra.DegreeZero.inclusion (U : DGAlgebra k A) : U.DegreeZero →ₐ[k] U.CohomologyRing :=
  AlgHom.ofLinearMap (U.degreeInclusion 0) rfl (by
    intro x y; obtain ⟨x, p, rfl⟩ := DGAlgebra.exists_degreeZeroClass x; obtain ⟨y, q, rfl⟩ := DGAlgebra.exists_degreeZeroClass y; rfl)

end

end OAI.Algebra.BigradedComplex

namespace OAI.Algebra.BigradedComplex

open Function MulOpposite
noncomputable section
variable {k M N P A B F : Type*} {ι : Type*} [Field k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
  [Ring A] [_root_.Algebra k A] [Ring B] [_root_.Algebra k B] [Ring F] [_root_.Algebra k F]
  {U : DGAlgebra k A} {V : DGAlgebra k B} {S : DGAlgebra k F} (W : RightModule U M) {w : List ι}
    {x : M}
namespace DGAlgebra
variable (U)

structure Denominators (ι : Type*) where
  value : ι → A
  degree : ι → Degree
  cycle i : value i ∈ U.cycles (degree i)
  even i : sign k (degree i) = 1
  commute i j : Commute (U.ringClass _ (U.mem_totalCycles_of_mem (cycle i))) (U.ringClass _ (U.mem_totalCycles_of_mem (cycle j)))

end DGAlgebra

end

end OAI.Algebra.BigradedComplex

namespace OAI.Algebra.BigradedComplex

open Function Finsupp
open scoped TensorProduct
noncomputable section
universe u
variable {k M N P A X Y B : Type u} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y]
    [Ring A] [_root_.Algebra k A] [Ring B] [_root_.Algebra k B]
    {U : DGAlgebra k A} {V : DGAlgebra k B} (C : RightModule U M) (L : LeftModule U N)

/-- Invert a `CochainMap` with linear inverse (at chain level). -/
def CochainMap.isoOfInverse {D : Complex k M} {F : Complex k N} (f : CochainMap D F) (g : N →ₗ[k] M)
    (e : LeftInverse g f) (h : RightInverse g f) : Iso D F := by
  refine ⟨f, ⟨g, ?_, ?_⟩, e, h⟩
  · intro i x hx; apply D.mem_component.mpr; apply e.injective
    have p (x) : f (D.proj i x) = F.proj i (f x) := by
      induction x using D.toGrading.induction with
      | H j x q => by_cases u : i=j; · subst j; rw [D.mem_component.mp q,F.mem_component.mp (show f x ∈ F.component _ from f.preservesDegree q)]
                   rw [D.proj_eq_zero_of_ne u q, F.proj_eq_zero_of_ne u (show f x ∈ F.component _ from f.preservesDegree q)]; simp
      | A x y u v => simp only [_root_.map_add, CochainMap.map_add, u, v]
    rw [p, h, F.mem_component.mp hx]
  intro x; apply e.injective; rw [h, commute_d, h]

protected def DGAlgHom.id (U : DGAlgebra k A) : DGAlgHom U U := { AlgHom.id k A with
  preservesDegree := by intros; assumption
  comm := fun a => rfl }

end

end OAI.Algebra.BigradedComplex

/-! ## Composition and degree-zero cohomology -/

namespace OAI.Algebra.BigradedComplex

noncomputable section

universe u

variable {k A B X : Type u} [Field k]
    [Ring A] [Ring B] [Ring X]
    [_root_.Algebra k A] [_root_.Algebra k B] [_root_.Algebra k X]
    {U : DGAlgebra k A} {V : DGAlgebra k B} {D : DGAlgebra k X}

protected def DGAlgHom.compose (φ : DGAlgHom U V) (γ : DGAlgHom V D) : DGAlgHom U D where
  toAlgHom := γ.toAlgHom.comp φ.toAlgHom
  preservesDegree := @fun _ _ h => γ.preservesDegree (φ.preservesDegree h)
  comm x := (congrArg γ.toAlgHom (φ.comm x)).trans (γ.comm _)

end

noncomputable section

open DGAlgebra

variable {k A B : Type} [Field k] [CharZero k]
    [Ring A] [_root_.Algebra k A] [Ring B] [_root_.Algebra k B]
    {U : DGAlgebra k A} {V : DGAlgebra k B} (t : DGAlgHom U V)

def DGAlgHom.degreeZeroHom : U.DegreeZero →ₐ[k] V.DegreeZero :=
  AlgHom.ofLinearMap (t.cochainMap.cohomologyMap 0)
  (by exact degreeZeroClass_congr (map_one t.toAlgHom)) (by
    intro x y; obtain ⟨x, h, rfl⟩ := exists_degreeZeroClass x; obtain ⟨y, g, rfl⟩ := exists_degreeZeroClass y
    exact degreeZeroClass_congr (map_mul t.toAlgHom x y))

end

end OAI.Algebra.BigradedComplex
