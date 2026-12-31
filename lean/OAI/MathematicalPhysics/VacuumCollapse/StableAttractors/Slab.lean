module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Smooth fields on the spacetime slab or slice

Transparent bundles to ease composing operations on smooth representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Slab

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Extensions

open Torus
open scoped _root_.ContDiff

/-- Smooth field with prescribed spatial periods. -/
structure SM {d : ℕ} (P : Z 3 → X d) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : X d → E
  smooth : ContDiff ℝ ∞ val
  per : ∀ x k, val (x + P k) = val x

def stepT (k : Z 3) : X 4 := X.cons 0 (step k)

/-- Smooth field on the spatial torus (on the cover). -/
abbrev Sp := SM step
/-- Smooth spacetime field on ℝ × spatial torus (on the cover). -/
abbrev St := SM stepT

variable {d : ℕ} {P : Z 3 → X d}
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace SM

instance : CoeFun (SM P E) (fun _ => X d → E) := ⟨val⟩

lemma val_injective : Function.Injective (val (P := P) (E := E)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] lemma ext {f g : SM P E} (h : ∀ x, f x = g x) : f = g :=
  val_injective (funext h)

def const (c : E) : SM P E := ⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩

instance : Zero (SM P E) := ⟨const 0⟩

instance : Add (SM P E) where
  add f g :=
    ⟨f.val + g.val, f.smooth.add g.smooth,
     fun x k => congrArg₂ (· + ·) (f.per x k) (g.per x k)⟩

instance : Neg (SM P E) where
  neg f :=
    ⟨-f.val, f.smooth.neg, fun x k => congrArg Neg.neg (f.per x k)⟩

instance : Sub (SM P E) where
  sub f g :=
    ⟨f.val - g.val, f.smooth.sub g.smooth,
     fun x k => congrArg₂ (· - ·) (f.per x k) (g.per x k)⟩

section
variable {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E]

instance : SMul R (SM P E) where
  smul c f := ⟨c • f.val, f.smooth.const_smul c, fun x k => congrArg (c • ·) (f.per x k)⟩

@[simp] theorem smul_apply (c : R) (f : SM P E) (x) : (c • f) x = c • f x := rfl
end

instance : AddCommGroup (SM P E) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {R : Type*} [Semiring R] [Module R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E] :
    Module R (SM P E) :=
  val_injective.module R (⟨⟨val, rfl⟩, fun _ _ => rfl⟩ : SM P E →+ _) (fun _ _ => rfl)

/-- Fast path for the important case: avoid repeatedly synthesizing the
auxiliary instances (and carrying them around in terms). -/
instance (priority := 1100) realModule : Module ℝ (SM P E) := by infer_instance

def eval (x : X d) : SM P E →ₗ[ℝ] E where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma const_apply (c : E) (x) : (const c : SM P E) x = c := rfl
@[simp] lemma zero_apply (x) : (0 : SM P E) x = 0 := rfl
@[simp] lemma add_apply (f g : SM P E) (x) : (f+g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : SM P E) (x) : (-f) x = - f x := rfl
@[simp] lemma sub_apply (f g : SM P E) (x) : (f-g) x = f x - g x := rfl

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → SM P E) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

def compL (L : E →L[ℝ] F) : SM P E →ₗ[ℝ] SM P F where
  toFun f := ⟨_, L.contDiff.comp f.smooth, fun x k => congrArg L (f.per x k)⟩
  map_add' f g := ext fun x => L.map_add (f x) (g x)
  map_smul' c f := ext fun x => L.map_smul c (f x)

@[simp] lemma compL_apply (L : E →L[ℝ] F) (f : SM P E) (x) :
    compL L f x = L (f x) := rfl

lemma diffAt (f : SM P E) (x) : DifferentiableAt ℝ f x :=
  f.smooth.differentiable (by simp) x

def deriv (i : Fin d) : SM P E →ₗ[ℝ] SM P E where
  toFun f := ⟨pd i f, (f.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    fun x k => by exact Function.Periodic.pd (f.per · k) i x⟩
  map_add' f g := ext fun x =>
    DFunLike.congr_fun (fderiv_add (f.diffAt x) (g.diffAt x)) (axis _ i)
  map_smul' c f := ext fun x =>
    DFunLike.congr_fun (fderiv_const_smul (f.diffAt x) c) (axis _ i)

lemma deriv_apply (i : Fin d) (f : SM P E) (x) : deriv i f x = pd i f x := rfl

def derivs (w : List (Fin d)) : SM P E →ₗ[ℝ] SM P E :=
  w.foldr (fun i => (deriv i).comp) LinearMap.id

lemma derivs_val (w : List (Fin d)) (f : SM P E) :
    (derivs w f).val = pds w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change pd i (derivs w f) = pd i (pds w f)
    rw [ih]

end SM

def slice (t : ℝ) : St E →ₗ[ℝ] Sp E where
  toFun f := {
    val := Wave.slice f t
    smooth := by exact f.smooth.comp ((contDiff_const (c := t)).xcons contDiff_id)
    per x k := by
      simpa only [Wave.slice, stepT, ← X.cons_add, add_zero] using f.per (X.cons t x) k }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma slice_apply (t : ℝ) (f : St E) (x) : slice t f x = f (X.cons t x) := rfl

lemma Sp.periodic (f : Sp E) : Per f := f.per

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Slab
