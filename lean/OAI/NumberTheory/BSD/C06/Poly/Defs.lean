module

public import OAI.NumberTheory.BSD.AG.Widths.Project
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open scoped ComplexOrder

/-- Rows along whose squares polynomials are affine.
Includes multiples of ordinary basis rows. -/
@[expose] def SqRow (x : MarkRow) : Prop :=
  (∃ c, RealRow c x) ∨ (∃ i : Axis, ∃ z : ℂ, x = z • i.row)

structure IsPoly (f : Width → ℝ) : Prop where
  project : ∀ W, f (projectWidth W) = f W
  affine : ∀ ⦃x⦄, SqRow x → ∀ (W : Width) (t : ℝ),
    f (W + t • FMat.outer x) = f W + t * (f (W + FMat.outer x) - f W)

private theorem const_isPoly (r : ℝ) : IsPoly (fun _ => r) :=
  ⟨fun _ => rfl, fun _ _ _ _ => by simp⟩

private def polynomials : Submodule ℝ (Width → ℝ) where
  carrier := {f | IsPoly f}
  zero_mem' := const_isPoly 0
  add_mem' := by
    intro f g (hf : IsPoly f) (hg : IsPoly g)
    constructor
    · intro W
      simp only [Pi.add_apply, hf.project, hg.project]
    · intro x hx W t
      simp only [Pi.add_apply]
      rw [hf.affine hx, hg.affine hx]; ring
  smul_mem' := by
    intro c f (hf : IsPoly f)
    constructor
    · intro W
      simp only [Pi.smul_apply, hf.project]
    · intro x hx W t
      simp only [Pi.smul_apply]
      rw [hf.affine hx]; simp only [smul_eq_mul]; ring

/-- A function on widths satisfying `IsPoly`. Topology of pointwise convergence. -/
def Poly : Type := polynomials

namespace Poly

def toFun (P : Poly) : Width → ℝ := P.val

instance : CoeFun Poly (fun _ => Width → ℝ) := ⟨toFun⟩

@[ext] theorem ext {P Q : Poly} (h : ∀ W, P W = Q W) : P = Q := Subtype.ext (funext h)

theorem isPoly (P : Poly) : IsPoly P := P.property

@[simp] theorem project (P : Poly) (W : Width) : P (projectWidth W) = P W :=
  P.isPoly.project W

theorem affine (P : Poly) {x : MarkRow} (hx : SqRow x) (W : Width) (t : ℝ) :
    P (W + t • FMat.outer x) = P W + t * (P (W + FMat.outer x) - P W) :=
  P.isPoly.affine hx W t

def mk (f : Width → ℝ) (hf : IsPoly f) : Poly := ⟨f, hf⟩

@[simp] theorem mk_apply {f : Width → ℝ} (hf : IsPoly f) (W : Width) :
    mk f hf W = f W := by rfl

@[no_expose] instance : AddCommGroup Poly := inferInstanceAs (AddCommGroup polynomials)
@[no_expose] instance : Module ℝ Poly := inferInstanceAs (Module ℝ polynomials)
@[no_expose] instance : One Poly := ⟨mk _ (const_isPoly 1)⟩
instance : Inhabited Poly := ⟨0⟩

@[simp] theorem zero_apply (W : Width) : (0 : Poly) W = 0 := by rfl
@[simp] theorem one_apply (W : Width) : (1 : Poly) W = 1 := by rfl
@[simp] theorem add_apply (P Q : Poly) (W : Width) : (P + Q) W = P W + Q W := by rfl
@[simp] theorem neg_apply (P : Poly) (W : Width) : (-P) W = - P W := by rfl
@[simp] theorem sub_apply (P Q : Poly) (W : Width) : (P - Q) W = P W - Q W := by rfl
@[simp] theorem smul_apply (r : ℝ) (P : Poly) (W : Width) : (r • P) W = r * P W := by rfl
@[simp] theorem nsmul_apply (n : ℕ) (P : Poly) (W : Width) : (n • P) W = n • P W := by rfl
@[simp] theorem zsmul_apply (n : ℤ) (P : Poly) (W : Width) : (n • P) W = n • P W := by rfl

/-- Evaluation as linear map. -/
@[expose] def eval (W : Width) : Poly →ₗ[ℝ] ℝ where
  toFun P := P W
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

@[simp] theorem eval_apply (W : Width) (P : Poly) : eval W P = P W := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Poly) (W : Width) :
    (∑ i ∈ s, f i) W = ∑ i ∈ s, f i W :=
  map_sum (eval W) f s

@[no_expose] instance : TopologicalSpace Poly := inferInstanceAs (TopologicalSpace polynomials)
instance : T2Space Poly := inferInstanceAs (T2Space polynomials)
instance : IsTopologicalAddGroup Poly :=
  inferInstanceAs (IsTopologicalAddGroup polynomials)
instance : ContinuousSMul ℝ Poly := inferInstanceAs (ContinuousSMul ℝ polynomials)

theorem isEmbedding : Topology.IsEmbedding (fun P : Poly => (P : Width → ℝ)) :=
  .subtypeVal

theorem continuous_eval (W : Width) : Continuous (fun P : Poly => P W) :=
  (continuous_apply W).comp isEmbedding.continuous

instance : MeasurableSpace Poly := borel Poly
instance : BorelSpace Poly := ⟨rfl⟩

/-- Depends only on indicated scope. -/
@[expose] def On (P : Poly) (s : Scope) : Prop := ∀ W : Width, P (W.restrict s s) = P W

/-- Nonnegative also after arbitrary PSD (real-width) increases. -/
@[expose] def Nonneg (P : Poly) (W : Width) : Prop :=
  ∀ ⦃V⦄, RealWidth V → 0 ≤ V → 0 ≤ P (W + V)

end Poly

/-- Space (finite dimensional) of polynomials with indicated support. -/
@[expose] def space (s : Scope) : Submodule ℝ Poly where
  carrier := {P | P.On s}
  zero_mem' W := by simp only [Poly.zero_apply]
  add_mem' {P Q} hP hQ W := by rw [Poly.add_apply, Poly.add_apply, hP W, hQ W]
  smul_mem' c P hP W := by rw [Poly.smul_apply, Poly.smul_apply, hP W]

@[simp] theorem mem_space {s : Scope} {P : Poly} : P ∈ space s ↔ P.On s := .rfl

/-- The product rule on split widths. -/
@[expose] def Split (s t : Scope) (P L R : Poly) : Prop :=
  ∀ ⦃U V : Width⦄, U.In s → V.In t → P (U + V) = L U * R V

/-! ## Operator algebra -/

private theorem shift_isPoly (W : Width) (P : Poly) :
    IsPoly (fun V => P (W + V)) where
  project V := by
    rw [← P.project (W + projectWidth V), ← P.project (W + V),
        map_add, map_add, projectWidth_projectWidth]
  affine _ hx V t := by rw [← add_assoc, P.affine hx, add_assoc]

private def shiftEnd (W : Width) : Module.End ℝ Poly where
  toFun P := Poly.mk _ (shift_isPoly W P)
  map_add' _ _ := Poly.ext fun _ => rfl
  map_smul' _ _ := Poly.ext fun _ => rfl

private theorem shiftEnd_comm (U V : Width) : shiftEnd U * shiftEnd V = shiftEnd V * shiftEnd U :=
  LinearMap.ext fun P => Poly.ext fun W => by
    change P (V + (U + W)) = P (U + (V + W))
    rw [add_left_comm]

private def ops : Subalgebra ℝ (Module.End ℝ Poly) :=
  Algebra.adjoin ℝ (Set.range shiftEnd)

/-- Commutative algebra of constant-coefficient translation operators.
Use `•` for the action on `Poly`. -/
def Op : Type := ops

open scoped IsMulCommutative in
@[no_expose] instance : CommRing Op :=
  have : IsMulCommutative ops := Algebra.isMulCommutative_adjoin ℝ (s := Set.range shiftEnd)
    (by rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ -; exact shiftEnd_comm U V)
  inferInstanceAs (CommRing ops)

@[no_expose] instance : Algebra ℝ Op := inferInstanceAs (Algebra ℝ ops)
@[no_expose] instance : Module Op Poly := inferInstanceAs (Module ops Poly)

instance : IsScalarTower ℝ Op Poly := inferInstanceAs (IsScalarTower ℝ ops Poly)
instance : SMulCommClass Op ℝ Poly := inferInstanceAs (SMulCommClass ops ℝ Poly)
instance : SMulCommClass ℝ Op Poly := inferInstanceAs (SMulCommClass ℝ ops Poly)

instance : FaithfulSMul Op Poly where
  eq_of_smul_eq_smul {_ _} h := Subtype.ext (LinearMap.ext h)

@[ext] theorem Op.ext {a b : Op} (h : ∀ P : Poly, a • P = b • P) : a = b :=
  FaithfulSMul.eq_of_smul_eq_smul h

/-- Translation: `(shift W • P) V = P (W+V)`. -/
def shift (W : Width) : Op :=
  (⟨shiftEnd W, Algebra.subset_adjoin ⟨W, rfl⟩⟩ : ops)

theorem shift_apply (W : Width) (P : Poly) (V : Width) :
    (shift W • P) V = P (W + V) := by rfl

@[simp] theorem shift_zero : shift 0 = 1 := by
  ext P W
  rw [shift_apply, zero_add, one_smul]

theorem shift_add (U V : Width) : shift (U + V) = shift U * shift V := by
  ext P W
  rw [mul_smul, shift_apply, shift_apply, shift_apply, add_assoc, add_left_comm]

/-- Every operator is built from translations. -/
@[elab_as_elim] theorem Op.induction {motive : Op → Prop} (a : Op)
    (mem : ∀ W, motive (shift W))
    (algebraMap : ∀ r, motive (algebraMap ℝ Op r))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive a :=
  Algebra.adjoin_induction (s := Set.range shiftEnd) (R := ℝ)
    (p := fun x hx => motive (⟨x, hx⟩ : ops))
    (by rintro _ ⟨W, rfl⟩; exact mem W) algebraMap
    (fun a b ha hb => add (⟨a, ha⟩ : ops) (⟨b, hb⟩ : ops))
    (fun a b ha hb => mul (⟨a, ha⟩ : ops) (⟨b, hb⟩ : ops)) a.property

/-- Operator generated by translations within scope. -/
@[expose] def Op.On (a : Op) (s : Scope) : Prop :=
  a ∈ Algebra.adjoin ℝ (shift '' {W : Width | W.In s})

@[expose] def IsD (d : Width →ₗ[ℝ] Op) : Prop :=
  (∀ W, d (projectWidth W) = d W) ∧
  ∀ ⦃x⦄, SqRow x → d (FMat.outer x) = shift (FMat.outer x) - 1

/-- Differentiation, characterized by `IsD`. -/
def D : Width →ₗ[ℝ] Op := Classical.epsilon IsD

theorem isD_of_exists (h : ∃ d, IsD d) : IsD D :=
  Classical.epsilon_spec h

@[expose] def u (x : MarkRow) : Op := D (FMat.outer x)

/-- Bilinear bracket. -/
@[expose] def e (x y : MarkRow) : Op := -D (crossW x y)

/-- Gradient at a width. -/
@[expose] def Poly.grad (P : Poly) (W : Width) : Width →ₗ[ℝ] ℝ where
  toFun U := (D U • P) W
  map_add' U V := by rw [map_add, add_smul, Poly.add_apply]
  map_smul' r U := by rw [map_smul, smul_assoc, Poly.smul_apply]; rfl

theorem Poly.grad_apply (P : Poly) (W U : Width) : P.grad W U = (D U • P) W := rfl

/-! ## Precomposition -/

@[expose] def IsPre (A : Width) (f : Poly →ₗ[ℝ] Poly) : Prop :=
  ∀ P W, f P W = P (pullW A (projectWidth W))

/-- Precompose by a width substitution. Specified for real substitutions.
On valid widths `W`, `pre A P W = P (pullW A W)`. -/
def pre (A : Width) : Poly →ₗ[ℝ] Poly := Classical.epsilon (IsPre A)

theorem isPre_of_exists {A : Width} (h : ∃ f, IsPre A f) : IsPre A (pre A) :=
  Classical.epsilon_spec h

/-- Restrict the input width. -/
@[expose] def cut (s : Scope) : Poly →ₗ[ℝ] Poly := pre (projW s)

@[expose] def IsSubst (A : Width) (g : Op →ₐ[ℝ] Op) : Prop :=
  ∀ W, g (shift W) = shift (pullW A (projectWidth W))

/-- Substitute in operators (opposite direction from `pre`). -/
def Op.subst (A : Width) : Op →ₐ[ℝ] Op :=
  letI : Nonempty (Op →ₐ[ℝ] Op) := ⟨.id ..⟩
  Classical.epsilon (IsSubst A)

theorem isSubst_of_exists {A : Width} (h : ∃ g, IsSubst A g) : IsSubst A (Op.subst A) :=
  Classical.epsilon_spec h

/-! ## Basic continuity -/

open Filter Topology

theorem Poly.continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Poly} :
    Continuous f ↔ ∀ W, Continuous (fun x => f x W) :=
  Poly.isEmbedding.continuous_iff.trans continuous_pi_iff

theorem Poly.tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → Poly} {P : Poly} :
    Tendsto f l (𝓝 P) ↔ ∀ W, Tendsto (fun i => f i W) l (𝓝 (P W)) :=
  Poly.isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

instance : ContinuousConstSMul Op Poly := by
  constructor
  intro a
  induction a using Op.induction with
  | mem W =>
    apply Poly.continuous_iff.mpr
    intro V
    simp only [shift_apply]
    exact Poly.continuous_eval _
  | algebraMap r =>
    simp only [algebraMap_smul]
    exact continuous_const_smul _
  | add a b ha hb =>
    simp only [add_smul]
    exact ha.add hb
  | mul a b ha hb =>
    simp only [mul_smul]
    exact ha.comp hb

@[expose] def Poly.evalL (W : Width) : Poly →L[ℝ] ℝ := ⟨Poly.eval W, Poly.continuous_eval W⟩

@[simp] theorem Poly.evalL_apply (W : Width) (P : Poly) : Poly.evalL W P = P W := rfl

@[expose] def Op.act (a : Op) : Poly →L[ℝ] Poly where
  toFun P := a • P
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..
  cont := continuous_const_smul a

@[simp] theorem Op.act_apply (a : Op) (P : Poly) : a.act P = a • P := rfl

/-! ## Interpolation -/

/-- Upper tails of good widths in a scope. -/
@[expose] def tail (s : Scope) : Filter Width :=
  Filter.map (Subtype.val : {W | GoodWidthIn s W} → Width) atTop

theorem eventually_goodWidthIn (s : Scope) : ∀ᶠ W in tail s, GoodWidthIn s W :=
  eventually_map.mpr (Eventually.of_forall (fun _ => Subtype.property _))

theorem eventually_ge {s : Scope} {V : Width} (h : GoodWidthIn s V) :
    ∀ᶠ W in tail s, V ≤ W :=
  eventually_map.mpr (eventually_ge_atTop (⟨V, h⟩ : {W | GoodWidthIn s W}))

/- Choose from a predicate, defaulting to 0. -/
open Classical in
private def pick (p : Poly → Prop) : Poly :=
  if h : ∃ P, p P then h.choose else 0

/-- The polynomial (supported in the specified scope) agreeing eventually with
`f`, if one exists; zero otherwise. -/
def interpolate (s : Scope) (f : Width → ℝ) : Poly :=
  pick (fun P => P.On s ∧ P.toFun =ᶠ[tail s] f)

theorem interpolate_on (s : Scope) (f : Width → ℝ) : (interpolate s f).On s := by
  unfold interpolate pick
  split
  · rename_i h
    exact h.choose_spec.1
  · intro W
    rw [Poly.zero_apply, Poly.zero_apply]

theorem interpolate_eventually {s : Scope} {f : Width → ℝ}
    (h : ∃ P : Poly, P.On s ∧ P.toFun =ᶠ[tail s] f) :
    (interpolate s f).toFun =ᶠ[tail s] f := by
  unfold interpolate pick
  rw [dite_eq_left h]
  exact h.choose_spec.2

theorem interpolate_congr {s : Scope} {f g : Width → ℝ} (h : f =ᶠ[tail s] g) :
    interpolate s f = interpolate s g :=
  congrArg pick (funext fun _ =>
    propext (and_congr_right fun _ => ⟨fun e => e.trans h, fun e => e.trans h.symm⟩))

end
end OAI.NumberTheory.BSD.EP
