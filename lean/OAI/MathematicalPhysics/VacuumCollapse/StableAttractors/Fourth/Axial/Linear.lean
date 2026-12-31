module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

/-!
# Linearity in circuit inputs

`Ops.Linear` assumes exact linearity. Useful for the internal constructions,
e.g. commuting the representation changes with finite sums of waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

@[expose] public section

variable {R M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Linearity in an argument. -/
def Lin (R : Type) [Ring R] [Module R M] [Module R N] (f : M → N) : Prop :=
  ∀ (a b : R) (x y : M), f (a • x + b • y) = a • f x + b • f y

/-- An implementation linear on the nose. -/
structure Ops.Linear (R : Type) [Ring R] [Module R M] (O : Ops M) : Prop where
  mul c : Lin R (O.mul c)
  reg i : Lin R (O.reg i)
  der a : Lin R (O.der a)
  sol {n : ℕ} (A : DMat n) : Lin R (O.sol A)

variable [Ring R] [Module R M] [Module R N] [Module R P]

namespace Lin

variable {f : M → N}

theorem zero (h : Lin R f) : f 0 = 0 := by
  simpa using h 0 0 0 0

theorem add (h : Lin R f) (x y) : f (x+y) = f x + f y := by
  simpa using h 1 1 x y

theorem smul (h : Lin R f) (a : R) (x) : f (a • x) = a • f x := by
  simpa using h a 0 x 0

def lm (h : Lin R f) : M →ₗ[R] N where
  toFun := f
  map_add' := h.add
  map_smul' := h.smul

theorem neg (h : Lin R f) (x) : f (-x) = -f x :=
  map_neg h.lm x

theorem sub (h : Lin R f) (x y) : f (x-y) = f x - f y :=
  map_sub h.lm x y

theorem sum (h : Lin R f) {ι : Type*} (s : Finset ι) (x : ι → M) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) :=
  map_sum h.lm _ _

theorem comp {g : N → P} (h : Lin R g) (k : Lin R f) :
    Lin R (fun x => g (f x)) := by
  intro a b x y
  dsimp only
  rw [k, h]

theorem id : Lin R (fun x : M => x) := fun _ _ _ _ => rfl

theorem zero_fn : Lin R (fun _ : M => (0 : N)) := by
  intro _ _ _ _
  simp

theorem neg_fn (h : Lin R f) : Lin R (fun x => -f x) := by
  intro _ _ _ _
  dsimp only
  rw [h, neg_add, smul_neg, smul_neg]

theorem add_fn {g : M → N} (h : Lin R f) (k : Lin R g) :
    Lin R (fun x => f x + g x) := by
  intro _ _ _ _
  dsimp only
  rw [h, k, smul_add, smul_add]
  exact add_add_add_comm ..

theorem sub_fn {g : M → N} (h : Lin R f) (k : Lin R g) :
    Lin R (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add_fn k.neg_fn

theorem sum_fn {ι : Type*} (s : Finset ι) {f : ι → M → N} (h : ∀ i, Lin R (f i)) :
    Lin R (fun x => ∑ i ∈ s, f i x) := by
  unfold Lin at *
  intro _ _ _ _
  simp only [h, Finset.sum_add_distrib, Finset.smul_sum]

variable {ι : Type} {F : ι → Type} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]

theorem pi {g : M → (i : ι) → F i}
    (h : ∀ i, Lin R (fun x => g x i)) :
    Lin R g := fun a b x y => funext fun i => h i a b x y

theorem app {g : M → (i : ι) → F i} (h : Lin R g) (i) :
    Lin R (fun x => g x i) :=
  fun a b x y => congrFun (h a b x y) i

theorem pair {g : M → P} (h : Lin R f) (k : Lin R g) :
    Lin R (fun x => (f x, g x)) :=
  fun a b x y => Prod.ext (h a b x y) (k a b x y)

theorem fst : Lin R (fun x : M × N => x.1) := fun _ _ _ _ => rfl
theorem snd : Lin R (fun x : M × N => x.2) := fun _ _ _ _ => rfl

end Lin

namespace Ops.Linear

variable {ι : Type} {O : Ops M} (ho : O.Linear R)
include ho

theorem eval (x : Circuit ι) : Lin R (fun u => O.eval u x) := by
  induction x using Circuit.induction with
  | var i => simp only [eval_var]; exact Lin.id.app _
  | zero => simp only [eval_zero]; exact Lin.zero_fn
  | add _ _ h k => simp only [eval_add]; exact h.add_fn k
  | neg _ h => simp only [eval_neg]; exact h.neg_fn
  | mul c _ h => simp only [eval_mul]; exact (ho.mul c).comp h
  | reg i _ h => simp only [eval_reg]; exact (ho.reg i).comp h
  | der i _ h => simp only [eval_der]; exact (ho.der i).comp h
  | sol A x i h => simp only [eval_sol]; exact ((ho.sol A).comp (Lin.pi h)).app i

theorem int : Lin R O.int :=
  ((ho.sol 0).app (0 : Fin 1)).comp (Lin.pi fun _ => Lin.id)

open Circuit
variable {n : ℕ} (B : Block n)

theorem lower : Lin R (B.lower O) := by
  refine Lin.pi fun i => ?_
  simpa only [eval_lower, eval_var] using ho.eval (B.lower (ops _) var i)

theorem rhs : Lin R (B.rhs O) := by
  refine Lin.pi fun i => ?_
  simpa only [eval_rhs, eval_var] using ho.eval (B.rhs (ops _) var i)

theorem op : Lin R (B.op O) := by
  refine Lin.pi fun i => ?_
  simpa only [eval_op, eval_var] using ho.eval (B.op (ops _) var i)

variable {k : Shape} (p : Plan k)

theorem enc : Lin R (p.enc O) :=
  Lin.pi fun _ => Lin.pi fun _ => ho.eval _

theorem phys : Lin R (p.phys O) :=
  Lin.pi fun _ => ho.eval _

theorem dec : Lin R (fun u : Physical k M × Ax k M => p.dec O u.1 u.2) := by
  unfold Plan.dec
  refine Lin.pi fun i => (ho.eval (p.decoder i)).comp ?_
  refine Lin.pi fun j => ?_
  cases j <;> exact fun _ _ _ _ => rfl

theorem feed : Lin R (fun u : Physical k M × Ax k M => p.feed O u.1 u.2) := by
  unfold Plan.feed
  refine Lin.pi fun b => Lin.pi fun i => (ho.eval (p.feeder b i)).comp ?_
  refine Lin.pi fun j => ?_
  rcases j with j | ⟨a, j⟩
  · exact fun _ _ _ _ => rfl
  · simp only [inputs, Sum.elim_inr, before]
    split
    · exact fun _ _ _ _ => rfl
    · exact Lin.zero_fn

theorem resid : Lin R (fun u : Physical k M × Ax k M => p.resid O u.1 u.2) :=
  Lin.pi fun b => ((ho.op (p.diag b)).comp (Lin.snd.app b)).sub_fn ((ho.feed p).app b)

omit ho in
theorem physical (b) : Lin R (fun u : Physical2 k M => physicalCopy u b) :=
  fun _ _ _ _ => rfl

omit ho in
theorem ax (b) : Lin R (fun u : Ax2 k M => axCopy u b) :=
  fun _ _ _ _ => rfl

theorem enc2 : Lin R (p.enc2 O) :=
  Lin.pi fun b => ((ho.enc p).comp (physical b.1)).app b.2

variable {T : Coupling k M} (ht : Lin R T)
include ht

theorem phys2 : Lin R (p.phys2 O T) := by
  refine Lin.pi fun i => ?_
  rcases i with ⟨_|_, i⟩
  · exact ((ho.phys p).comp (physical false)).app i
  · exact (((ho.phys p).comp (physical true)).sub_fn (ht.comp (physical false))).app i

theorem src : Lin R (fun u : Physical2 k M × Ax2 k M => p.src O T u.1 u.2) := by
  refine Lin.pi fun b => ?_
  cases b
  · exact (physical false).comp Lin.fst
  · exact ((physical true).comp Lin.fst).add_fn
      (ht.comp ((ho.dec p).comp
        (((physical false).comp Lin.fst).pair ((ax false).comp Lin.snd))))

theorem dec2 : Lin R (fun u : Physical2 k M × Ax2 k M => p.dec2 O T u.1 u.2) :=
  Lin.pi fun i => ((ho.dec p).comp
    (((ho.src p ht).app i.1).pair ((ax i.1).comp Lin.snd))).app i.2

theorem feed2 : Lin R (fun u : Physical2 k M × Ax2 k M => p.feed2 O T u.1 u.2) :=
  Lin.pi fun b => ((ho.feed p).comp
    (((ho.src p ht).app b.1).pair ((ax b.1).comp Lin.snd))).app b.2

theorem resid2 : Lin R (fun u : Physical2 k M × Ax2 k M => p.resid2 O T u.1 u.2) :=
  Lin.pi fun b => ((ho.op (p.diag b.2)).comp (Lin.snd.app b)).sub_fn ((ho.feed2 p ht).app b)

end Ops.Linear

theorem Lin.real (a : ℝ) : Lin ℂ (fun x : ℂ => a • x) := by
  intro b c x y
  dsimp only
  rw [smul_add, smul_comm a b, smul_comm a c]

theorem Ops.Linear.couple {O : Ops (X 4 → ℂ)} (ho : O.Linear ℂ)
    {k : Shape} (A : Wave.LinearEq k.Idx) : Lin ℂ (O.couple A) := by
  unfold Ops.couple
  refine Lin.pi fun i => Lin.pi fun x => ?_
  dsimp only
  refine Lin.add_fn (.add_fn (.sum_fn _ fun a => .sum_fn _ fun b => (Lin.real _).comp
    (((ho.reg a.succ).comp ((ho.reg b.succ).comp (Lin.id.app i))).app x))
    (.sum_fn _ fun a => (Lin.real _).comp
      (((ho.reg a.succ).comp ((ho.reg 0).comp (Lin.id.app i))).app x)))
    (.sum_fn _ fun d => .sum_fn _ fun j => (Lin.real _).comp ?_)
  cases d with
  | none => exact (Lin.id.app j).app x
  | some k => exact ((ho.reg k).comp (Lin.id.app j)).app x

end

/-! ## A linearized (Hamel) derivative

For convenience when realizing an operation as linear on *all* fields.
-/

/-- Linear extension of `pd` on differentiable inputs, pointwise. -/
public def Dop (i : Fin 4) : (X 4 → ℂ) →ₗ[ℂ] (X 4 → ℂ) :=
  Hamel.dir ℂ (axis (X 4) i)

public theorem Dop_eq (i : Fin 4) {f} {x} (h : DifferentiableAt ℝ f x) :
    Dop i f x = pd i f x := by
  rw [Dop, Hamel.dir_apply, Hamel.fderiv_eq ℂ h]
  rfl

public theorem Dop_lin (i : Fin 4) : Lin ℂ (Dop i) :=
  fun _ _ _ _ => by rw [map_add, map_smul, map_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
