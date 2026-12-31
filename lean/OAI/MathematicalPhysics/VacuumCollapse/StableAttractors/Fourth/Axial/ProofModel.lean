module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.ProofFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Congruence.Defs

/-!
# Exact models of the axial algebra

Internal. We introduce a module with commuting regular derivatives
and two-sided longitudinal inverses. All calculations for the
reduction can be done exactly on arbitrary such modules. One can then
choose a model (still in Type) sensitive enough to certify compatibility
in the sense of finite Fault derivations.

Contents:
* Model basics and `Model.exists_detect`, using products and quotients
  of circuit syntax.
* Scalar extension trick (the `Ext` ring) and tensor tactics `mtens`, `xtens`.

Longitudinal
elimination follows in `Proof.Rule`, and application to shear and
auxiliary systems in `Proof.Extract`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
section

@[expose] public section

/-- An exact model. -/
class Model (M : Type) [AddCommGroup M] [Module Coef M] where
  reg : I → M →+ M
  der : I → M →+ M
  sol : {n : ℕ} → DMat n → (Fin n → M) → Fin n → M
  reg_smul (i c x) : reg i (c • x) = Coef.diff i c • x + c • reg i x
  reg_swap (i j x) : reg i (reg j x) = reg j (reg i x)
  der_eq (a x) : der a x = ∑ i, Coef.frame a i • reg i x
  left' {n} (A : DMat n) (x : Fin n → M) :
    sol A (fun i => der 0 (x i) - ∑ j, A.ent i j • x j) = x
  right' {n} (A : DMat n) (x : Fin n → M) (i) :
    der 0 (sol A x i) - ∑ j, A.ent i j • sol A x j = x i

namespace Model

variable {M ι : Type} [AddCommGroup M] [Module Coef M] [Model M]

abbrev D : M →+ M := der 0
abbrev L : M →+ M := der 1
abbrev E (a : Fin 2) : M →+ M := der (screen a)

/-- The associated implementation. -/
def ops (M : Type) [AddCommGroup M] [Module Coef M] [Model M] : Ops M where
  mul := (· • ·)
  reg i := reg i
  der a := der a
  sol := sol

@[simp] lemma ops_mul (c) (x : M) : (ops M).mul c x = c • x := rfl
@[simp] lemma ops_reg (i) (x : M) : (ops M).reg i x = reg i x := rfl
@[simp] lemma ops_der (a) (x : M) : (ops M).der a x = der a x := rfl
@[simp] lemma ops_sol {n} (A : DMat n) (x : Fin n → M) : (ops M).sol A x = sol A x := rfl

abbrev ev (u : ι → M) := (ops M).eval u

lemma der_smul (a c) (x : M) :
    der a (c • x) = Coef.der a c • x + c • der a x := by
  simp only [der_eq, reg_smul, smul_add, Finset.sum_add_distrib, Coef.der,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  simp_rw [smul_comm _ c]

section Long

variable {n : ℕ}

abbrev long (A : DMat n) := (ops M).long A

lemma left (A : DMat n) (x : Fin n → M) : sol A (long A x) = x := left' ..

lemma right (A : DMat n) (x : Fin n → M) : long A (sol A x) = x := funext (right' A x)

lemma inj_long (A : DMat n) : Function.Injective (long (M := M) A) :=
  Function.LeftInverse.injective (left A)

lemma long_eq (A : DMat n) (x : Fin n → M) (i) :
    long A x i = D (x i) - ∑ j, A.ent i j • x j := rfl

lemma long_add (A : DMat n) (x y : Fin n → M) :
    long A (x+y) = long A x + long A y := by
  funext i
  simp only [long_eq, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  exact add_sub_add_comm ..

lemma sol_add (A : DMat n) (x y : Fin n → M) : sol A (x+y) = sol A x + sol A y :=
  inj_long A <| by rw [right, long_add, right, right]

@[simp] lemma sol_zero (A : DMat n) : sol (M := M) A 0 = 0 :=
  map_zero (AddMonoidHom.mk' (sol A) (sol_add A))

lemma long_zero_mat (x : Fin n → M) (i) : long 0 x i = D (x i) := by
  have he : ∀ j, (0 : DMat n).ent i j = 0 := fun _ => rfl
  simp [long_eq, he]

end Long

/-- Plain longitudinal integral. -/
def int : M →+ M :=
  AddMonoidHom.mk' (ops M).int fun x y =>
    congrFun (sol_add (n := 1) 0 (fun _ => x) (fun _ => y)) 0

@[simp] lemma ops_int (x : M) : (ops M).int x = int x := rfl

@[simp] lemma D_int (x : M) : D (int x) = x :=
  (long_zero_mat (n := 1) _ _).symm.trans (congrFun (right 0 (fun _ => x)) 0)

@[simp] lemma int_D (x : M) : int (D x) = x := by
  have e : long (n := 1) 0 (fun _ => x) = fun _ => D x :=
    funext (long_zero_mat _)
  exact congrFun (e ▸ left (n := 1) 0 (fun _ => x) :
    sol (n := 1) 0 (fun _ => D x) = fun _ => x) 0

lemma ev_add (x : Circuit ι) (u v : ι → M) :
    ev (u+v) x = ev u x + ev v x := by
  unfold ev
  induction x using Circuit.induction with
  | add =>
    simp only [Ops.eval_add, *]
    exact add_add_add_comm ..
  | sol A x i _ =>
    simp only [Ops.eval_sol, *, ops_sol]
    exact congrFun (sol_add A _ _) i
  | neg => simp [*, add_comm]
  | _ => simp [*, smul_add]

lemma ev_zero (x : Circuit ι) : ev (M := M) 0 x = 0 :=
  map_zero (AddMonoidHom.mk' (fun u => ev u x) (ev_add x))

variable (d : Set Coef) (M) (ι)

/-- The specified defect coefficients act as zero. -/
def Ghost : Prop := ∀ c ∈ d, ∀ x : M, c • x = 0

/-- The model can test for certificates: for any hypotheses there's
an environment in which precisely circuits with certificates vanish. -/
def Detect : Prop := ∀ s : Set (Circuit ι), ∃ u : ι → M, ∀ x, Fault d s x ↔ ev u x = 0

variable {ι}

/-! ## Products -/

variable {κ : Type} {N : κ → Type} [∀ k, AddCommGroup (N k)] [∀ k, Module Coef (N k)]
  [∀ k, Model (N k)]

instance pi : Model (∀ k, N k) where
  reg i := AddMonoidHom.mk' (fun x k => reg i (x k)) (fun _ _ => funext fun _ => map_add ..)
  der i := AddMonoidHom.mk' (fun x k => der i (x k)) (fun _ _ => funext fun _ => map_add ..)
  sol A x i k := sol A (fun j => x j k) i
  reg_smul _ _ _ := funext fun _ => reg_smul ..
  reg_swap _ _ _ := funext fun _ => reg_swap ..
  der_eq a x := funext fun k => by
    rw [Finset.sum_apply]
    exact der_eq ..

  left' A x := funext fun i => funext fun k => by
    simp only [Pi.sub_apply, Finset.sum_apply]
    exact congrFun (left' A (fun j => x j k)) i
  right' A x i := funext fun k => by
    rw [Pi.sub_apply, Finset.sum_apply]
    exact right' ..

lemma reg_apply (i) (x : ∀ k, N k) (k) : reg i x k = reg i (x k) := rfl

lemma der_apply (a) (x : ∀ k, N k) (k) : der a x k = der a (x k) := rfl

lemma sol_apply {n} (A : DMat n) (x : Fin n → ∀ k, N k) (i k) :
    sol A x i k = sol A (fun j => x j k) i := rfl

lemma int_apply (x : ∀ k, N k) (k) : int x k = int (x k) := rfl

lemma ev_apply (u : ι → ∀ k, N k) (x : Circuit ι) (k) :
    ev u x k = ev (fun i => u i k) x := by
  unfold ev
  induction x using Circuit.induction <;> simp [reg_apply, der_apply, sol_apply, *]

variable {d}

omit [∀ k, Model (N k)] in
lemma Ghost.pi (h : ∀ k, Ghost (N k) d) : Ghost (∀ k, N k) d :=
  fun c hc x => funext fun k => h k c hc (x k)

/-! ## Testing plans -/

variable {k : Shape}

/-- Plan compatibility, i.e., the two-way reduction works on this model. -/
def Valid (P : Plan k) : Prop :=
  ∀ f h q, P.phys (ops M) h = f ∧ P.enc (ops M) h = q ↔
    P.resid (ops M) f q = 0 ∧ P.dec (ops M) f q = h

variable {M} {P : Plan k}

lemma Valid.toForward (hP : Valid M P) (det : Detect M k.Idx d) :
    P.Forward d := by
  unfold Plan.Forward
  intro O h f q
  obtain ⟨u, test⟩ := det ∅
  obtain ⟨h₁, h₂⟩ := (hP _ u _).mp ⟨rfl, rfl⟩
  simp only [test, q, f, O, h, Ops.eval_resid, Ops.eval_phys, Ops.eval_enc, Ops.eval_sub,
    Ops.eval_dec, Ops.eval_var, sub_eq_zero]
  exact ⟨fun b j => congrFun (congrFun h₁ b) j, congrFun h₂⟩

lemma Valid.toBackward (hP : Valid M P) (det : Detect M (Inputs k) d) :
    P.Backward d := by
  unfold Plan.Backward
  intro O f q h s
  obtain ⟨u, test⟩ := det s
  have eq : P.resid (ops M) (fun i => ev u (f i)) (fun b j => ev u (q b j)) = 0 := by
    funext b j
    simpa only [O, Pi.zero_apply, Ops.eval_resid] using (test _).mp (.hyp ⟨b, j, rfl⟩)
  obtain ⟨h₁, h₂⟩ := (hP ..).mpr ⟨eq, rfl⟩
  simp only [test, h, O, Ops.eval_sub, Ops.eval_phys, Ops.eval_dec, Ops.eval_enc, sub_eq_zero]
  exact ⟨congrFun h₁, fun b j => congrFun (congrFun h₂ b) j⟩

end Model
end

/-! ## The syntax quotient

For tests of Circuit identities we can construct a model tailored to
a set of circuit variables and a set of hypotheses to impose, solely
from circuits mod Fault. To verify local axioms of the model we can use
the exact local rule of Fault (see `loc`). At the end we take a product
so we can realize all desired tests in a **single** model.
-/

namespace Trial

open Circuit Filter
open scoped Topology

variable {ι : Type} (d : Set Coef) (s : Set (Circuit ι))

lemma zeroFault : Fault d s 0 :=
  .exact ⟨∅, by intros; rw [Ops.eval_zero]; exact Set.eqOn_refl ..⟩

def faults : AddSubgroup (Circuit ι) where
  carrier := {x | Fault d s x}
  zero_mem' := zeroFault ..
  neg_mem' {x} h := by
    rw [← zero_sub]
    exact Fault.sub (zeroFault d s) h
  add_mem' {x y} h g := by
    rw [← sub_neg_eq_add, ← zero_sub]
    exact Fault.sub h (Fault.sub (zeroFault d s) g)

def Q := Circuit ι ⧸ faults d s

instance : AddCommGroup (Q d s) := inferInstanceAs (AddCommGroup (_ ⧸ _))

def mk : Circuit ι →+ Q d s := QuotientAddGroup.mk' _

lemma surj : Function.Surjective (mk d s) := QuotientAddGroup.mk'_surjective _

variable {d s}

def rep (x : Q d s) := (surj d s x).choose

lemma mk_rep (x : Q d s) : mk d s (rep x) = x := (surj d s x).choose_spec

lemma eq {x y} : mk d s x = mk d s y ↔ Fault d s (x - y) :=
  QuotientAddGroup.eq_iff_sub_mem

lemma zero {x} : mk d s x = 0 ↔ Fault d s x := by rw [← map_zero (mk d s), eq, sub_zero]

lemma repFault (x) : Fault d s (rep (mk d s x) - x) := eq.mp (mk_rep _)

instance : SMul Coef (Q d s) :=
  ⟨fun c x => mk d s ((ops ι).mul c (rep x))⟩

lemma smul_mk (c : Coef) (x) : c • mk d s x = mk d s ((ops ι).mul c x) :=
  eq.mpr (.mul _ (repFault x))

lemma loc (t : Finset (Circuit ι)) {x y}
    (h : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {O : Ops (X 4 → V)} {B U}, O.On B U →
      ∀ (u : ι → X 4 → V), (∀ a ∈ t, COn 2 (O.eval u a) U) →
        ∀ z ∈ U, O.eval u x z = O.eval u y z) :
    mk d s x = mk d s y := by
  apply eq.mpr
  refine .exact ⟨t, ?_⟩
  intro _ _ _ _ _ _ _ hb u hu z hz
  rw [Ops.eval_sub, Pi.sub_apply, h hb u hu z hz, sub_self]
  rfl

section Helpers
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Ops (X 4 → V)} {B U}

lemma mul (h : O.On B U) {z} (hz : z ∈ U) (c f) :
    O.mul c f z = Coef.eval h.valid (h.sub hz) c • f z :=
  h.mul c f hz

end Helpers

instance : Module Coef (Q d s) := by
  apply Module.ofMinimalAxioms
  all_goals
    simp only [(surj d s).forall, smul_mk, ← map_add]
    intros
    apply loc ∅
    intro _ _ _ _ _ _ _ h _ _ _ hz
    simp only [Ops.eval_mul, Ops.eval_add, mul h hz, Pi.add_apply, map_add, map_mul, map_one,
      add_smul, smul_add, mul_smul, one_smul]

def reg (i) (x : Q d s) := mk d s ((ops ι).reg i (rep x))

lemma reg_mk (i x) : reg i (mk d s x) = mk d s ((ops ι).reg i x) :=
  eq.mpr (.reg _ (repFault x))

lemma diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X 4 → V} {U z} (h : COn 2 f U) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  (h _ hz).differentiableAt (by simp)

lemma reg_add (i) (x y : Q d s) : reg i (x+y) = reg i x + reg i y := by
  classical
  obtain ⟨x, rfl⟩ := surj d s x
  obtain ⟨y, rfl⟩ := surj d s y
  simp only [reg_mk, ← map_add]
  apply loc {x, y}
  intro _ _ _ _ _ _ _ h _ hu _ hz
  have dx := diff (hu x (by simp)) hz
  have dy := diff (hu y (by simp)) hz
  simp only [Ops.eval_reg, Ops.eval_add, Pi.add_apply]
  rw [h.reg _ _ _ hz (dx.add dy), h.reg _ _ _ hz dx, h.reg _ _ _ hz dy]
  exact ChartCalc.reg_add _ _ dx dy

lemma reg_smul (i c) (x : Q d s) :
    reg i (c • x) = Coef.diff i c • x + c • reg i x := by
  classical
  obtain ⟨x, rfl⟩ := surj d s x
  simp only [smul_mk, reg_mk, ← map_add]
  apply loc {x, (ops ι).mul c x}
  intro _ _ _ _ O B U h u hu z hz
  have dx := diff (hu x (by simp)) hz
  have dxc := diff (hu ((ops ι).mul c x) (by simp)) hz
  rw [Ops.eval_mul] at dxc
  have eg : O.mul c (O.eval u x) =ᶠ[𝓝 z] fun y => c.val B y • O.eval u x y := by
    filter_upwards [h.isOpen.mem_nhds hz] with y hy
    exact h.mul _ _ hy
  simp only [Ops.eval_reg, Ops.eval_add, Pi.add_apply, Ops.eval_mul, mul h hz]
  rw [h.reg _ _ _ hz dxc, h.reg _ _ _ hz dx, Coef.eval_diff, ChartCalc.reg_congr _ _ eg]
  exact ChartCalc.reg_smul B i (Coef.diff_at h.valid (h.sub hz) c) dx

lemma reg_swap (i j) (x : Q d s) :
    reg i (reg j x) = reg j (reg i x) := by
  classical
  obtain ⟨x, rfl⟩ := surj d s x
  simp only [reg_mk]
  apply loc {x, (ops ι).reg i x, (ops ι).reg j x}
  intro _ _ _ _ O B U h u hu z hz
  have hx := hu x (by simp)
  have di := diff (hu ((ops ι).reg i x) (by simp)) hz
  have dj := diff (hu ((ops ι).reg j x) (by simp)) hz
  have eg k : O.reg k (O.eval u x) =ᶠ[𝓝 z] B.reg k (O.eval u x) := by
    filter_upwards [h.isOpen.mem_nhds hz] with y hy
    exact h.reg _ _ _ hy (diff hx hy)
  simp only [Ops.eval_reg] at di dj ⊢
  rw [h.reg _ _ _ hz dj, h.reg _ _ _ hz di, ChartCalc.reg_congr _ _ (eg j),
    ChartCalc.reg_congr _ _ (eg i)]
  exact ChartCalc.reg_swap h.valid (h.sub hz) _ _ (hx z hz)

def der (a) (x : Q d s) := ∑ i, Coef.frame a i • reg i x

lemma der_add (a) (x y : Q d s) : der a (x+y) = der a x + der a y := by
  simp only [der, reg_add, smul_add, Finset.sum_add_distrib]

lemma der_mk (a x) : der a (mk d s x) = mk d s ((ops ι).der a x) := by
  simp only [der, reg_mk, smul_mk, ← map_sum]
  apply loc {x}
  intro _ _ _ _ _ _ _ h _ hu _ hz
  have dx := diff (hu x (by simp)) hz
  simp only [Ops.eval_sum, Finset.sum_apply, Ops.eval_mul, Ops.eval_reg, Ops.eval_der, mul h hz,
    h.reg _ _ _ hz dx, h.der _ _ _ hz dx, Coef.eval_frame]
  exact (ChartCalc.der h.valid (h.sub hz) ..).symm

variable {n : ℕ}

def sol (A : DMat n) (x : Fin n → Q d s) (i : Fin n) :=
  mk d s ((ops ι).sol A (fun j => rep (x j)) i)

lemma sol_mk (A : DMat n) (x) :
    sol A (fun j => mk d s (x j)) = fun i => mk d s ((ops ι).sol A x i) :=
  funext fun _ => eq.mpr (.sol _ _ fun _ => repFault _)

def long (A : DMat n) (x : Fin n → Q d s) (i) :=
  der 0 (x i) - ∑ j, A.ent i j • x j

lemma long_mk (A : DMat n) (x) :
    long A (fun j => mk d s (x j)) = fun i => mk d s ((ops ι).long A x i) := by
  funext i
  simp only [long, Ops.long, CMat.mv, der_mk, smul_mk, map_sub, map_sum]

lemma vec (x : Fin n → Q d s) : ∃ t : Fin n → Circuit ι, x = fun j => mk d s (t j) :=
  ⟨fun j => rep (x j), funext fun _ => (mk_rep _).symm⟩

instance : Model (Q d s) where
  reg i := AddMonoidHom.mk' _ (reg_add i)
  der a := AddMonoidHom.mk' _ (der_add a)
  sol := sol
  reg_smul := reg_smul
  reg_swap := reg_swap
  der_eq _ _ := rfl
  left' A x := by
    change sol A (long A x) = x
    obtain ⟨x, rfl⟩ := vec x
    rw [long_mk, sol_mk]
    exact funext fun _ => eq.mpr (.left ..)
  right' A x i := by
    change long A (sol A x) i = x i
    obtain ⟨x, rfl⟩ := vec x
    rw [sol_mk, long_mk]
    exact eq.mpr (.right ..)

lemma ghost : Model.Ghost (Q d s) d := by
  intro c hc x
  obtain ⟨x, rfl⟩ := surj d s x
  rw [smul_mk]
  exact zero.mpr (.defect hc _)

lemma ev_mk (x : Circuit ι) :
    Model.ev (fun i => mk d s (var i)) x = mk d s x := by
  unfold Model.ev
  induction x using Circuit.induction with
  | mul _ _ h =>
    rw [Ops.eval_mul, h]
    exact smul_mk ..
  | reg _ _ h =>
    rw [Ops.eval_reg, h]
    exact reg_mk ..
  | der _ _ h =>
    rw [Ops.eval_der, h]
    exact der_mk ..
  | sol A x i h =>
    simp only [Ops.eval_sol, h]
    exact congrFun (sol_mk A x) i
  | _ => simp [*]

end Trial

namespace Model

lemma project {κ ι : Type} {N : κ → Type} [∀ k, AddCommGroup (N k)]
    [∀ k, Module Coef (N k)] [∀ k, Model (N k)] (k : κ) (u : ι → N k) :
    ∃ v : ι → ∀ j, N j, ∀ x : Circuit ι, ev v x = 0 ↔ ev u x = 0 := by
  classical
  let v := Function.update (fun j => (0 : ι → N j)) k u
  refine ⟨fun i j => v j i, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hx := congrFun h k
    rw [ev_apply] at hx
    simpa only [v, Function.update_self, Pi.zero_apply] using hx
  · funext j
    rw [ev_apply, Pi.zero_apply]
    change ev (v j) x = 0
    unfold v
    by_cases e : j = k
    · subst j
      rw [Function.update_self, h]
    · rw [Function.update_of_ne e, ev_zero]

/-- Detecting model, for any small family of tests. -/
public lemma exists_detect {κ : Type} (ι : κ → Type) (d : Set Coef) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Coef M) (_ : Model M),
      Ghost M d ∧ ∀ k, Detect M (ι k) d := by
  let N (j : Σ k, Set (Circuit (ι k))) := Trial.Q d j.2
  refine ⟨∀ j, N j, inferInstance, inferInstance, inferInstance,
    .pi (N := N) (fun _ => Trial.ghost), fun k s => ?_⟩
  obtain ⟨v, hv⟩ := project (N := N) ⟨k, s⟩ (fun i => Trial.mk d s (Circuit.var i))
  exact ⟨v, fun x => by rw [hv, Trial.ev_mk, Trial.zero]⟩

public lemma fault {ι : Type} {d : Set Coef} {x : Circuit ι}
    (h : ∀ {M : Type} [AddCommGroup M] [Module Coef M] [Model M],
      Ghost M d → ∀ u : ι → M, ev u x = 0) :
    Fault d ∅ x := by
  obtain ⟨M, add, mod, model, hg, det⟩ := exists_detect (fun _ : Unit => ι) d
  obtain ⟨u, test⟩ := det () ∅
  exact (test x).mpr (h hg u)

end Model
end

/-!
# Scalar extension trick

Embed the module of an axial model as a square-zero ideal in a
differential ring. Quotient out its annihilator on the coefficient side.
Then under the defect condition the background is an exact vacuum
in this ring, so we can apply the differential-ring identities.

We also exploit the extension to prove identities in the module with
the scalar tensor tactic.

-/

namespace Model

variable (M : Type) [AddCommGroup M] [Module Coef M]

-- The symmetric action, for forming the trivial square-zero extension.

local instance : Module Coefᵐᵒᵖ M :=
  Module.compHom M (RingEquiv.toOpposite Coef).symm.toRingHom

local instance : IsCentralScalar Coef M := ⟨fun _ _ => rfl⟩

open TrivSqZeroExt in
def kernel : RingCon (TrivSqZeroExt Coef M) where
  r x y := (∀ m : M, x.fst • m = y.fst • m) ∧ x.snd = y.snd
  iseqv := {
    refl := fun _ => ⟨fun _ => rfl, rfl⟩
    symm := fun h => ⟨fun m => (h.1 m).symm, h.2.symm⟩
    trans := fun h k => ⟨fun m => (h.1 m).trans (k.1 m), h.2.trans k.2⟩
  }
  add' h g := by
    simp only [fst_add, snd_add]
    exact ⟨fun m => by rw [add_smul, add_smul, h.1, g.1], by rw [h.2, g.2]⟩
  mul' h g := by
    simp only [fst_mul, snd_mul, op_smul_eq_smul]
    exact ⟨fun m => by rw [mul_smul, mul_smul, h.1, g.1], by rw [h.2, g.2, h.1, g.1]⟩

/-- Trivial square-zero extension `Coef ⊕ M` modulo the annihilator of M. -/
public def Ext := (kernel M).Quotient

@[no_expose] public instance : CommRing (Ext M) :=
  inferInstanceAs (CommRing (kernel M).Quotient)

variable {M}

namespace Ext

def mk (a : Coef) (x : M) : Ext M := (kernel M).toQuotient (a, x)

lemma eq {a b} {x y : M} :
    mk a x = mk b y ↔ (∀ m : M, a • m = b • m) ∧ x = y :=
  ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩

@[elab_as_elim] lemma induction {P : Ext M → Prop} (x) (h : ∀ a y, P (mk a y)) :
    P x := Quotient.inductionOn x (fun _ => h _ _)

lemma add (a b) (x y : M) : mk a x + mk b y = mk (a+b) (x+y) := rfl
lemma mul (a b) (x y : M) : mk a x * mk b y = mk (a*b) (a • y + b • x) := rfl

variable (M)

def fromCoef : Coef →+* Ext M := (kernel M).mk'.comp (TrivSqZeroExt.inlHom Coef M)

@[no_expose] public instance : Algebra ℚ (Ext M) :=
  ((fromCoef M).comp (algebraMap ℚ Coef)).toAlgebra

end Ext

variable (M)
open Ext

public def base : Coef →ₐ[ℚ] Ext M := { fromCoef M with commutes' := fun _ => rfl }

variable {M}

public def embed : M →+ Ext M where
  toFun x := Ext.mk 0 x
  map_zero' := rfl
  map_add' _ _ := by rw [Ext.add, add_zero]

public lemma emb_inj : Function.Injective (embed (M := M)) :=
  fun _ _ h => (eq.mp h).2

lemma base_eq (a : Coef) : base M a = Ext.mk a 0 := rfl

lemma embed_eq (x : M) : embed x = Ext.mk 0 x := rfl

public lemma embed_smul (a : Coef) (x : M) :
    embed (a • x) = base M a * embed x := by
  rw [embed_eq, base_eq, embed_eq, mul, mul_zero, smul_zero, add_zero]

public lemma base_zero {a : Coef} (h : ∀ x : M, a • x = 0) : base M a = 0 :=
  eq.mpr ⟨fun x => (h x).trans (zero_smul _ _).symm, rfl⟩

variable [Model M]

namespace Ext

def d (i : I) : Ext M → Ext M :=
  Quotient.lift (fun p => mk (Coef.diff i p.1) (reg i p.2)) <| by
    intro p q h
    refine eq.mpr ⟨fun x => ?_, congrArg (reg i) h.2⟩
    have g := congrArg (reg i) (h.1 x)
    rw [reg_smul, reg_smul, h.1 (reg i x)] at g
    exact add_right_cancel g

lemma d_mk (i a) (x : M) : d i (mk a x) = mk (Coef.diff i a) (reg i x) := rfl

end Ext

variable (M)

/-- Regular derivatives on the extension ring. -/
public def PDE : Diff I (Ext M) where
  D := d
  add i x y := by
    induction x using Ext.induction
    induction y using Ext.induction
    simp only [add, d_mk, Coef.diff.add, map_add]
  mul i x y := by
    induction x using Ext.induction
    induction y using Ext.induction
    simp only [mul, d_mk, Coef.diff.mul, reg_smul, map_add, add]
    congr 1
    abel
  swap i j x := by
    induction x using Ext.induction
    simp only [d_mk]
    rw [Coef.diff.swap, reg_swap]

public lemma pde_base (i c) : PDE M i (base M c) = base M (Coef.diff i c) := by
  change d i (Ext.mk c 0) = Ext.mk _ _
  rw [d_mk, map_zero]

variable {M}

public lemma pde_embed (i) (x : M) : PDE M i (embed x) = embed (reg i x) := by
  have e : Coef.diff i 0 = 0 :=
    map_zero (AddMonoidHom.mk' _ (Coef.diff.add i))
  change d i (Ext.mk 0 x) = Ext.mk _ _
  rw [d_mk, e]

end Model
end

/-!
## Tensor tactics in the module

`mtens [h,...]` handles a module equality, with supplied rules for
module or coefficient equalities (optionally quantified over indices).
Translates to the extended scalar ring and calls tens_ring.

`xtens (M) [h,...]` handles an extended scalar equality, accepting
rules in any of the three sorts. For both tactics the `!` versions
use default transparency for tensor comparison.
-/

namespace Model

public section

variable (M : Type) [AddCommGroup M] [Module Coef M]

namespace ScalarRules

-- Push the base/embedding into expressions. Specialized rules so
-- we don't push unrelated morphisms.

lemma Badd (x y) : base M (x+y) = base M x + base M y := map_add ..
lemma Bneg (x) : base M (-x) = -(base M x) := map_neg ..
lemma Bsub (x y) : base M (x-y) = base M x - base M y := map_sub ..
lemma Bmul (x y) : base M (x*y) = base M x * base M y := map_mul ..
lemma Bpow (x) (n : ℕ) : base M (x^n) = base M x ^ n := map_pow ..
lemma Bzero : base M 0 = 0 := map_zero ..
lemma Bone : base M 1 = 1 := map_one ..
lemma Bnat (n : ℕ) [n.AtLeastTwo] : base M (no_index (OfNat.ofNat n)) = OfNat.ofNat n := map_ofNat ..
lemma Bsum {ι : Type} [Fintype ι] (f : ι → Coef) :
    base M (∑ i : ι, f i) = ∑ i, base M (f i) := map_sum ..
lemma Bite (p : Prop) [Decidable p] (x y) :
    base M (if p then x else y) = if p then base M x else base M y := apply_ite ..
lemma Brat (q) : base M (algebraMap ℚ Coef q) = algebraMap ℚ _ q := (base M).commutes q
lemma Bhalf : base M Coef.half = algebraMap ℚ _ (1/2) := Brat ..

variable {M}

lemma Mzero : embed (0:M) = 0 := map_zero ..
lemma Madd (x y : M) : embed (x+y) = embed x + embed y := map_add ..
lemma Mneg (x : M) : embed (-x) = -(embed x) := map_neg ..
lemma Msub (x y : M) : embed (x-y) = embed x - embed y := map_sub ..
lemma Msum {ι : Type} [Fintype ι] (f : ι → M) :
    embed (∑ i, f i) = ∑ i, embed (f i) := map_sum ..

lemma Mlift {x y : M} (h : x = y) : embed x = embed y := congrArg embed h
lemma Munlift {x y : M} (h : embed x = embed y) : x = y := emb_inj h

variable (M)

lemma Blift {x y} (h : x = y) : base M x = base M y := congrArg (base M) h

end ScalarRules
end

namespace Tensor

public meta section

open ScalarRules Lean Meta Elab Tactic

def context : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in [``Badd, ``Bneg, ``Bsub, ``Bmul, ``Bpow, ``Bzero, ``Bone, ``Bnat,
    ``Bsum, ``Bite, ``Brat, ``Bhalf,
    ``Mzero, ``Madd, ``Mneg, ``Msub, ``Msum, ``embed_smul] do
      thms ← thms.addConst n
  Simp.mkContext (config := {zeta := true, zetaDelta := false}) (simpTheorems := #[thms])

def parseEq (goal : Expr) : MetaM (Expr × Expr × Expr) := do
  if let some e ← matchEq? goal then return e
  throwError "Not an equality: {goal}"

def sides (ctx : Simp.Context) (ty : Expr) : MetaM (Simp.Result × Simp.Result) := do
  let (_, a, b) ← parseEq ty
  return ((← simp a ctx).1, (← simp b ctx).1)

def rule (ctx : Simp.Context) (M : Expr)
    (stx : TSyntax ``Parser.Tactic.rwRule) : TacticM Expr := withRef stx do
  let `(Parser.Tactic.rwRule| $[←%$rev]? $t) := stx | throwUnsupportedSyntax
  let f ← instantiateMVars (← elabTerm t none)
  forallTelescopeReducing (← inferType f) fun xs body => do
    let (ty, _, _) ← parseEq body
    let mut h := mkAppN f xs
    if ← isDefEq ty M then h ← mkAppM ``Mlift #[h]
    else if ← isDefEq ty (mkConst ``Coef) then h ← mkAppM ``Blift #[M, h]
    let (a, b) ← sides ctx (← inferType h)
    h ← mkEqTrans (← mkEqSymm (← a.getProof)) (← mkEqTrans h (← b.getProof))
    h ← mkExpectedTypeHint h (← mkEq a.expr b.expr)
    if rev.isSome then h ← mkEqSymm h
    mkLambdaFVars xs h

abbrev Rules := Syntax.TSepArray ``Parser.Tactic.rwRule ","

def solve (M? : Option Expr) (rules : Option Rules) (tr := TransparencyMode.reducible) :
    TacticM Unit := withMainContext do
  let ty ← getMainTarget
  let (T, _, _) ← parseEq ty
  let M := M?.getD T
  let ctx ← context
  let facts ← if let some rules := rules then rules.getElems.mapM (rule ctx M) else pure #[]
  let ty' ← if M?.isNone then
    withLocalDeclD `h ty fun h => do inferType (← mkAppM ``Mlift #[h])
  else pure ty
  let (a, b) ← sides ctx ty'
  let p ← TensRing.prove (← mkEq a.expr b.expr) facts tr
  let p ← mkEqTrans (← a.getProof) (← mkEqTrans p (← mkEqSymm (← b.getProof)))
  let p ← if M?.isNone then mkAppM ``Munlift #[p] else pure p
  closeMainGoal `mtens p

scoped syntax &"mtens" (" [" Parser.Tactic.rwRule,* "]")? : tactic
scoped syntax &"mtens!" (" [" Parser.Tactic.rwRule,* "]")? : tactic
scoped syntax &"xtens" " (" term ")" (" [" Parser.Tactic.rwRule,* "]")? : tactic
scoped syntax &"xtens!" " (" term ")" (" [" Parser.Tactic.rwRule,* "]")? : tactic

elab_rules : tactic
  | `(tactic| mtens $[[$rules,*]]?) => solve none rules
  | `(tactic| mtens! $[[$rules,*]]?) => solve none rules .default
  | `(tactic| xtens ($m) $[[$rules,*]]?) =>
      withMainContext do solve (some (← elabTerm m none)) rules
  | `(tactic| xtens! ($m) $[[$rules,*]]?) =>
      withMainContext do solve (some (← elabTerm m none)) rules .default

end
end Tensor

open scoped Tensor

public lemma bracket {M : Type} [AddCommGroup M] [Module Coef M] [Model M]
    (a b) (x : M) :
    der a (der b x) - der b (der a x) =
      ∑ c, Coef.br a b c • der c x := by
  have step u v :
      der u (der v x) =
        ∑ i, (Coef.der u (Coef.frame v i) • reg i x + Coef.frame v i • der u (reg i x)) := by
    rw [der_eq v, map_sum]
    simp only [der_smul]
  rw [step, step]
  simp only [der_eq]
  mtens [fun i j => reg_swap i j x, ← Coef.br_frame a b]

end Model

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
