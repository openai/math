module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Pullback, slicing and geometry-facing contracts

## Pointwise pullback of forms

We use concrete arrays throughout. Includes naturality of the
algebraic residual H, used e.g. to read the residual in an
orthonormal frame.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false
noncomputable section

open scoped Matrix

section
open scoped VRing
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Push a vector-valued tuple by a matrix. -/
def push (P : Mat 4 4) (u : Fin 4 → E) (i : Fin 4) : E :=
  sum4 fun j => P i j • u j

def pull₁ (P : Mat 4 4) (a : Frm E) : Frm E := push Pᵀ a

def pull₂ (P : Mat 4 4) (r : Two E) : Two E :=
  two fun i j => sum4 fun a => sum4 fun b => P a i • P b j • r.get a b

def pull₃ (P : Mat 4 4) (y : Tri E) : Tri E := push P.adjugate y

variable (P Q : Mat 4 4)

lemma sum3_eq {α : Type} [AddCommMonoid α] (x : Fin 3 → α) : sum3 x = ∑ i, x i := by
  rw [Fin.sum_univ_three]
  rfl

lemma sum4_eq {α : Type} [AddCommMonoid α] (x : Fin 4 → α) : sum4 x = ∑ i, x i := by
  rw [Fin.sum_univ_four]
  rfl

lemma push_eq_mulVec (u : V 4) : push P u = P *ᵥ u := funext fun _ => sum4_eq _

lemma push_one (u : Frm E) : push 1 u = u := by
  funext i
  simp [push, sum4_eq, Matrix.one_apply]

lemma push_mul (u : Frm E) : push (P * Q) u = push P (push Q u) := by
  funext i
  simp only [push, sum4_eq, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma push_smul (r : ℝ) (u : Frm E) : push (r • P) u = r • push P u := by
  funext i
  simp only [push, sum4_eq, Matrix.smul_apply, smul_eq_mul, mul_smul, Pi.smul_apply,
    Finset.smul_sum]

lemma pull₁_one (a : Frm E) : pull₁ 1 a = a := by
  rw [pull₁, Matrix.transpose_one, push_one]

lemma pull₁_mul (a : Frm E) : pull₁ (P * Q) a = pull₁ Q (pull₁ P a) := by
  rw [pull₁, Matrix.transpose_mul, push_mul]; rfl

lemma pull₃_one (a : Tri E) : pull₃ 1 a = a := by
  rw [pull₃, Matrix.adjugate_one, push_one]

lemma pull₃_mul (a : Tri E) : pull₃ (P * Q) a = pull₃ Q (pull₃ P a) := by
  rw [pull₃, Matrix.adjugate_mul_distrib, push_mul]; rfl

omit [Module ℝ E] in section

lemma Two.two_get (r : Two E) : two r.get = r := by
  refine Prod.ext (funext ?_) (funext ?_) <;> intro i <;> fin_cases i <;> rfl

lemma Two.get_flip (r : Two E) (i j : Fin 4) : r.get i j = -r.get j i := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (neg_neg _).symm | exact (neg_zero (G := E)).symm

end

lemma get_two {r : Fin 4 → Fin 4 → E} (h : ∀ i j, r i j = -r j i) (i j : Fin 4) :
    (two r).get i j = r i j := by
  have d (i) : (0:E) = r i i := by
    have : (2:ℝ) • r i i = 0 := by rw [two_smul]; nth_rw 1 [h i i]; rw [neg_add_cancel]
    exact ((smul_eq_zero.mp this).resolve_left (by norm_num)).symm
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact d _ | exact (h _ _).symm

lemma pull₂_get (r : Two E) (i j : Fin 4) :
    (pull₂ P r).get i j = sum4 fun a => sum4 fun b => P a i • P b j • r.get a b := by
  apply get_two
  intro i j
  simp only [sum4_eq, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Two.get_flip, smul_neg, smul_neg, smul_comm]

omit [Module ℝ E] in
lemma Two.ext {r s : Two E} (h : ∀ i j, r.get i j = s.get i j) : r = s := by
  rw [← r.two_get, ← s.two_get, show r.get = s.get by funext i j; exact h i j]

lemma pull₂_one (r : Two E) : pull₂ 1 r = r := by
  refine Two.ext fun i j => ?_
  simp [pull₂_get, sum4_eq, Matrix.one_apply]

lemma pull₂_mul (r : Two E) : pull₂ (P * Q) r = pull₂ Q (pull₂ P r) := by
  refine Two.ext fun i j => ?_
  simp only [pull₂_get, sum4_eq, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  have last (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E) :
      ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
    rw [Finset.sum_comm (f := fun d a => ∑ b, ∑ c, F a b c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [last, last, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm (P x a) (Q a i), smul_comm (P y b) (Q b j), smul_comm (P x a) (Q b j)]

/-- The explicit version lets `vring` reduce. -/
def adj (P : Mat 4 4) : Mat 4 4 := Matrix.of fun i j =>
  let t := P.submatrix j.succAbove i.succAbove
  (-1) ^ ((j : ℕ) + i) *
    (t 0 0 * t 1 1 * t 2 2 - t 0 0 * t 1 2 * t 2 1 - t 0 1 * t 1 0 * t 2 2 +
      t 0 1 * t 1 2 * t 2 0 + t 0 2 * t 1 0 * t 2 1 - t 0 2 * t 1 1 * t 2 0)

lemma adj_eq : P.adjugate = adj P := by
  funext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  rfl

lemma hWedge_pull (e : Frm (V 4)) (r : Two LorAlg) :
    hWedge (pull₁ P e) (pull₂ P r) = pull₃ P (hWedge e r) := by
  rw [pull₃, adj_eq]
  vring

lemma push_sub (x y : Frm E) : push P (x-y) = push P x - push P y := by
  funext
  simp only [push, Pi.sub_apply, sum4_eq, smul_sub, Finset.sum_sub_distrib]

lemma push_hTarget (Ω : ℝ) (Y : Current) : push P (hTarget Ω Y) = hTarget Ω (push P Y) := by
  vring

lemma resH_pull (Ω : ℝ) (e : Frm (V 4)) (r : Two LorAlg) (Y : Current) :
    resH Ω (pull₁ P e) (pull₂ P r) (pull₃ P Y) = pull₃ P (resH Ω e r Y) := by
  rw [resH, resH, hWedge_pull]
  unfold pull₃
  rw [push_sub, push_hTarget]

lemma legs_pull (A : Frm TAlg) : legs (pull₁ P A) = pull₁ P (legs A) := by
  rfl

lemma legsMat_pull (e : Frm (V 4)) : legsMat (pull₁ P e) = legsMat e * P := by
  funext a i
  simp [legsMat, pull₁, push, sum4_eq, Matrix.mul_apply, mul_comm]

lemma pull₃_inv_formula (h : P.det ≠ 0) (x : Tri E) :
    pull₃ P x = P.det • push P⁻¹ x := by
  have he : P.adjugate = P.det • P⁻¹ := by
    rw [← mul_one P.adjugate, ← Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr h),
      ← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [pull₃, he, push_smul]

end

/-! ## Horizontal trace

`SliceCons u x Y₀` is the pullback of the four residual equations to
a horizontal slice. It only uses the pulled-back fields `u` and the
source charge density `Y₀`.
-/

open Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

abbrev Sp3 (α : Type) := Fin 3 → α

section
open SmoothBranching.Extensions

variable {E : Type}

/-- Curl, as an operation on all partials of a one-form. -/
def curl3 [Sub E] (da : Sp3 (Sp3 E)) : Sp3 E :=
  row3 (da 1 2 - da 2 1) (da 2 0 - da 0 2) (da 0 1 - da 1 0)

def div3 [Add E] (da : Sp3 (Sp3 E)) : E :=
  sum3 fun i => da i i

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def parts3 (f : V 3 → E) (x : V 3) : Sp3 E := fun i => pd i f x

lemma parts3_congr {x : V 3} {f g : V 3 → E} (h : f =ᶠ[𝓝 x] g) :
    parts3 f x = parts3 g x := funext fun _ => h.pd_eq

variable {t : ℝ} {x : V 3}

lemma parts3_slice {f : V 4 → E} (hf : DifferentiableAt ℝ f (tx t x)) :
    parts3 (fun y => f (tx t y)) x = tail (parts f (tx t x)) :=
  funext (pd_tx_right hf)

lemma parts3_proj_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : V 4 → E} (hf : DifferentiableAt ℝ f (tx t x)) :
    parts3 (fun y => L (f (tx t y))) x = fun i => L (parts f (tx t x) i.succ) := by
  exact funext fun i =>
    (pd_tx_right (L.differentiableAt.comp _ hf) i).trans (pd_clm_comp L hf)

def tailCL : Frm E →L[ℝ] Sp3 E :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

lemma curl3_slice {f : V 4 → Frm E} (hf : DifferentiableAt ℝ f (tx t x)) :
    curl3 (parts3 (fun y => tail (f (tx t y))) x) =
      (d₁ (parts f (tx t x))).2 :=
  congrArg curl3 (parts3_proj_slice tailCL hf)

lemma div3_slice {f : V 4 → Two E} (hf : DifferentiableAt ℝ f (tx t x)) :
    div3 (parts3 (fun y => (f (tx t y)).2) x) =
      d₂ (parts f (tx t x)) 0 :=
  congrArg div3 (parts3_proj_slice (ContinuousLinearMap.snd ℝ ..) hf)

end

def RawSp := Tcr × Sp3 TAlg × Sp3 LorAlg
cefe_inst RawSp as Tcr × Sp3 TAlg × Sp3 LorAlg

def ResSp := Sp3 Tcr × Sp3 TAlg × LorAlg × HP
cefe_inst ResSp as Sp3 Tcr × Sp3 TAlg × LorAlg × HP

def RawSp.I (u : RawSp) := u.1
def RawSp.A (u : RawSp) := u.2.1
def RawSp.r (u : RawSp) := u.2.2
def RawSp.incl (u : RawSp) : Raw := (u.I, Fin.cons 0 u.A, 0, u.r)

def Raw.spatial (z : Raw) : RawSp := (z.I, tail z.A, z.r.2)

def Res.spatial (r : Res) : ResSp := (tail r.E, r.F.2, r.G 0, r.H 0)

def hWedgeSp (e : Sp3 (V 4)) (r : Sp3 LorAlg) : HP :=
  let W (i) : HP := ((r i).act (e i), (r i).dual.act (e i))
  W 2 + W 0 + W 1

def pair3 {E F : Type} (b : E → E → F) (a : Sp3 E) : Sp3 F :=
  row3 (b (a 1) (a 2)) (b (a 2) (a 0)) (b (a 0) (a 1))

/-- Slice residuals from the exterior derivatives (`dI` mixed
derivative slots omitted, `dA` only spatial curl, `dr` the
three-index spatial slot). -/
def unsplitSp (u : RawSp) (dI : Sp3 Tcr) (dA : Sp3 TAlg) (dr : LorAlg) (Y₀ : V 4) : ResSp :=
  (dI + (fun i => (u.A i).act u.I),
   dA + pair3 TAlg.br u.A - (fun i => insertJ u.I (u.r i)),
   dr + sum3 (fun i => (u.A i).op (u.r i)) + (skew u.I.n Y₀).dual,
   hWedgeSp (fun i => (u.A i).e) u.r - (0, u.I.Ω • Y₀))

lemma unsplitSp_eq (z : Raw) (dI : Frm Tcr) (dA : Two TAlg) (dr : Tri LorAlg) (Y : Current) :
    unsplitSp z.spatial (tail dI) dA.2 (dr 0) (Y 0) = (unsplit z dI dA dr Y).spatial := rfl

def SliceCons (u : V 3 → RawSp) (x : V 3) (Y₀ : V 4) : Prop :=
  unsplitSp (u x)
    (parts3 (fun y => (u y).I) x)
    (curl3 (parts3 (fun y => (u y).A) x))
    (div3 (parts3 (fun y => (u y).r) x))
    Y₀ = 0

lemma SliceCons.congr {u v : V 3 → RawSp} {x : V 3} {Y₀ : V 4}
    (h : SliceCons u x Y₀) (e : u =ᶠ[𝓝 x] v) : SliceCons v x Y₀ := by
  unfold SliceCons at *
  have i := parts3_congr (e.fun_comp RawSp.I)
  have a := parts3_congr (e.fun_comp RawSp.A)
  have r := parts3_congr (e.fun_comp RawSp.r)
  unfold Function.comp at i a r
  rw [← e.self_of_nhds, ← i, ← a, ← r]
  exact h

theorem sliceCons_iff {X : V 4 → Raw} {t : ℝ} {x : V 3}
    (hX : DifferentiableAt ℝ X (tx t x)) (Y : Current) :
    SliceCons (fun y => (X (tx t y)).spatial) x (Y 0) ↔
      (unsplitAt X (tx t x) Y).spatial = 0 := by
  rw [SliceCons]
  change unsplitSp _
    (parts3 (fun y => (X (tx t y)).I) x)
    (curl3 (parts3 (fun y => tail (X (tx t y)).A) x))
    (div3 (parts3 (fun y => (X (tx t y)).r.2) x))
    _ = 0 ↔ _
  rw [parts3_slice (f := fun z => (X z).I) hX.fst, curl3_slice (f := fun z => (X z).A) hX.snd.fst,
    div3_slice (f := fun z => (X z).r) hX.snd.snd, unsplitSp_eq]
  rfl

theorem sliceCons_of_unsplit {X : V 4 → Raw} {t : ℝ} {x : V 3} {Y : Current}
    (hX : DifferentiableAt ℝ X (tx t x)) (h : unsplitAt X (tx t x) Y = 0) :
    SliceCons (fun y => (X (tx t y)).spatial) x (Y 0) := by
  rw [sliceCons_iff hX, h]; rfl

def rawSpCL : Raw →L[ℝ] RawSp :=
  LinearMap.toContinuousLinearMap {
    toFun := Raw.spatial
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-! ## CEFE contracts for the frame geometry bridge -/

/-- Positive-first-component timelike. -/
def timelike (u : V 4) : Prop := 0 < u 0 ∧ mdot u u < 0

/-- m takes coordinate vectors to internal vectors, with dt timelike. -/
structure TimeFrame (m : Mat 4 4) : Prop where
  det : m.det ≠ 0
  dt : timelike (m⁻¹ 0)

/-- In addition, (1,v) is timelike. -/
structure Thread (m : Mat 4 4) (v : V 3) : Prop extends TimeFrame m where
  time : timelike (m *ᵥ join 1 v)

def applyT {E : Type} [Add E] [SMul ℝ E] (v : V 3) (a : Frm E) : E :=
  a 0 + sum3 (fun i => v i • a i.succ)

class CoreAPI : Prop where
  /-- G follows by compatibility off the zero set. -/
  get_G {X : V 4 → Raw} {z : V 4} (hX : ContDiffAt ℝ 2 X z)
      (hΩ : (X z).I.Ω ≠ 0) (hE : (unsplitAt X z 0).E = 0)
      (hF : ∀ᶠ w in 𝓝 z, (unsplitAt X w 0).F = 0)
      {Y : Current} (hH : (unsplitAt X z Y).H = 0) :
      unsplitAt X z Y = 0

  /-- With spacelike slicing, the spatial pairs and H determine r. -/
  resH_det {Ω : ℝ} {e : Frm (V 4)} {Y : Current} {r s : Two LorAlg}
      (ht : TimeFrame (legsMat e))
      (h : resH Ω e r Y = resH Ω e s Y)
      (hr : r.2 = s.2) : r = s

  /-- Local uniqueness in a common threading gauge. -/
  unique {t : ℝ} {x : V 3} {X X' : V 4 → Raw} {v : V 4 → V 3}
      (hX : ContDiffAt ℝ 3 X (tx t x)) (hX' : ContDiffAt ℝ 3 X' (tx t x))
      (hv : ContDiffAt ℝ 3 v (tx t x))
      (ht : Thread (X (tx t x)).cof (v (tx t x)))
      (eqn : ∀ᶠ z in 𝓝 (tx t x), unsplitAt X z 0 = 0)
      (eqn' : ∀ᶠ z in 𝓝 (tx t x), unsplitAt X' z 0 = 0)
      (gauge : ∀ᶠ z in 𝓝 (tx t x), applyT (v z) (X z).A = applyT (v z) (X' z).A)
      (data : ∀ᶠ y in 𝓝 x, (X (tx t y)).spatial = (X' (tx t y)).spatial) :
      X =ᶠ[𝓝 (tx t x)] X'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
