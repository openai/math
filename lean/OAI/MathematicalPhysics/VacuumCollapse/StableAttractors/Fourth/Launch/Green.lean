module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk.Office
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Adjoint and flux

For Twin we also keep the dual variables in two copies, ordered so
the adjoint is again a Twin; thus the primal-dual pairing flips the
two rows.

This file sets up the reading argument for the launch:
* First the ordinary formal adjoint of an individual block
  (acting over complex fields but coefficients real), and the
  pointwise flux/divergence identity.
* Assemble into Green's formula for a Twin over a clean box
  (`identity`); also price the resulting coefficients.
* For a field `z` solving the adjoint homogeneous equation,
  modulo negligible errors (`Test`), and a `Signal` field u,
  recover the flux between u and z at the seam as a spacetime
  integral ("reading") over the collar of the seam.
* For the retarded solution u, read the test back to the source
  (`Start.reading_source`). Also the flux simplifies to the
  Wronskian if either seam displacement vanishes; this will
  allow us to extract tile frame coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Price

section
namespace Green
open Wave WKB Filter Topology
open Finset hiding Icc left_mem_Icc right_mem_Icc mem_univ

variable {ι : Type} [Fintype ι]
abbrev Mx (ι : Type) := ι → ι → ℝ
abbrev Vec (ι : Type) := ι → ℂ

def trans : Mx ι →L[ℝ] Mx ι :=
  let l : Mx ι →ₗ[ℝ] Mx ι := ⟨⟨fun m i j => m j i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  l.toContinuousLinearMap

def eye : ℝ →L[ℝ] Mx ι := by
  classical
  exact (ContinuousLinearMap.id ℝ ℝ).smulRight (fun i => Pi.single i 1)

def applyMx : Mx ι →L[ℝ] Vec ι →L[ℝ] Vec ι := by
  let l : Mx ι →ₗ[ℝ] Vec ι →ₗ[ℝ] Vec ι := by
    refine LinearMap.mk₂ ℝ (fun m v i => ∑ j, m i j • v j) ?_ ?_ ?_ ?_ <;>
      intros <;> funext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_add,
        add_smul, sum_add_distrib, smul_sum]
    · exact sum_congr rfl fun _ _ => by module
    · exact sum_congr rfl fun _ _ => by module
  exact l.toContinuousBilinearMap

def dot : Vec ι →L[ℝ] Vec ι →L[ℝ] ℂ :=
  (dotProductBilin ℝ ℝ).toContinuousBilinearMap

theorem dot_trans (m : Mx ι) (u v : Vec ι) :
    u ⬝ᵥ applyMx (trans m) v = applyMx m u ⬝ᵥ v := by
  change (∑ i, u i * ∑ j, m j i • v j) = ∑ j, (∑ i, m j i • u i) * v j
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [sum_comm]

theorem apply_eye (r : ℝ) (u : Vec ι) : applyMx (eye r) u = r • u := by
  classical
  funext i
  change (∑ j, (r • ((Pi.single i 1 : ι → ℝ) j)) • u j) = r • u i
  simp [Pi.single_apply]

/-! ## First-order reduction and formal adjoint -/

open ContinuousLinearMap in
def lane (i j : Fin 4) : WP →L[ℝ] ℝ :=
  let w := fst ℝ (Fin 3 → X 3) (X 3)
  let z := snd ℝ (Fin 3 → X 3) (X 3)
  let c (i j : Fin 3) : WP →L[ℝ] ℝ := (proj j).comp ((proj i).comp w)
  let d (i : Fin 3) : WP →L[ℝ] ℝ := (proj i).comp z
  Fin.cases (Fin.cases 0 (fun j => -(d j)) j) (fun i =>
    Fin.cases (-(d i)) (fun j => (-1/2 : ℝ) • (c i j + c j i)) j) i

theorem ell_formula (τ : ℝ) (p : WP) (i j : Fin 4) :
    ell τ p i j = ell τ 0 i j + lane i j p := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [lane, ell, X.cons, WP.c, WP.d, div_mul_eq_mul_div, -smul_add]

def term (e : Option (Fin 4)) : Coeff ι →L[ℝ] Mx ι :=
  (ContinuousLinearMap.proj e).comp (ContinuousLinearMap.snd ..)

def top : Coeff ι →L[ℝ] WP := ContinuousLinearMap.fst ..

variable (A : LinearEq ι)

def walk (j : Fin 4) (x : X 4) : ℝ :=
  ∑ i, lane i j (pd i A.prin x)

/-- Coefficient of the (subtracted) first derivative term in divergence form. -/
def B (j : Fin 4) (x : X 4) : Mx ι :=
  term (some j) (A x) + eye (walk A j x)

/-- Formula for pd j (B j); written out to read off its cost directly. -/
def dB (j : Fin 4) (x : X 4) : Mx ι :=
  term (some j) (pd j A x) + eye (∑ i, lane i j (pds [j, i] A.prin x))

/-- Formal transpose of the block. This leaves the principal part alone. -/
def adj : LinearEq ι := fun x =>
  (A.prin x, fun
    | none => trans (term none (A x)) - ∑ j, trans (dB A j x)
    | some j => -(trans (B A j x)) - eye (walk A j x))

variable {A} {x : X 4} (h : CAt ⊤ A x)

include h

theorem walk_smooth (j) : CAt ⊤ (walk A j) x :=
  ContDiffAt.sum fun _ _ => ((h.clm top).pd _ le_top).clm _

theorem B_smooth (j) : CAt ⊤ (B A j) x :=
  (h.clm _).add ((walk_smooth h j).clm (eye (ι := ι)))

theorem dB_smooth (j) : CAt ⊤ (dB A j) x :=
  ((h.pd _ le_top).clm _).add
    (CAt.clm (ContDiffAt.sum fun _ _ => ((h.clm top).pds _ le_top).clm _) (eye (ι := ι)))

theorem adj_smooth : CAt ⊤ (adj A) x := by
  refine (h.clm top).prodMk (CAt.pi_iff.mpr ?_)
  rintro (_|j)
  · exact ((h.clm (term none)).clm trans).sub (ContDiffAt.sum fun i _ => (dB_smooth h i).clm _)
  · exact ((B_smooth h j).clm trans).neg.sub ((walk_smooth h j).clm (eye (ι := ι)))

theorem B_change (j) : pd j (B A j) x = dB A j x := by
  have hp (i) : CAt ⊤ (pd i A.prin) x := (h.clm top).pd _ le_top
  unfold B
  rw [pd_add _ ((h.clm _).diff le_top) (((walk_smooth h j).clm _).diff le_top),
    pd_clm _ _ (h.diff le_top), pd_clm _ _ ((walk_smooth h j).diff le_top)]
  unfold walk
  rw [pd_sum _ (fun i _ => ((hp i).clm _).diff le_top)]
  simp only [pd_clm _ _ ((hp _).diff le_top)]
  rfl

variable (τ : ℝ) {u z : X 4 → Vec ι}

/-- The raised derivative, giving divergence form for the wave operator. -/
def pole (τ : ℝ) (A : LinearEq ι) (u : X 4 → Vec ι) (i : Fin 4) (x : X 4) : Vec ι :=
  ∑ j, ell τ (A.prin x) i j • pd j u x

theorem ell_smooth (i j) :
    CAt ⊤ (fun y => ell τ (A.prin y) i j) x := by
  have e : (fun y => ell τ (A.prin y) i j) = fun y =>
      ell τ 0 i j + lane i j (A.prin y) := funext fun _ => ell_formula ..
  rw [e]
  exact contDiffAt_const.add ((h.clm top).clm _)

theorem ell_change (i j) :
    pd i (fun y => ell τ (A.prin y) i j) x = lane i j (pd i A.prin x) := by
  have e : (fun y => ell τ (A.prin y) i j) = fun y =>
      ell τ 0 i j + lane i j (A.prin y) := funext fun _ => ell_formula ..
  have hp : CAt ⊤ A.prin x := h.clm top
  rw [e, pd_add _ (differentiableAt_const _) ((hp.clm _).diff le_top),
    pd_clm _ _ (hp.diff le_top), pd_const, zero_add]

theorem pole_smooth (hu : CAt ⊤ u x) (i) : CAt ⊤ (pole τ A u i) x :=
  ContDiffAt.sum fun j _ => (ell_smooth h τ i j).smul (hu.pd _ le_top)

theorem divergence (hu : CAt ⊤ u x) :
    op τ A u x = (∑ i, pd i (pole τ A u i) x)
      - (∑ i, applyMx (B A i x) (pd i u x)) - applyMx (term none (A x)) (u x) := by
  have d (i) : pd i (pole τ A u i) x =
      (∑ j, lane i j (pd i A.prin x) • pd j u x) +
      (∑ j, ell τ (A.prin x) i j • pds [i, j] u x) := by
    have du j : CAt ⊤ (pd j u) x := hu.pd j le_top
    unfold pole
    rw [pd_sum _ fun j _ => ((ell_smooth h τ i j).diff le_top).fun_smul ((du j).diff le_top),
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pd_smul _ ((ell_smooth h τ i j).diff le_top) ((du j).diff le_top), ell_change h]
    rfl
  have w : (∑ i, ∑ j, lane i j (pd i A.prin x) • pd j u x) =
      ∑ j, walk A j x • pd j u x := by
    rw [sum_comm]
    simp_rw [walk, sum_smul]
  simp only [d, sum_add_distrib, w, B, map_add, add_apply, apply_eye]
  rw [add_comm, add_sub_add_right_eq_sub, sub_right_comm]
  funext i
  rw [op_eq _ _ (hu.lower le_top)]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rfl

theorem divergence_adj (hz : CAt ⊤ z x) (u : Vec ι) :
    u ⬝ᵥ op τ (adj A) z x =
      (∑ i, u ⬝ᵥ pd i (pole τ A z i) x) +
      (∑ i, applyMx (B A i x) u ⬝ᵥ pd i z x) +
      (∑ i, applyMx (dB A i x) u ⬝ᵥ z x) -
      applyMx (term none (A x)) u ⬝ᵥ z x := by
  have ep : pole τ (adj A) = pole τ A := rfl
  have eb i : B (adj A) i x = -trans (B A i x) := sub_add_cancel _ _
  have ec : term none (adj A x) = trans (term none (A x)) - ∑ i, trans (dB A i x) := rfl
  rw [divergence (adj_smooth h) _ hz, ep, ec]
  simp only [eb, map_sub, map_neg, map_sum, neg_apply, sub_apply, _root_.sum_apply,
    dotProduct_sum, dotProduct_sub, dotProduct_neg, dot_trans, sum_neg_distrib]
  abel

def flow (τ : ℝ) (A : LinearEq ι) (u z : X 4 → Vec ι) (i : Fin 4) (x : X 4) :=
  pole τ A u i x ⬝ᵥ z x - u x ⬝ᵥ pole τ A z i x - applyMx (B A i x) (u x) ⬝ᵥ z x

omit h in
theorem cAt_dot (hu : CAt ⊤ u x) (hz : CAt ⊤ z x) :
    CAt ⊤ (fun y => u y ⬝ᵥ z y) x := (hu.clm dot).clm_apply hz

theorem flow_smooth (hu : CAt ⊤ u x) (hz : CAt ⊤ z x) (i) :
    CAt ⊤ (flow τ A u z i) x :=
  ((cAt_dot (pole_smooth h τ hu _) hz).sub (cAt_dot hu (pole_smooth h τ hz _))).sub
    (cAt_dot (((B_smooth h i).clm applyMx).clm_apply hu) hz)

omit h in
theorem pd_dot (i) (hu : CAt ⊤ u x) (hz : CAt ⊤ z x) :
    pd i (fun y => u y ⬝ᵥ z y) x = pd i u x ⬝ᵥ z x + u x ⬝ᵥ pd i z x :=
  pd_bilinear dot _ (hu.diff le_top) (hz.diff le_top)

theorem flow_div (hu : CAt ⊤ u x) (hz : CAt ⊤ z x) :
    (∑ i, pd i (flow τ A u z i) x) =
      op τ A u x ⬝ᵥ z x - u x ⬝ᵥ op τ (adj A) z x := by
  have d i : pd i (flow τ A u z i) x =
      (pd i (pole τ A u i) x ⬝ᵥ z x + pole τ A u i x ⬝ᵥ pd i z x) -
      (pd i u x ⬝ᵥ pole τ A z i x + u x ⬝ᵥ pd i (pole τ A z i) x) -
      ((applyMx (dB A i x) (u x) + applyMx (B A i x) (pd i u x)) ⬝ᵥ z x +
        applyMx (B A i x) (u x) ⬝ᵥ pd i z x) := by
    have pu := pole_smooth h τ hu i
    have pz := pole_smooth h τ hz i
    have b := B_smooth h i
    have bu := (b.clm applyMx).clm_apply hu
    have e := (cAt_dot pu hz).diff le_top
    have f := (cAt_dot hu pz).diff le_top
    unfold flow
    rw [pd_sub _ (e.fun_sub f) ((cAt_dot bu hz).diff le_top), pd_sub _ e f,
      pd_dot _ pu hz, pd_dot _ hu pz, pd_dot _ bu hz,
      pd_bilinear _ _ (b.diff le_top) (hu.diff le_top), B_change h]
  have sym : (∑ i, pole τ A u i x ⬝ᵥ pd i z x) =
      ∑ i, pd i u x ⬝ᵥ pole τ A z i x := by
    simp only [pole, sum_dotProduct, dotProduct_sum, dotProduct_smul, smul_dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ell_symm]
  rw [divergence h _ hu, divergence_adj h _ hz]
  simp only [d, sub_dotProduct, sum_dotProduct, add_dotProduct,
    sum_add_distrib, sum_sub_distrib, sym]
  abel

omit h

theorem pole_face (t : ℝ) (y : X 3) (hu : CAt ⊤ u (X.cons t y)) (e : slice u t = 0) :
    pole τ A u 0 (X.cons t y) = τ • pd 0 u (X.cons t y) := by
  have vh (i : Fin 3) : pd i.succ u (X.cons t y) = 0 := by
    rw [← pd_slice i (hu.diff le_top), e]
    exact pds_zero [i]
  unfold pole
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [vh, smul_zero, sum_const_zero, add_zero]
  rfl

theorem flow_face (t : ℝ) (y : X 3) (hu : CAt ⊤ u (X.cons t y)) (hz : CAt ⊤ z (X.cons t y))
    (e : slice u t = 0 ∨ slice z t = 0) :
    flow τ A u z 0 (X.cons t y) =
      τ • (pd 0 u (X.cons t y) ⬝ᵥ z (X.cons t y) - u (X.cons t y) ⬝ᵥ pd 0 z (X.cons t y)) := by
  unfold flow
  rcases e with e|e
  · have h : u (X.cons t y) = 0 := congrFun e y
    simp [h, pole_face _ _ _ hu e, smul_dotProduct]
  · have h : z (X.cons t y) = 0 := congrFun e y
    simp [h, pole_face _ _ _ hz e, dotProduct_smul]

/-! ## Twin flux -/

abbrev Idx := Twin.Idx

def flip : Vec (Idx ι) →L[ℝ] Vec (Idx ι) :=
  ContinuousLinearMap.pi fun i => .proj (!i.1, i.2)

omit [Fintype ι] in
@[simp] theorem flip_twice (v : Vec (Idx ι)) : flip (flip v) = v := by
  funext ⟨b, i⟩; cases b <;> rfl

omit [Fintype ι] in
theorem flip_smul (r : ℂ) (v : Vec (Idx ι)) : flip (r • v) = r • flip v := rfl

def pair (u z : Vec (Idx ι)) : ℂ := u ⬝ᵥ flip z

open ShortWave

theorem pair_split (u z : Vec (Idx ι)) :
    pair u z = proj false u ⬝ᵥ proj true z + proj true u ⬝ᵥ proj false z := by
  rw [pair, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

def dual (P : Twin ι) : Twin ι := Twin.of (adj P.diag) (adj P.off)

def flux (P : Twin ι) (u z : Twin.Field ι ℂ) (i : Fin 4) (x : X 4) :=
  flow 1 P.diag (Twin.row false u) (Twin.row true z) i x +
  flow 1 P.diag (Twin.row true u) (Twin.row false z) i x +
  flow 0 P.off (Twin.row false u) (Twin.row false z) i x

variable {P : Twin ι} {u z : Twin.Field ι ℂ}

theorem dual_smooth (hp : CAt ⊤ P x) : CAt ⊤ (dual P) x :=
  (adj_smooth hp.fst).prodMk (adj_smooth hp.snd)

theorem pieces (P : Twin ι) (u : Twin.Field ι ℂ) (x : X 4) :
    proj false (P.act u x) = op 1 P.diag (Twin.row false u) x ∧
    proj true (P.act u x) = op 1 P.diag (Twin.row true u) x +
      op 0 P.off (Twin.row false u) x := by
  simp only [op_one]
  rw [op, zero_smul, zero_sub, ← sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

theorem flux_smooth (hp : CAt ⊤ P x) (hu : CAt ⊤ u x) (hz : CAt ⊤ z x) (i) :
    CAt ⊤ (flux P u z i) x :=
  ((flow_smooth hp.fst _ (hu.row _) (hz.row _) i).add
    (flow_smooth hp.fst _ (hu.row _) (hz.row _) i)).add
    (flow_smooth hp.snd _ (hu.row _) (hz.row _) i)

theorem flux_div (hp : CAt ⊤ P x) (hu : CAt ⊤ u x) (hz : CAt ⊤ z x) :
    (∑ i, pd i (flux P u z i) x) =
      pair (P.act u x) (z x) - pair (u x) ((dual P).act z x) := by
  have hd : CAt ⊤ P.diag x := hp.fst
  have ho : CAt ⊤ P.off x := hp.snd
  have e i := (flow_smooth hd 1 (hu.row false) (hz.row true) i).diff le_top
  have f i := (flow_smooth hd 1 (hu.row true) (hz.row false) i).diff le_top
  have g i := (flow_smooth ho 0 (hu.row false) (hz.row false) i).diff le_top
  have projh (u : Twin.Field ι ℂ) b : proj b (u x) = Twin.row b u x := rfl
  unfold flux
  simp only [pd_add _ ((e _).fun_add (f _)) (g _), pd_add _ (e _) (f _), sum_add_distrib]
  rw [flow_div hd _ (hu.row _) (hz.row _), flow_div hd _ (hu.row _) (hz.row _),
    flow_div ho _ (hu.row _) (hz.row _), pair_split, pair_split,
    (pieces P u x).1, (pieces P u x).2, (pieces (dual P) z x).1, (pieces (dual P) z x).2,
    add_dotProduct, dotProduct_add]
  simp only [projh, dual, Twin.diag_of, Twin.off_of]
  abel

theorem flux_zero (hu : u x = 0) (hz : z x = 0) (i) :
    flux P u z i x = 0 := by
  have eu b : Twin.row b u x = 0 := congrArg (proj b) hu
  have ez b : Twin.row b z x = 0 := congrArg (proj b) hz
  simp [flux, flow, eu, ez]

def wr (u z : Twin.Field ι ℂ) (x : X 4) : ℂ :=
  pair (pd 0 u x) (z x) - pair (u x) (pd 0 z x)

theorem flux_face (t : ℝ) (y : X 3) (hu : CAt ⊤ u (X.cons t y)) (hz : CAt ⊤ z (X.cons t y))
    (e : slice u t = 0 ∨ slice z t = 0) :
    flux P u z 0 (X.cons t y) = wr u z (X.cons t y) := by
  have h b b' : slice (Twin.row b u) t = 0 ∨ slice (Twin.row b' z) t = 0 :=
    e.imp (fun h => funext fun _ => congrArg (proj b) (congrFun h _))
      (fun h => funext fun _ => congrArg (proj b') (congrFun h _))
  have dv {v : Twin.Field ι ℂ} (hv : CAt ⊤ v (X.cons t y)) b :
      pd 0 (Twin.row b v) (X.cons t y) = proj b (pd 0 v (X.cons t y)) :=
    pd_clm _ (proj (ι := ι) b) (hv.diff le_top)
  simp only [flux, flow_face _ _ _ (hu.row _) (hz.row _) (h _ _), dv hu, dv hz,
    one_smul, zero_smul, add_zero, wr, pair_split]
  exact sub_add_sub_comm ..

/-! ## Divergence theorem on a cylinder -/

open Set MeasureTheory
variable {b : ShortWave.Box}

def low (b : ShortWave.Box) := X.cons b.lo (fun i => b.x i - b.r)
def high (b : ShortWave.Box) := X.cons b.hi (fun i => b.x i + b.r)

theorem zone (hr : 0 ≤ b.r) :
    b.zone = Icc (low b) (high b) := by
  ext p
  change (p 0 ∈ Icc b.lo b.hi ∧ dist (X.tail p) b.x ≤ b.r) ↔
    low b ≤ p ∧ p ≤ high b
  change _ ↔ (∀ i, _) ∧ (∀ i, _)
  rw [← forall_and, Fin.forall_fin_succ, dist_pi_le_iff hr]
  simp only [low, high, X.cons, Fin.cons_zero, Fin.cons_succ]
  apply and_congr_right fun _ => forall_congr' fun i => ?_
  exact Set.ext_iff.mp Real.closedBall_eq_Icc (p i.succ)

def face (b : ShortWave.Box) (i : Fin 4) :=
  Icc (low b ∘ i.succAbove) (high b ∘ i.succAbove)

theorem cylinder_div (hr : 0 ≤ b.r) (hl : b.lo ≤ b.hi)
    {F : Fin 4 → X 4 → ℂ} (hs : ∀ i, COn ⊤ (F i) b.zone)
    (lat : ∀ p ∈ b.zone, b.r ≤ dist (X.tail p) b.x → ∀ i, F i p = 0) :
    (∫ p in b.zone, ∑ i, pd i (F i) p) =
      (∫ y, F 0 (X.cons b.hi y) ∂(volume.restrict (face b 0))) -
      (∫ y, F 0 (X.cons b.lo y) ∂(volume.restrict (face b 0))) := by
  have lh : low b ≤ high b := by
    intro i
    cases i using Fin.cases with
    | zero => exact hl
    | succ i =>
      simp only [low, high, X.cons, Fin.cons_succ]
      price
  rw [zone hr] at hs lat ⊢
  have hc (i) : ContinuousOn (F i) (Icc (low b) (high b)) :=
    fun p hp => (hs i p hp).continuousAt.continuousWithinAt
  refine (integral_divergence_of_hasFDerivAt_off_countable' _ _ lh F
    (fun i => fderiv ℝ (F i)) ∅ countable_empty hc ?d ?int).trans ?_

  case d =>
    rintro p ⟨hp, _⟩ i
    have hi := hs i p ⟨fun j => (hp j trivial).1.le, fun j => (hp j trivial).2.le⟩
    exact (hi.diff le_top).hasFDerivAt
  case int =>
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    intro p hp
    have h : CAt ⊤ (fun p => ∑ i, pd i (F i) p) p :=
      ContDiffAt.sum fun i _ => (hs i p hp).pd _ le_top
    exact h.continuousAt.continuousWithinAt
  rw [sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [Fin.insertNth_zero, cast_eq]
    rfl
  · intro i _ hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have lat' {t} (ht : t ∈ Icc (low b i.succ) (high b i.succ)) (hv : |t-b.x i| = b.r) :
        (∫ y in face b i.succ, F i.succ (i.succ.insertNth t y)) = 0 := by
      rw [← integral_zero _ ℂ (μ := volume.restrict (face b i.succ))]
      refine setIntegral_congr_fun measurableSet_Icc (fun y hy => lat _
        (Fin.insertNth_mem_Icc.mpr ⟨ht, hy⟩) ?_ _)
      apply le_trans _ (dist_le_pi_dist _ _ i)
      rw [Real.dist_eq]
      change b.r ≤ |(i.succ.insertNth t y : X 4) i.succ - b.x i|
      rw [Fin.insertNth_apply_same, hv]
    unfold face at lat'
    rw [lat' (right_mem_Icc.mpr (lh _)), lat' (left_mem_Icc.mpr (lh _)), sub_self]
    · simp [low, X.cons, abs_of_nonneg hr]
    · simp [high, X.cons, abs_of_nonneg hr]

def trace (P : Twin ι) (u z : Twin.Field ι ℂ) (t : ℝ) :=
  ∫ y, flux P u z 0 (X.cons t y)

theorem pole_congr {u v : X 4 → Vec ι} (i) (e : u =ᶠ[𝓝 x] v) :
    pole τ A u i x = pole τ A v i x := by
  simp only [pole, pd_congr _ e]

theorem flow_congr {u v z w : X 4 → Vec ι} (i)
    (e : u =ᶠ[𝓝 x] v) (f : z =ᶠ[𝓝 x] w) :
    flow τ A u z i x = flow τ A v w i x := by
  rw [flow, flow, pole_congr τ i e, pole_congr τ i f, e.eq_of_nhds, f.eq_of_nhds]

theorem flux_congr {v w : Twin.Field ι ℂ}
    (e : u =ᶠ[𝓝 x] v) (f : z =ᶠ[𝓝 x] w) :
    flux P u z 0 x = flux P v w 0 x := by
  simp only [flux, flow_congr _ _ (Twin.row_congr e _) (Twin.row_congr f _)]

theorem flux_germ (e : u =ᶠ[𝓝 x] 0 ∨ z =ᶠ[𝓝 x] 0) :
    flux P u z 0 x = 0 := by
  have pv (A : LinearEq ι) (τ) : pole τ A 0 0 x = 0 := by
    have e (j) : pd j 0 x = (0 : Vec ι) := pds_zero [j]
    simp [pole, e]
  rcases e with e|e
  · rw [flux_congr e EventuallyEq.rfl]
    simp [flux, flow, pv]
  · rw [flux_congr EventuallyEq.rfl e]
    simp [flux, flow, pv]

/-- Green's formula for the Twin; the current vanishes at the spatial boundary. -/
theorem identity (hr : 0 ≤ b.r) (hl : b.lo ≤ b.hi)
    (hp : COn ⊤ P b.zone) (hu : COn ⊤ u b.slab) (hz : COn ⊤ z b.slab)
    (lat : ∀ p ∈ b.slab, b.r ≤ dist (X.tail p) b.x → u p = 0 ∧ z p = 0) :
    (∫ p in b.zone, pair (P.act u p) (z p) - pair (u p) ((dual P).act z p)) =
      trace P u z b.hi - trace P u z b.lo := by
  have hm : MeasurableSet b.zone := by rw [zone hr]; exact measurableSet_Icc
  refine (setIntegral_congr_fun hm
    (fun p i => (flux_div (hp p i) (hu p i.1) (hz p i.1)).symm)).trans ?_
  refine (cylinder_div hr hl
    (fun _ p i => flux_smooth (hp p i) (hu p i.1) (hz p i.1) _)
    (fun p i v => flux_zero (lat p i.1 v).1 (lat p i.1 v).2)).trans ?_

  have endcap {t} (ht : t ∈ b.I) :
      (∫ y in face b 0, flux P u z 0 (X.cons t y)) = trace P u z t := by
    have hs (y) : X.cons t y ∈ b.slab := ht
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    have v : b.r ≤ dist (X.tail (X.cons t y)) b.x := by
      by_contra! h
      have i : X.cons t y ∈ b.zone := ⟨hs y, h.le⟩
      have r : X.cons t y = Fin.insertNth 0 t y := by
        simp [X.cons]
      rw [zone hr, r, Fin.insertNth_mem_Icc] at i
      exact hy i.2
    exact flux_zero (lat _ (hs y) v).1 (lat _ (hs y) v).2 _
  rw [endcap ⟨hl, le_rfl⟩, endcap ⟨le_rfl, hl⟩]

/-! ## Adjoint coefficients -/

theorem adj_tame {K : Scale} {A : ℋ (LinearEq ι)} {x : ℋ (X 4)} {σ b : ℝ}
    (f : ℋ (X 4 → X 4))
    (ha : K.Tame x σ b (fun y => A (f y)))
    (da : ∀ j, K.Tame x σ b (fun y => pd j A (f y)))
    (dh : ∀ j, K.Tame x σ b (fun y => pd j A.prin (f y)))
    (ddh : ∀ j i, K.Tame x σ b (fun y => pds [j, i] A.prin (f y))) :
    K.Tame x σ b (fun y => adj A (f y)) := by
  have w j : K.Tame x σ b (fun y => walk A j (f y)) :=
    Scale.Tame.sum _ fun i _ => (dh i).clm (lane i j)
  have b0 j : K.Tame x σ b (fun y => B A j (f y)) :=
    (ha.clm _).add ((w j).clm (eye (ι := ι)))
  have db j : K.Tame x σ b (fun y => dB A j (f y)) :=
    ((da j).clm _).add ((Scale.Tame.sum _ fun i _ => (ddh j i).clm (lane i j)).clm (eye (ι := ι)))
  unfold adj
  refine (ha.clm top).prodMk (Scale.Tame.pi ?_)
  rintro (_|j)
  · exact ((ha.clm (term none)).clm trans).sub (Scale.Tame.sum _ fun j _ => (db j).clm trans)
  · exact ((b0 j).clm trans).neg.sub ((w j).clm (eye (ι := ι)))

end Green
end

section
namespace Desk
open Green
open Ep (K)

variable [Epoch] {R : Region} {k : Shape} (q : Desk R k)

def Q [Cur] := dual q.P

variable {p : ℋ (X 4)}

theorem dual_diag (hp : Ev (dist p q.y ≤ 3*√q.c.d)) :
    K.Tame p R.mesh 0 q.Q.diag := by
  have w := q.weather hp
  have a := w.wave k
  have g := w.principal k
  refine Scale.Tame.cap (σ := R.soft) ?_ (by price only [q.cash])
  exact adj_tame id a.tame (fun j => a.high [j] (by simp)) (fun j => g.high [j] (by simp))
    (fun j i => g.high [j, i] (by simp))

theorem dual_off (hp : Ev (dist p q.y ≤ √q.c.d)) :
    K.Tame p R.mesh (2*R.mesh) q.Q.off := by
  have a : K.Tame p R.mesh 0 q.P.off := q.problem.coupled _ hp
  have g := a.clm Green.top
  refine adj_tame id (a.mono ?_) (fun j => (a.pd j).mono ?_)
    (fun j => (g.pd j).mono ?_) (fun j i => (g.pds [j, i]).mono ?_) <;>
    norm_num <;> price only [q.cash]

theorem soft_low {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : ℋ (X 4 → E)} (h : Soft R q.c.S p n A)
    (w : List (Fin 4)) (hw : w.length ≤ n) :
    q.c.S.Bd 0 (pds w A p) := by
  apply Scale.Bd.of_dom
  simpa only [Real.rpow_zero, List.map_const', List.prod_replicate, one_pow, mul_one] using!
    h.low.bound w (by exact_mod_cast hw)

theorem dual_low (hp : Ev (dist p q.y ≤ 3*√q.c.d)) :
    q.c.S.Bd 0 (q.Q.diag p) := by
  have w := q.weather hp
  have a := q.soft_low (w.wave k)
  have g := q.soft_low (w.principal k)
  exact (adj_tame (A := q.P.diag) (x := p) (σ := 0) (fun _ => p)
    (.const (a [] (by simp)))
    (fun j => .const (a [j] (by simp))) (fun j => .const (g [j] (by simp)))
    (fun j i => .const (g [j, i] (by simp)))).val

end Desk
end

namespace Desk
open scoped Dominance
open Green ShortWave Wave Filter Topology Set MeasureTheory
open Ep (K)

variable [Epoch] {R : Region} {k : Shape} (q : Desk R k)

/-! ## Small integrals -/

section
variable {n : ℕ} {D : ℋ (Set (X n))}

def Little (D : ℋ (Set (X n))) : Prop :=
  Ev (IsCompact D ∧ ∃ y, D ⊆ Metric.closedBall y 1)

omit [Epoch]

theorem Little.volume {s : ℋ (Set (X n))} (h : Little D) (hs : Ev (s ⊆ D)) :
    K.Modt (volume.real s) := by
  refine ((K.const_bd (MeasureTheory.volume.real (Metric.closedBall (0 : X n) 1))).mono_left ?_).modt
  evt [h, hs]
  obtain ⟨y, hy⟩ := h.2
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (hs.trans hy) measure_closedBall_lt_top.ne).trans
    (Measure.addHaar_real_closedBall_center ..).le

theorem Little.transfer {f g : ℋ (X n → ℂ)} (h : Little D)
    (hf : Ev (IntegrableOn f D)) (hg : Ev (IntegrableOn g D))
    (he : ∀ p : ℋ (X n), Ev (p ∈ D) → K.Negl (f p - g p)) :
    K.Negl ((∫ p in D, f p) - ∫ p in D, g p) :=
  (Scale.Negl.setIntegral (f := f-g) (h.mono fun h => h.1.measure_lt_top)
    (h.volume (Ev.all (by intro; exact subset_rfl))) he).congr
      ((hf.and hg).mono fun ⟨h, g⟩ => integral_sub h g)

end

section
omit [Epoch]
variable {v w : ℋ (V k)}

theorem pair_bd {a b} (hv : K.Bd a v) (hw : K.Bd b w) :
    K.Bd (a+b) (pair v w) :=
  Scale.of_dom_bd (hv.dom.bilinear (hw.dom.clm Green.flip) dot)
    ((K.pow_mag _).bd.mul (K.pow_mag _).bd)

theorem pair_l (hv : K.Negl v) (hw : K.Modt w) : K.Negl (pair v w) := by
  obtain ⟨b, hb⟩ := hw
  exact fun a => (pair_bd (hv (a-b)) hb).mono (by price)

theorem pair_r (hv : K.Modt v) (hw : K.Negl w) : K.Negl (pair v w) := by
  obtain ⟨a, ha⟩ := hv
  exact fun b => (pair_bd ha (hw (b-a))).mono (by price)

theorem cAt_pair {n : ℕ} {p : X n} {u z : X n → V k} (hu : CAt ⊤ u p) (hz : CAt ⊤ z p) :
    CAt ⊤ (fun y => pair (u y) (z y)) p :=
  (hu.clm dot).clm_apply (hz.clm Green.flip)

theorem nullval {n : ℕ} {D : ℋ (Set (X n))} {p : ℋ (X n)}
    {f : ℋ (X n → V k)} (h : (View.of K D).Null f) (hp : Ev (p ∈ D)) :
    K.Negl (f p) :=
  fun b => (View.bd_bare (d := View.of K D)).mp (h.bd b) p hp

end

/-! ## Reading the flux -/

section
variable [Cur]
def prism : ShortWave.Box := { q.box with lo := q.s - 2*q.c.d, hi := q.s }

/-- Smooth cutoff for a spacetime reading of the flux. -/
def curtain := R.cut (q.s - q.c.d/4)

def clip (z : k.Field) : k.Field := fun p => q.curtain p • z p
def readout (z : k.Field) : k.Field := q.Q.comm q.curtain z

def leaf (u z : k.Field) (p : X 4) : ℂ :=
  -pair (u p) (q.readout z p)

/-- Read off seam data via a spacetime adjoint test. -/
def reading (u z : k.Field) : ℂ :=
  ∫ p in q.prism.zone, q.leaf u z p

def page (u z : k.Field) (p : X 4) : ℂ :=
  pair (q.P.act u p) (z p) - pair (u p) (q.Q.act z p)

end

theorem walls : Ev (
    q.prism.slab ⊆ q.box.slab ∧ q.prism.zone ⊆ q.box.zone ∧
    q.prism.lo ≤ q.prism.hi ∧ 0 < q.prism.r) := by
  evt [q.room] with h
  have e : q.prism.slab ⊆ q.box.slab := by
    intro p hp
    change p 0 ∈ Icc (q.s - 2*q.c.d) q.s at hp
    constructor <;> price!
  refine ⟨e, fun _ h => ⟨e h.1, h.2⟩, ?_⟩
  dsimp only [prism]
  price!

theorem little : Little q.prism.zone := by
  evt [q.room, q.reach, q.walls] with h g w
  constructor
  · rw [zone w.2.2.2.le]
    exact isCompact_Icc
  · refine ⟨q.y, (w.2.1.trans g).trans ?_⟩
    intro p hp
    change dist p q.y < _ at hp
    apply hp.le.trans
    price! only [h.2.2.1]

theorem short_cut : Ev (R.h ≤ q.c.d/16) := by
  unfold Region.h Clock.d
  dominance only [q.good.sub, q.cash]

theorem curtain_tame (p : ℋ (X 4)) : K.Tame p R.mesh 0 q.curtain :=
  R.tame_cut _ _

theorem curtain_sm [Cur] (p : X 4) : CAt ⊤ q.curtain p :=
  R.smooth_cut _ p trivial

theorem box_smooth : Ev (COn ⊤ q.P q.box.zone) :=
  Ev.forall_imp.mpr fun _ hp => (q.zone_tame hp).smooth

theorem wall_smooth : Ev (COn ⊤ q.P q.prism.zone ∧ COn ⊤ q.Q q.prism.zone) := by
  evt [q.walls, q.box_smooth] with w h
  exact ⟨fun p hp => h p (w.2.1 hp), fun p hp => dual_smooth (h p (w.2.1 hp))⟩

/-- Adjoints used for testing. -/
structure Test (z : ℋ k.Field) : Prop extends q.Air 40 z where
  error (p : ℋ (X 4)) : Ev (p ∈ q.prism.zone) → K.Negl (q.Q.act z p)

variable {q} {u v z w : ℋ k.Field} {r r' t : ℝ}

theorem Air.prism_sm (hu : q.Air r u) : Ev (COn ⊤ u q.prism.slab) := by
  evt [hu.sm, q.walls] with h w
  exact fun p hp => h p (w.1 hp)

theorem Test.add (hz : q.Test z) (hw : q.Test w) : q.Test (z+w) := by
  refine ⟨hz.toAir.add hw.toAir, fun p hp => ((hz.error p hp).add (hw.error p hp)).congr ?_⟩
  evt [hz.toAir.prism_sm, hw.toAir.prism_sm, hp] with hz hw hp
  exact (Twin.act_add _ ((hz _ hp.1).lower le_top) ((hw _ hp.1).lower le_top)).symm

theorem Air.leaf_int (hu : q.Air r u) (hz : q.Air t z) :
    Ev (IntegrableOn (q.leaf u z) q.prism.zone) := by
  evt [q.little, q.wall_smooth, hu.prism_sm, hz.prism_sm] with l w vu vz
  refine ContinuousOn.integrableOn_compact l.1 fun p hp => ?_
  have h : CAt ⊤ (q.leaf u z) p :=
    (cAt_pair (vu p hp.1) ((w.2 p hp).twinComm (q.curtain_sm p) (vz p hp.1))).neg
  exact h.continuousAt.continuousWithinAt

theorem Air.page_int (hu : q.Air r u) (hz : q.Air t z) :
    Ev (IntegrableOn (q.page u z) q.prism.zone) := by
  evt [q.little, q.wall_smooth, hu.prism_sm, hz.prism_sm] with l w vu vz
  refine ContinuousOn.integrableOn_compact l.1 fun p hp => ?_
  have a := vu p hp.1
  have b := vz p hp.1
  have h : CAt ⊤ (q.page u z) p :=
    (cAt_pair ((w.1 p hp).act a) b).sub (cAt_pair a ((w.2 p hp).act b))
  exact h.continuousAt.continuousWithinAt

/-- Integrate the current over the short prism. We use this
twice, for the test z and for the version clipped on the left. -/
theorem Air.green (hu : q.Air 50 u) (hz : q.Air 50 z)
    (hb : Ev (∀ y, let p := X.cons q.prism.lo y; u =ᶠ[𝓝 p] 0 ∨ z =ᶠ[𝓝 p] 0)) :
    Ev ((∫ p in q.prism.zone, q.page u z p) = trace q.P u z q.s) := by
  evt [q.room, q.walls, q.wall_smooth, hu.prism_sm, hz.prism_sm, hu.thin, hz.thin, hb]
    with r w s hu hz tu tz hb
  have e : trace q.P u z q.prism.lo = 0 := by
    unfold trace
    rw [show (fun y => flux q.P u z 0 (X.cons q.prism.lo y)) = 0 from
      funext fun y => flux_germ (hb y)]
    simp
  refine (identity w.2.2.2.le w.2.2.1 s.1 hu hz ?_).trans (by rw [e, sub_zero]; rfl)
  intro p hp hl
  change q.box.r ≤ dist (X.tail p) q.box.x at hl
  exact ⟨tu p (w.1 hp) (by price only [r, hl]), tz p (w.1 hp) (by price only [r, hl])⟩

theorem Air.clip (hz : q.Air r z) : q.Air r (q.clip z) := by
  refine ⟨hz.sm.mono fun h p hp => (q.curtain_sm p).smul (h p hp), ?_, fun p hp => ?_⟩
  · evt [hz.thin] with h
    intro p hp i
    rw [Desk.clip, h p hp i, smul_zero]
  · obtain ⟨a, ha⟩ := hz.poly p hp
    exact ((q.curtain_tame _).val.smul ha).modt

/-- Use Green on u and the clipped test. In the bulk integral,
Pu is negligible on the clip and Qz negligible, leaving the
commutator contribution, i.e. the reading. -/
theorem Signal.reading_trace (hu : q.Signal r u) (hz : q.Test z) (hr : r ≤ 50) :
    K.Negl (q.reading u z - trace q.P u z q.s) := by
  have hb : Ev (∀ y, let p := X.cons q.prism.lo y; u =ᶠ[𝓝 p] 0 ∨ q.clip z =ᶠ[𝓝 p] 0) := by
    evt [q.room] with h
    intro y p
    right
    have e : q.curtain =ᶠ[𝓝 p] 0 :=
      R.cut_left (show q.s-2*q.c.d < _ by price!)
    filter_upwards [e] with p hp
    rw [clip, hp, Pi.zero_apply, zero_smul]
    rfl
  have g : Ev ((∫ p in q.prism.zone, q.page u (q.clip z) p) = trace q.P u z q.s) := by
    have e := (hu.toAir.widen hr).green (hz.toAir.clip.widen (by norm_num)) hb
    evt [e, q.room, q.short_cut] with e h i
    refine e.trans (integral_congr_ae
      (Eventually.of_forall fun y => flux_congr EventuallyEq.rfl ?_))
    have h1 : q.curtain =ᶠ[𝓝 (X.cons q.s y)] 1 := R.cut_right (show _ < q.s by price!)
    filter_upwards [h1] with p hp
    rw [clip, hp, Pi.one_apply, one_smul]
  refine (q.little.transfer (hu.toAir.leaf_int hz.toAir)
    (hu.toAir.page_int hz.toAir.clip) ?_).congr (g.mono fun h => by rw [h]; rfl)
  intro p hp
  have hp' : Ev (p ∈ q.box.slab) :=
    (q.walls.and hp).mono fun ⟨w, h⟩ => w.1 h.1

  have h1 : K.Negl (pair (q.P.act u p) (q.clip z p)) := by
    by_cases i : Ev (p ∈ q.col.slab)
    · exact pair_l (nullval hu.solution i) (hz.toAir.clip.poly p hp')
    · rw [← Ev.not_iff] at i
      refine Scale.Negl.zero.congr ?_
      evt [q.room, hp, i] with h hp i
      have ht : p 0 ≤ q.s := hp.1.2
      have h0 : q.curtain p = 0 := R.cut_zero (by
        by_contra! hn
        exact i ⟨by price!, by price!⟩)
      simp [clip, h0, pair]
  have h2 : K.Negl (pair (u p) (q.curtain p • q.Q.act z p)) := by
    refine pair_r (hu.poly p hp') fun a => ?_
    exact ((q.curtain_tame _).val.smul (hz.error p hp a)).mono (by price)
  refine (h2.sub h1).congr (Ev.all ?_)
  intro
  simp only [page, leaf, readout, Twin.comm, pair, map_sub, dotProduct_sub]
  unfold clip
  abel

theorem Start.bottom (hu : q.Start u) :
    Ev (∀ y, u =ᶠ[𝓝 (X.cons q.prism.lo y)] 0) := by
  evt [hu.past, q.small_source, q.room] with hu h r
  intro y
  have t := hu (q.s - 5*q.c.d/4) (fun p hp => not_ne_iff.mp fun hn => hp.not_ge (h p hn).2.1)
  have n : Ioo q.box.lo (q.s-5*q.c.d/4) ∈ 𝓝 q.prism.lo := by
    unfold prism; dsimp; exact Ioo_mem_nhds (by price) (by price)
  filter_upwards [(show ContinuousAt (fun p : X 4 => p 0) (X.cons q.prism.lo y)
    from (continuous_apply _).continuousAt) n] with p hp
  change p 0 ∈ Ioo _ _ at hp
  exact t p ⟨hp.1.le, by price!⟩ hp.2

/-- Use Green on u and the test itself. In the bulk, only
the source term survives to non-negligible order. -/
theorem Start.reading_source (hu : q.Start u) (hz : q.Test z) :
    K.Negl (q.reading u z - ∫ p, pair (q.f p) (z p)) := by
  have g := (hu.toSignal.toAir.widen (by norm_num : (4 : ℝ) ≤ 50)).green
    (hz.toAir.widen (by norm_num)) (hu.bottom.mono fun h y => Or.inl (h y))
  have i : Ev ((∫ p in q.prism.zone, pair (q.f p) (z p)) = ∫ p, pair (q.f p) (z p)) := by
    evt [q.small_source, q.room] with s r
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have e : q.f p = 0 := by
      by_contra n
      apply hp
      obtain ⟨hx, ht⟩ := s p n
      exact ⟨⟨show q.s-2*q.c.d ≤ _ by price! only [ht.1, r.1],
        show _ ≤ q.s by price! only [ht.2, r.1]⟩, hx.trans (show _ ≤ q.box.r by price)⟩
    simp [e, pair]
  have int : Ev (IntegrableOn (fun p => pair (q.f p) (z p)) q.prism.zone) := by
    evt [q.problem.smooth, hz.toAir.prism_sm, q.little] with f z l
    exact ContinuousOn.integrableOn_compact l.1 fun p hp =>
      (cAt_pair (f p trivial) (z p hp.1)).continuousAt.continuousWithinAt
  refine ((hu.toSignal.reading_trace hz (by norm_num)).add
    (q.little.transfer (hu.toSignal.toAir.page_int hz.toAir) int ?_)).congr
      ((g.and i).mono fun ⟨g, i⟩ => by rw [g, i]; abel)
  intro p hp
  have hp' : Ev (p ∈ q.box.slab) := (q.walls.and hp).mono fun ⟨w, h⟩ => w.1 h.1
  refine (pair_r (hu.poly p hp') (hz.error p hp)).neg.congr ?_
  evt [hu.eqn, hp'] with e hp
  rw [page, e hp]
  abel

open Run

section
variable [Cur]

/-- Tile test for extracting a single frame coefficient. -/
def stencil (a : Atom R k) (y : X 3) : V k :=
  Green.flip (Torus.cvol 3 • star (stamp a y))

theorem coeff_pair (f : X 3 → V k) (a : Atom R k) :
    coeff f a = ∫ y, pair (f y) (stencil a y) := by
  unfold coeff Grid.euCoeff
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [pair, stencil, flip_twice, dotProduct_smul, stamp, Pi.star_single, dotProduct_single]
  rw [mul_comm]
  rfl

theorem stencil_smooth (a : Atom R k) : COn ⊤ (stencil a) Set.univ := by
  intro y _
  have h : CAt ⊤ (stamp a) y :=
    ((contDiff_single _ _ _).comp (R.grid.euAtom_smooth a.tile)).contDiffAt
  exact CAt.clm ((show CAt ⊤ (fun _ => Torus.cvol 3) y from contDiffAt_const).smul
    (h.clm (starL ℝ (A := V k)).toContinuousLinearMap)) Green.flip

end

/-- Read velocity if displacement vanishes. -/
theorem Signal.extract_velocity (hu : q.Signal r u) (hz : q.Test z) (hr : r ≤ 50)
    {a : ℋ (Atom R k)} (h0 : Ev (q.D u = 0)) (hd : Ev (q.D z = stencil a)) :
    K.Negl (q.reading u z - coeff (q.N u) a) := by
  refine (hu.reading_trace hz hr).congr ?_
  evt [hu.sm, hz.sm, q.seam, h0, hd] with u' z' t h0 hd
  rw [coeff_pair]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h : X.cons q.s y ∈ q.box.slab := t
  have e : u (X.cons q.s y) = 0 := congrFun h0 y
  have e' : z (X.cons q.s y) = _ := congrFun hd y
  dsimp only
  rw [flux_face _ _ (u' _ h) (z' _ h) (Or.inl h0), wr, e, e']
  simp only [pair, zero_dotProduct, sub_zero]
  rfl

/-- Read displacement if test displacement vanishes. -/
theorem Signal.extract_disp (hu : q.Signal r u) (hz : q.Test z) (hr : r ≤ 50)
    {a : ℋ (Atom R k)} (h0 : Ev (q.D z = 0))
    (hn : (View.all K (X 3)).Null (q.N z - -stencil a)) :
    K.Negl (q.reading u z - coeff (q.D u) a) := by
  let D : ℋ (Set (X 3)) := Metric.closedBall q.ox 1
  have hc : Little D := Ev.all ⟨isCompact_closedBall _ _, _, subset_rfl⟩
  let bill (g : ℋ (X 3 → V k)) : ℋ (X 3 → ℂ) := fun y => pair (q.D u y) (g y)
  have int (g : ℋ (X 3 → V k)) (hg : Ev (COn ⊤ g Set.univ)) : Ev (IntegrableOn (bill g) D) := by
    evt [hu.toAir.smooth_D, hg, hc] with u' hg c
    exact ContinuousOn.integrableOn_compact c.1 fun _ _ =>
      (cAt_pair u'.contDiffAt (hg _ trivial)).continuousAt.continuousWithinAt
  have extend (g : ℋ (X 3 → V k)) : Ev ((∫ y in D, bill g y) = ∫ y, bill g y) := by
    have tiny : Ev (r*q.mark ≤ 1) := by unfold mark Clock.d; dominance only
    evt [tiny, hu.toAir.near] with t n
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
    have hy' : 1 < dist y q.ox := lt_of_not_ge hy
    have far := n.1 y (t.trans_lt hy')
    simp [bill, pair, far]

  have diff (y : ℋ (X 3)) : K.Negl (bill (-q.N z) y - bill (stencil a) y) := by
    have hneg : K.Negl ((q.N z - -stencil a) y) :=
      fun b => View.bd_all.mp (hn.bd b) y
    refine (pair_r (v := q.D u y) (hu.poly _ q.seam) hneg).neg.congr (Ev.all ?_)
    intro
    simp only [bill, pair, Pi.sub_apply, Pi.neg_apply, map_sub, map_neg,
      dotProduct_sub, dotProduct_neg]
    abel
  have err := hc.transfer (int (-q.N z) (hz.toAir.smooth_N.mono fun h y _ => h.neg.contDiffAt))
    (int (stencil a) (Ev.all (stencil_smooth _))) (fun y _ => diff y)
  refine ((hu.reading_trace hz hr).add err).congr ?_
  evt [extend (-q.N z), extend (stencil a), hu.sm, hz.sm, q.seam, h0] with i j u' z' t h0
  have e : trace q.P u z q.s = ∫ y, bill (-q.N z) y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h : X.cons q.s y ∈ q.box.slab := t
    have e : z (X.cons q.s y) = 0 := congrFun h0 y
    dsimp only
    rw [flux_face _ _ (u' _ h) (z' _ h) (Or.inr h0), wr, e]
    simp only [bill, pair, map_zero, dotProduct_zero, zero_sub, Pi.neg_apply,
      map_neg, dotProduct_neg]
    rfl
  rw [e, i, j, sub_add_sub_cancel, coeff_pair]

theorem add_reading (hu : q.Air r u) (hv : q.Air r' v) (hz : q.Test z) :
    Ev (q.reading (u+v) z = q.reading u z + q.reading v z) := by
  evt [hu.leaf_int hz.toAir, hv.leaf_int hz.toAir] with a b
  refine Eq.trans (integral_congr_ae (Eventually.of_forall ?_)) (integral_add a b)
  intro p
  simp only [leaf, pair, Pi.add_apply, add_dotProduct, neg_add]

theorem sub_reading (hu : q.Air r u) (hv : q.Air r' v) (hz : q.Test z) :
    Ev (q.reading (u-v) z = q.reading u z - q.reading v z) := by
  evt [hu.leaf_int hz.toAir, hv.leaf_int hz.toAir] with a b
  refine Eq.trans (integral_congr_ae (Eventually.of_forall ?_)) (integral_sub a b)
  intro p
  simp only [leaf, pair, Pi.sub_apply, sub_dotProduct, neg_sub']

theorem reading_add (hu : q.Air r u) (hz : q.Test z) (hw : q.Test w) :
    Ev (q.reading u (z+w) = q.reading u z + q.reading u w) := by
  evt [hu.leaf_int hz.toAir, hu.leaf_int hw.toAir, q.little,
    hz.toAir.prism_sm, hw.toAir.prism_sm] with a b c hz hw
  refine Eq.trans (setIntegral_congr_fun c.1.measurableSet ?_) (integral_add a b)
  intro p hp
  simp only [leaf, pair, readout]
  rw [Twin.comm_add _ ((q.curtain_sm p).lower le_top)
    ((hz p hp.1).lower le_top) ((hw p hp.1).lower le_top),
    map_add, dotProduct_add, neg_add]

theorem smul_reading [Cur] (a : ℂ) (u z : k.Field) :
    q.reading (a • u) z = a * q.reading u z := by
  simp only [reading, leaf, pair, Pi.smul_apply, smul_dotProduct, smul_eq_mul, ← mul_neg]
  rw [integral_const_mul]

theorem sum_reading {I : ℋ Type} [∀ [Cur], Nonempty I]
    {s : ℋ (Finset I)} {f : ℋ (I → k.Field)} (hz : q.Test z)
    (h : ∀ i : ℋ I, Ev (i ∈ s) → q.Air r (f i)) :
    Ev (q.reading (∑ i ∈ s, f i) z = ∑ i ∈ s, q.reading (f i) z) := by
  have hi : Ev (∀ i ∈ s, IntegrableOn (q.leaf (f i) z) q.prism.zone) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).leaf_int hz.toAir
  evt [hi]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall ?_)) (integral_finsetSum _ hi)
  intro p
  simp [leaf, pair, Finset.sum_apply, sum_dotProduct]

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch
