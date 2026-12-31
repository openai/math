module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionAlgebraStabilizer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Reflection symmetries of the action

The fiber symmetry part of reflection. Low-degree representations,
covariance formulas, and traces at the fixed locus. Provides
`ReflectionAPI`, `CovarianceAPI`, `SymmetryAPI`, `EdgeAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily
open CEFE Matrix Reflection
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-!
## Polynomial orthogonal actions on tensor fibers

An important property in ADS is that reflection acts on fields by
pullback **and** a fiber action of low polynomial degree (allowing
frequency shift bounds). Here we prove orthogonality, low degree,
and the elementary group representation properties for the various
tensor and field actions.

Provides `ReflectionAPI`.
-/

section
namespace SpherePoly

variable {d : ℕ} {f : S3 → ℝ}

theorem smooth (h : SpherePoly d f) : Cm S3 ∞ f := by
  induction h with
  | const => exact cm_const
  | coord i => exact cm_pi.mp (sph.cm_incl (n := 3)) i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ _ a => exact a

theorem num (x : ℝ) : SpherePoly d (fun _ => x) :=
  (const x).mono (Nat.zero_le d)

theorem plus {g} (h : SpherePoly d f) (k : SpherePoly d g) :
    SpherePoly d (fun q => f q + g q) := h.add k

theorem times {e g} (h : SpherePoly d f) (k : SpherePoly e g) :
    SpherePoly (d + e) (fun q => f q * g q) := h.mul k

theorem neg (h : SpherePoly d f) : SpherePoly d (fun q => -f q) := by
  simpa only [Nat.add_zero, mul_neg_one] using h.times (const (-1))

variable {I : Type} [Fintype I]

theorem sum {g : I → S3 → ℝ} (h : ∀ i, SpherePoly d (g i)) :
    SpherePoly d (fun q => ∑ i, g i q) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact num 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).plus ih

theorem pi {E : Type} [AddCommGroup E] [Module ℝ E] {g : S3 → I → E}
    (l : (I → E) →ₗ[ℝ] ℝ)
    (h : ∀ i (m : E →ₗ[ℝ] ℝ), SpherePoly d (fun q => m (g q i))) :
    SpherePoly d (fun q => l (g q)) := by
  classical
  have eq : g = fun q => ∑ i, Pi.single i (g q i) := by
    funext q i
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [eq]
  simp only [map_sum]
  exact sum (fun i => h i (l.comp (LinearMap.single ℝ (fun _ => E) i)))

theorem linear (l : V 4 →ₗ[ℝ] ℝ) : SpherePoly 1 (fun q => l q.1) := by
  refine pi l fun i m => ?_
  have eq (x : ℝ) : m x = x * m 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  conv => enter [2, q]; rw [eq]
  exact (coord i).times (const (m 1))

/-- Linear family evaluated on the tautological coordinate. -/
theorem quadratic (g : S3 → (V 4 →ₗ[ℝ] ℝ)) (h : ∀ x, SpherePoly 1 (fun q => g q x)) :
    SpherePoly 2 (fun q => g q q.1) := by
  let d := Pack.flat 4
  conv => enter [2, q]; rw [← Pack.sum_vector d q.1]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum (fun i => (coord i).times (h _))

end SpherePoly

namespace Sym

theorem space_smooth (r : Reflection) : Cd S3 S3 ∞ r.space := by
  cases r
  · exact S3.cd_mirror
  · exact S3.cd_inv

theorem space_inv (r : Reflection) (q) : r.space (r.space q) = q := by
  cases r
  · exact S3.mirror_mirror q
  · exact inv_inv q

theorem space_comm (r s : Reflection) (q) : r.space (s.space q) = s.space (r.space q) := by
  have h : (S3.mirror q)⁻¹ = S3.mirror q⁻¹ := Subtype.ext (conjQ_neg q⁻¹.1)
  cases r <;> cases s
  · rfl
  · exact h.symm
  · exact h
  · rfl

theorem map_smooth (r : Reflection) : Cd ESU ESU ∞ r.map := ESU.cd_spatial (space_smooth r)

theorem map_inv (r : Reflection) (p) : r.map (r.map p) = p :=
  Prod.ext rfl (space_inv r p.2)

theorem map_comm (r s : Reflection) (p) : r.map (s.map p) = s.map (r.map p) :=
  Prod.ext rfl (space_comm r s p.2)

theorem space_z (r : Reflection) (q) : S3.z (r.space q) = connSign r * S3.z q := by
  cases r <;> simp only [Reflection.space, S3.z_mirror, connSign, neg_one_mul, one_mul]
  exact S3.z_inv q

theorem rot_eq (q : S3) : rot q = -(S3.rotate q)ᵀ := ESU.mirrorO_eq (0, q)

theorem rot_degree (i j) : SpherePoly 2 (fun q => rot q i j) := by
  simp only [rot_eq, S3.rotate, S3.adj]
  let l := (LinearMap.proj j).comp imQL.toLinearMap
  let m := rightQ (packQ (Pi.single i 1) 0)
  exact (SpherePoly.quadratic (fun q => l.comp ((rightQ q⁻¹.1).comp m))
    (fun x => SpherePoly.linear (l.comp ((leftQ (m x)).comp conjQL)))).neg

theorem rot_orth (q) : (rot q)ᵀ * rot q = 1 := ESU.mirrorO_transpose_mul (0, q)

theorem rot_orth' (q) : rot q * (rot q)ᵀ = 1 := mul_eq_one_comm.mp (rot_orth q)

theorem rot_space (r : Reflection) (q) : rot (r.space q) = (rot q)ᵀ := by
  cases r <;>
    simp only [rot_eq, transpose_neg, Reflection.space, S3.rotate_mirror]
  rw [S3.rotate_inv]

theorem rot4_degree (i j) : SpherePoly 2 (fun q => rot4 q i j) := by
  unfold rot4
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [ESU.spatialBlock_zero_zero, ESU.spatialBlock_zero_succ,
      ESU.spatialBlock_succ_zero, ESU.spatialBlock_succ_succ]
  · exact .num _
  · exact .num _
  · exact .num _
  · exact rot_degree ..

theorem rot4_det (q) : (rot4 q).det = -1 := ESU.mirrorRot_det (0, q)

theorem rot4_orth (q) : (rot4 q)ᵀ * rot4 q = 1 := ESU.mirrorRot_transpose_mul (0, q)

theorem rot4_orth' (q) : rot4 q * (rot4 q)ᵀ = 1 := mul_eq_one_comm.mp (rot4_orth q)

theorem rot4_space (r : Reflection) (q) : rot4 (r.space q) = (rot4 q)ᵀ := by
  unfold rot4
  rw [rot_space, ESU.spatialBlock_transpose]

end Sym
open Action.Sym

section

variable {E F I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [Fintype J]
  {T : S3 → E → E} {U : S3 → F → F} {d : ℕ}
  {e : E ≃ₗ[ℝ] (I → ℝ)} {f : F ≃ₗ[ℝ] (J → ℝ)}

/-! ### Building up turns -/

theorem Turns.prod (h : Turns T d) (g : Turns U d) :
    Turns (fun q (x : E × F) => (T q x.1, U q x.2)) d where
  lin q := {
    map_add := fun _ _ => Prod.ext ((h.lin q).map_add ..) ((g.lin q).map_add ..)
    map_smul := fun _ _ => Prod.ext ((h.lin q).map_smul ..) ((g.lin q).map_smul ..) }
  inv r q x := Prod.ext (h.inv r q x.1) (g.inv r q x.2)
  smooth _ := (h.smooth _).prodMk (g.smooth _)
  degree x l := by
    have eq (a b) : l (a,b) = l (a,0) + l (0,b) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    conv => enter [2, q]; rw [eq]
    exact (h.degree x.1 (l.comp (LinearMap.inl ℝ E F))).plus
      (g.degree x.2 (l.comp (LinearMap.inr ℝ E F)))

theorem UnitTurns.prod (h : UnitTurns T d e) (g : UnitTurns U d f) :
    UnitTurns (fun q (x : E × F) => (T q x.1, U q x.2)) d (Pack.prod e f) where
  toTurns := h.toTurns.prod g.toTurns
  dot _ _ _ := by rw [Pack.dot_prod, Pack.dot_prod, h.dot, g.dot]

theorem Turns.neg (h : Turns T d) : Turns (fun q x => -T q x) d where
  lin q := {
    map_add := fun x y => by rw [(h.lin q).map_add, neg_add]
    map_smul := fun x y => by rw [(h.lin q).map_smul, smul_neg] }
  inv r q x := by rw [(h.lin q).map_neg, neg_neg, h.inv]
  smooth _ := (h.smooth _).neg
  degree x l := by
    simp only [map_neg]
    exact (h.degree x l).neg

theorem UnitTurns.neg (h : UnitTurns T d e) : UnitTurns (fun q x => -T q x) d e where
  toTurns := h.toTurns.neg
  dot _ _ _ := by rw [map_neg, map_neg, neg_dotProduct, dotProduct_neg, neg_neg, h.dot]

theorem Turns.mono (h : Turns T d) {k} (hd : d ≤ k) : Turns T k :=
  { h with degree := fun x l => (h.degree x l).mono hd }

theorem UnitTurns.mono (h : UnitTurns T d e) {k} (hd : d ≤ k) : UnitTurns T k e :=
  ⟨h.toTurns.mono hd, h.dot⟩

namespace Sym

theorem scalar (k) : UnitTurns (fun _ x => x) k Pack.scalar where
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  inv _ _ _ := rfl
  smooth _ := cm_const
  degree _ _ := .num _
  dot _ _ _ := rfl

/-- Turn the entries and rotate the outer index. -/
def row (R : S3 → Matrix J J ℝ) (V : S3 → E → E) (q : S3) (x : J → E) (i : J) : E :=
  ∑ j, R q j i • V q (x j)

structure Orth [DecidableEq J] (R : S3 → Matrix J J ℝ) : Prop where
  degree (i j) : SpherePoly 2 (fun q => R q i j)
  orth (q) : (R q)ᵀ * R q = 1
  space (r : Reflection) (q) : R (r.space q) = (R q)ᵀ

theorem orth3 : Orth rot := ⟨rot_degree, rot_orth, rot_space⟩
theorem orth4 : Orth rot4 := ⟨rot4_degree, rot4_orth, rot4_space⟩

end Sym

variable {R : S3 → Matrix J J ℝ}

theorem Turns.map_sum' (h : Turns T d) (q) (x : J → E) :
    T q (∑ j, x j) = ∑ j, T q (x j) := map_sum ((h.lin q).mk' _) _ _

theorem Turns.row [DecidableEq J] (h : Turns T d) (g : Orth R) :
    Turns (row R T) (d + 2) where
  lin q := by
    constructor
    · intro x y; funext i
      simp only [Sym.row, Pi.add_apply, (h.lin q).map_add, smul_add, Finset.sum_add_distrib]
    · intro s x; funext i
      simp only [Sym.row, Pi.smul_apply, (h.lin q).map_smul, smul_comm _ s, Finset.smul_sum]
  inv r q x := by
    have hh (i j) : ∑ k, R q k i * R q k j = if i = j then 1 else 0 := by
      rw [← Matrix.one_apply, ← g.orth q]
      rfl
    funext i
    simp only [Sym.row, h.map_sum' q, (h.lin q).map_smul, h.inv, Finset.smul_sum,
      smul_smul, g.space, transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hh, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  smooth x := cm_pi.mpr fun i => .sum fun j _ =>
    (g.degree j i).smooth.smul (h.smooth _)
  degree x l := by
    refine SpherePoly.pi l fun i m => ?_
    simp only [Sym.row, map_sum, map_smul, smul_eq_mul]
    rw [Nat.add_comm d 2]
    exact SpherePoly.sum fun j => (g.degree j i).times (h.degree _ m)

/-- Adjoint dot test against arbitrary y. -/
theorem UnitTurns.dot_flip (h : UnitTurns T d e) (r : Reflection) (q x y) :
    e (T q x) ⬝ᵥ e y = e x ⬝ᵥ e (T (r.space q) y) := by
  rw [← h.dot q x, h.inv]

theorem Turns.inv' (h : Turns T d) (r : Reflection) (q x) :
    T (r.space q) (T q x) = x := by
  have k := h.inv r (r.space q) x
  rwa [space_inv] at k

theorem UnitTurns.row [DecidableEq J] (h : UnitTurns T d e) (g : Orth R) :
    UnitTurns (row R T) (d + 2) (Pack.pi J e) where
  toTurns := h.toTurns.row g
  dot q x y := by
    let r := Reflection.wall
    rw [Pack.dot_pi, Pack.dot_pi]
    have aux (z : J → E) :
        ∑ i, e (Sym.row R T q x i) ⬝ᵥ e (z i) =
        ∑ i, e (x i) ⬝ᵥ e (Sym.row R T (r.space q) z i) := by
      simp only [Sym.row, map_sum, map_smul, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, h.dot_flip r q, g.space, transpose_apply]
      exact Finset.sum_comm
    rw [aux, (h.toTurns.row g).inv']

namespace Sym

theorem Orth.vector {n : ℕ} {A : S3 → Mat n n} (g : Orth A) :
    UnitTurns (fun q x => (A q)ᵀ *ᵥ x) 2 (Pack.flat n) where
  toTurns := (scalar 0).toTurns.row g
  dot q x y := by
    change ((A q)ᵀ *ᵥ x) ⬝ᵥ ((A q)ᵀ *ᵥ y) = x ⬝ᵥ y
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mul_eq_one_comm.mp (g.orth q),
      one_mulVec]

theorem turnLeg_unit : UnitTurns turnLeg 2 (Pack.flat 4) := orth4.vector

theorem turnLor_unit : UnitTurns turnLor 2 Pack.lor := orth3.vector.prod orth3.vector.neg

theorem turnAlg_unit : UnitTurns turnAlg 2 Pack.alg :=
  (scalar 2).prod (turnLeg_unit.prod (turnLeg_unit.prod turnLor_unit))

theorem turnTcr_turns : Turns turnTcr 2 :=
  (scalar 2).toTurns.prod (turnLeg_unit.toTurns.prod (scalar 2).toTurns)

theorem turnHP_turns : Turns turnHP 2 :=
  turnLeg_unit.toTurns.prod turnLeg_unit.toTurns.neg

theorem turnSlot_turns : Turns turnSlot 2 := turnLor_unit.toTurns.prod turnHP_turns

theorem turnSolder_turns : Turns turnSolder 4 := by
  have eq : turnSolder = fun q e => of (row rot4 turnLeg q e) := by
    funext q e
    rw [turnSolder, Matrix.mul_assoc]
    ext i j
    simp only [mul_apply, transpose_apply, of_apply, row, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, turnLeg, mulVec, dotProduct]
    simp_rw [mul_comm (e _ _)]
  rw [eq]
  exact turnLeg_unit.toTurns.row orth4

/-! ### Forms

For 2-forms we read the two parts by contraction and wedging, respectively,
with the temporal basis vector or covector.
-/

theorem turnOne_row : turnOne T = row rot4 T := by
  funext q x i
  rw [turnOne, pull₁, push, sum4_eq]
  rfl

theorem adjugate_rot4 (q) : (rot4 q).adjugate = -(rot4 q)ᵀ := by
  calc
    _ = (rot4 q).adjugate * rot4 q * (rot4 q)ᵀ := by
      rw [Matrix.mul_assoc, rot4_orth', Matrix.mul_one]
    _ = _ := by rw [adjugate_mul, rot4_det, neg_one_smul, neg_mul, Matrix.one_mul]

theorem pull₃_rot4 (q) (x : Tri E) : pull₃ (rot4 q) x = -(pull₁ (rot4 q) x) := by
  funext i
  simp only [pull₃, pull₁, adjugate_rot4, push, sum4_eq, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun _ _ => neg_smul ..)

theorem turnTri_row : turnTri T = fun q x => -row rot4 T q x := by
  funext q x
  rw [turnTri, pull₃_rot4, ← turnOne_row]
  rfl

theorem pull₁_dt (q) : pull₁ (rot4 q) (ESU.leg 0) = ESU.leg 0 := by
  funext i
  simp only [pull₁, push, sum4_eq, ESU.leg, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, transpose_apply, rot4]
  cases i using Fin.cases
  · rfl
  · rw [ESU.spatialBlock_zero_succ, ite_eq_right (Fin.succ_ne_zero _)]

theorem pull₁_spatial (q) (x : Frm E) (i : Fin 3) :
    pull₁ (rot4 q) x i.succ = ∑ j, rot q j i • x j.succ := by
  simp only [rot4, pull₁, push, sum4_eq, Fin.sum_univ_succ (n := 3), transpose_apply,
    ESU.spatialBlock_zero_succ, zero_smul, zero_add, ESU.spatialBlock_succ_succ]

theorem pull₂_temporal (q) (x : Two E) (i : Fin 3) :
    (pull₂ (rot4 q) x).1 i = ∑ j, rot q j i • x.1 j := by
  have h (x : Two E) (j : Fin 3) : x.get 0 j.succ = x.1 j := by fin_cases j <;> rfl
  rw [← h, pull₂_get]
  simp only [rot4, sum4_eq, Fin.sum_univ_succ (n := 3), ESU.spatialBlock_zero_zero,
    ESU.spatialBlock_succ_zero, ESU.spatialBlock_zero_succ, ESU.spatialBlock_succ_succ,
    h, zero_smul, one_smul, Finset.sum_const_zero, add_zero, zero_add]

theorem pull₂_spatial (q) (x : Two E) (i : Fin 3) :
    (pull₂ (rot4 q) x).2 i = -∑ j, rot q j i • x.2 j := by
  have h (x : Two E) (j : Fin 3) : w12 (· • ·) (ESU.leg 0) x j.succ = -x.2 j := by
    have aux (a b c : E) : (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c = a := by
      rw [one_smul, zero_smul, zero_smul, add_zero, add_zero]
    fin_cases j <;> exact aux ..
  have hs : IsBilinearMap ℝ (fun (r : ℝ) (x : E) => r • x) := by poly_fam
  have k := congrFun (w12_pull (rot4 q) hs (ESU.leg 0) x) i.succ
  simp only [pull₁_dt, pull₃_rot4, Pi.neg_apply, pull₁_spatial, h, smul_neg,
    Finset.sum_neg_distrib, neg_neg] at k
  rw [← k, neg_neg]

theorem turnTwo_row :
    turnTwo T = fun q x => (row rot T q x.1, -row rot T q x.2) := by
  funext q x
  rw [turnTwo]
  exact Prod.ext (funext (pull₂_temporal q _)) (funext (pull₂_spatial q _))

end Sym

theorem Turns.one (h : Turns T d) : Turns (turnOne T) (d + 2) := by
  rw [turnOne_row]
  exact h.row orth4

theorem Turns.tri (h : Turns T d) : Turns (turnTri T) (d + 2) := by
  rw [turnTri_row]
  exact (h.row orth4).neg

theorem Turns.two (h : Turns T d) : Turns (turnTwo T) (d + 2) := by
  rw [turnTwo_row]
  exact (h.row orth3).prod (h.row orth3).neg

theorem UnitTurns.one (h : UnitTurns T d e) : UnitTurns (turnOne T) (d + 2) (Pack.one e) := by
  rw [turnOne_row]
  exact h.row orth4

theorem UnitTurns.tri (h : UnitTurns T d e) : UnitTurns (turnTri T) (d + 2) (Pack.one e) := by
  rw [turnTri_row]
  exact (h.row orth4).neg

theorem UnitTurns.two (h : UnitTurns T d e) : UnitTurns (turnTwo T) (d + 2) (Pack.two e) := by
  rw [turnTwo_row]
  exact (h.row orth3).prod (h.row orth3).neg

/-! ### Signs and via-commutation -/

theorem UnitTurns.sign_sq (h : UnitTurns T d e) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    UnitTurns (fun q x => c • T q x) d e := by
  rcases hc with rfl|rfl
  · simp only [one_smul]; exact h
  · simp only [neg_one_smul]; exact h.neg

theorem UnitTurns.sign (h : UnitTurns T d e) (r : Reflection) :
    UnitTurns (fun q x => connSign r • T q x) d e :=
  h.sign_sq (by cases r; exact .inr rfl; exact .inl rfl)

theorem Turns.sign_comm (h : Turns T d) (s : Reflection → ℝ) :
    TurnComm (fun r q x => s r • T q x) := by
  intro r t q x
  dsimp only
  rw [(h.lin q).map_smul, h.inv, (h.lin q).map_smul, h.inv, smul_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem TurnComm.prod {A : Reflection → S3 → E → E} {B : Reflection → S3 → F → F}
    (h : TurnComm A) (g : TurnComm B) :
    TurnComm (fun r q (x : E × F) => (A r q x.1, B r q x.2)) :=
  fun r s q x => Prod.ext (h r s q x.1) (g r s q x.2)

theorem Turns.comm (h : Turns T d) : TurnComm (fun _ => T) := by
  intro r t q x
  dsimp only
  rw [h.inv, h.inv]

namespace Sym

theorem viaConn_unit (r) : UnitTurns (viaConn r) 4 (Pack.one Pack.alg) :=
  turnAlg_unit.one.sign r

theorem viaPhase_unit (r) : UnitTurns (viaPhase r) 4 Pack.phase := by
  have hr : -connSign r = 1 ∨ -connSign r = -1 := by
    cases r
    · exact .inl (neg_neg _)
    · exact .inr rfl
  unfold viaPhase Phase.a Phase.b Phase.c Phase.F
  exact (viaConn_unit r).prod ((turnAlg_unit.two.sign_sq hr).prod
    (turnLor_unit.one.prod turnLor_unit.two))

theorem viaState_unit (r) : UnitTurns (viaState r) 6 Pack.state := by
  unfold viaState State.vals State.grad
  exact ((viaPhase_unit r).mono (k := 6) (by decide)).prod (turnAlg_unit.one.one.sign r)

theorem viaConn_comm : TurnComm viaConn :=
  turnAlg_unit.one.toTurns.sign_comm connSign

theorem viaPhase_comm : TurnComm viaPhase := by
  unfold viaPhase Phase.a Phase.b Phase.c Phase.F
  exact viaConn_comm.prod ((turnAlg_unit.two.toTurns.sign_comm (fun r => -connSign r)).prod
    (turnLor_unit.one.toTurns.comm.prod turnLor_unit.two.toTurns.comm))

theorem viaState_comm : TurnComm viaState := by
  unfold viaState State.vals State.grad
  exact viaPhase_comm.prod (turnAlg_unit.one.one.toTurns.sign_comm connSign)

end Sym

/-! ### Complexification and pull -/

theorem UnitTurns.swing [DecidableEq I] (h : UnitTurns T d e) :
    Swing (fun q => Pack.matrix e e (T q)) d where
  inv r q := by
    have eq : T q ∘ T (r.space q) = id := funext (h.inv r q)
    rw [← Pack.matrix_comp _ _ _ (h.lin _), eq, Pack.matrix_id]
  adjoint r q := by
    rw [Pack.matrix_adjoint]
    exact Pack.matrix_transpose e e (h.lin _) (h.lin _) (h.dot_flip r q)
  real _ _ _ := by rw [Pack.matrix_apply, Complex.ofReal_im]
  smooth := by
    have hs (i j) : Cm S3 ∞ (fun q => Pack.matrix e e (T q) i j) := by
      simp only [Pack.matrix_apply]
      exact (h.degree (Pack.vector e j) ((LinearMap.proj i).comp e.toLinearMap)).smooth.postcomp
        Complex.ofRealCLM.contDiff
    exact cm_pi.mpr fun i => cm_pi.mpr (hs i)
  degree i j := by
    simp only [Pack.matrix_apply, Complex.ofReal_re]
    exact h.degree _ ((LinearMap.proj i).comp e.toLinearMap)

theorem TurnComm.swingComm {A : Reflection → S3 → E → E} (h : TurnComm A)
    (g : ∀ r, UnitTurns (A r) d e) :
    SwingComm (fun r q => Pack.matrix e e (A r q)) := by
  intro r s q
  dsimp only
  rw [← Pack.matrix_comp _ _ _ ((g r).lin q), ← Pack.matrix_comp _ _ _ ((g s).lin q)]
  exact congrArg _ (funext (h r s q))

theorem Turns.pull_inv (h : Turns T d) (r : Reflection) (f) :
    r.pull T (r.pull T f) = f := by
  funext p
  rw [pull, pull, map_inv]
  exact h.inv ..

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TurnComm.pull_comm {A : Reflection → S3 → E → E} (h : TurnComm A)
    (r s : Reflection) (f) :
    r.pull (A r) (s.pull (A s) f) = s.pull (A s) (r.pull (A r) f) := by
  funext p
  unfold pull
  rw [map_comm]
  exact h ..

variable {k : ℕ∞ω} [FiniteDimensional ℝ E]

theorem Turns.apply (h : Turns T d) (hk : k ≤ ∞) {b} {M : Mfd b} {q : M → S3} {f : M → E} {p}
    (hq : CdAt M S3 k q p) (hf : CmAt M k f p) :
    CmAt M k (fun x => T (q x) (f x)) p := by
  let B := Module.finBasis ℝ E
  have eq : f = fun x => ∑ i, B.coord i (f x) • B i := funext fun x => (B.sum_repr (f x)).symm
  rw [eq]
  simp only [h.map_sum', (h.lin _).map_smul]
  exact .sum fun i _ =>
    (hf.postcomp (Pack.asCLM (B.coord i)).contDiff.contDiffAt).smul
      (((h.smooth (B i) _).of_le hk).comp p hq)

theorem Turns.pull_smooth (h : Turns T d) (hk : k ≤ ∞) (r : Reflection) {f p}
    (hf : CmAt ESU k f (r.map p)) : CmAt ESU k (r.pull T f) p :=
  h.apply hk (cd_snd S3.reg p) (hf.comp p ((map_smooth r p).of_le hk))

end

theorem makeReflectionAPI : ReflectionAPI where
  space_smooth := Sym.space_smooth
  space_inv := Sym.space_inv
  space_comm := Sym.space_comm
  map_smooth := Sym.map_smooth
  map_inv := Sym.map_inv
  map_comm := Sym.map_comm
  space_z := Sym.space_z
  map_z r p := Sym.space_z r p.2
  fixed h := ESU.mirror_eq_self_iff.mpr h
  rot_smooth := cm_matrix.mpr fun i j => (rot_degree i j).smooth
  rot_degree := Sym.rot_degree
  rot_orth := Sym.rot_orth
  rot_orth' := Sym.rot_orth'
  rot_det q := ESU.mirrorO_det (0, q)
  rot_space := Sym.rot_space
  rot4_smooth := cm_matrix.mpr fun i j => (rot4_degree i j).smooth
  rot4_degree := Sym.rot4_degree
  rot4_orth := Sym.rot4_orth
  rot4_orth' := Sym.rot4_orth'
  rot4_det := Sym.rot4_det
  rot4_space := Sym.rot4_space
  spherePoly_smooth := SpherePoly.smooth
  turnLeg_unit := Sym.turnLeg_unit
  turnAlg_unit := Sym.turnAlg_unit
  turnLor_unit := Sym.turnLor_unit
  turnTcr_turns := Sym.turnTcr_turns
  turnHP_turns := Sym.turnHP_turns
  turnSlot_turns := Sym.turnSlot_turns
  turnSolder_turns := Sym.turnSolder_turns
  viaConn_unit := Sym.viaConn_unit
  viaPhase_unit r := (Sym.viaPhase_unit r).mono (by decide)
  viaState_unit := Sym.viaState_unit
  viaConn_comm := Sym.viaConn_comm
  viaPhase_comm := Sym.viaPhase_comm
  viaState_comm := Sym.viaState_comm
  turnOne_turns h := h.one
  turnOne_unit h := h.one
  turnTwo_turns h := h.two.mono (Nat.add_le_add_left (by decide) _)
  turnTwo_unit h := h.two.mono (Nat.add_le_add_left (by decide) _)
  turnTri_turns h := h.tri
  turnTri_unit h := h.tri
  swing h := h.swing
  swingComm g h := h.swingComm g
  pull_inv h := h.pull_inv
  pull_comm h := h.pull_comm
  turns_apply hk _ _ _ _ _ _ h := h.apply hk
  pull_smooth hk _ _ _ _ _ _ h := h.pull_smooth hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeReflectionAPI
end

/-!
## Covariance of the slot operations, fields, and equations

Provides `CovarianceAPI`.
-/

section
namespace Sym
open Internal CEFE.FormCalc

/-! ### Base fiber operations -/

theorem dot_eq (x y) : dot x y = x ⬝ᵥ y := sum3_eq _

theorem tail_eq (x : V 4) : tail x = ADS.space x := by funext i; fin_cases i <;> rfl

theorem join_eq (t) (x : V 3) : join t x = vecT t x := by funext i; fin_cases i <;> rfl

theorem rotT_eq (q) : rotT q = -S3.rotate q := by
  rw [rotT, rot_eq, transpose_neg, transpose_transpose]

theorem dot_turn (q x y) : dot (rotT q *ᵥ x) (rotT q *ᵥ y) = dot x y := by
  rw [dot_eq, dot_eq]
  exact orth3.vector.dot q x y

theorem cross_eq (x y) : cross x y = cross3 x y := by
  funext i; fin_cases i <;> rfl

theorem cross_turn (q x y) :
    cross (rotT q *ᵥ x) (rotT q *ᵥ y) = -(rotT q *ᵥ cross x y) := by
  rw [cross_eq, cross_eq, rotT_eq, neg_mulVec, neg_mulVec, neg_mulVec, neg_cross3,
    cross3_neg, S3.rotate_cross3]

theorem cross_neg (x y) : cross x (-y) = -cross x y := by
  rw [cross_eq, cross_eq x y, cross3_neg]

theorem neg_cross (x y) : cross (-x) y = -cross x y := by
  rw [cross_eq, cross_eq x y, neg_cross3]

theorem turnLeg_eq (q x) : turnLeg q x = vecT (x 0) (rotT q *ᵥ ADS.space x) := by
  rw [turnLeg, rot4, ← ESU.spatialBlock_transpose]
  exact ESU.spatialBlock_mulVec ..

theorem turnLeg_vecT (q t x) : turnLeg q (vecT t x) = vecT t (rotT q *ᵥ x) := by
  rw [turnLeg_eq, space_vecT, vecT_zero]

theorem turnLeg_zero (q x) : turnLeg q x 0 = x 0 := by rw [turnLeg_eq, vecT_zero]

theorem tail_turn (q x) : tail (turnLeg q x) = rotT q *ᵥ tail x := by
  rw [tail_eq, turnLeg_eq, space_vecT, tail_eq]

theorem mdot_turn (q x y) : mdot (turnLeg q x) (turnLeg q y) = mdot x y := by
  rw [mdot, mdot, turnLeg_zero, turnLeg_zero, tail_turn, tail_turn, dot_turn]

set_option backward.isDefEq.respectTransparency.types false in
theorem skew_turn (q x y) : skew (turnLeg q x) (turnLeg q y) = turnLor q (skew x y) := by
  simp only [skew, turnLeg_zero, tail_turn, cross_turn, turnLor, mulVec_sub, mulVec_smul]

theorem dual_turn (q c) : (turnLor q c).dual = -turnLor q c.dual := by
  unfold LorAlg.dual turnLor
  rw [mulVec_neg]
  exact Prod.ext rfl (neg_neg _).symm

theorem lorAct_turn (q c x) :
    (turnLor q c).act (turnLeg q x) = turnLeg q (c.act x) := by
  simp only [LorAlg.act, join_eq, turnLeg_zero, tail_turn, turnLeg_vecT, turnLor, dot_turn,
    neg_cross, cross_turn, neg_neg, mulVec_add, mulVec_smul]

set_option backward.isDefEq.respectTransparency.types false in
theorem lorBr_turn (q c d) :
    (turnLor q c).br (turnLor q d) = turnLor q (c.br d) := by
  simp only [LorAlg.br, turnLor, neg_cross, cross_neg, cross_turn, neg_neg, mulVec_add,
    mulVec_sub, neg_sub_neg, neg_sub]

theorem turnAlg_eq (q a) :
    turnAlg q a = (a.lam, turnLeg q a.e, turnLeg q a.p, turnLor q a.γ) := rfl

theorem turnTcr_eq (q x) : turnTcr q x = (x.Ω, turnLeg q x.n, x.s) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem act_turn (q a x) :
    (turnAlg q a).act (turnTcr q x) = turnTcr q (a.act x) := by
  have h := turnLeg_unit.lin q
  simp only [TAlg.act, turnTcr_eq, turnAlg_eq, Tcr.n, Tcr.Ω, Tcr.s,
    TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, mdot_turn, lorAct_turn, h.map_add, h.map_smul]

set_option backward.isDefEq.respectTransparency.types false in
theorem br_turn (q a b) :
    (turnAlg q a).br (turnAlg q b) = turnAlg q (a.br b) := by
  have h := turnLeg_unit.lin q
  have g := turnLor_unit.lin q
  simp only [TAlg.br, turnAlg_eq, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, mdot_turn, lorAct_turn,
    lorBr_turn, skew_turn, h.map_add, h.map_sub, h.map_smul, g.map_sub]

theorem op_turn (q a c) :
    (turnAlg q a).op (turnLor q c) = turnLor q (a.op c) := by
  have g := turnLor_unit.lin q
  simp only [TAlg.op, turnAlg_eq, TAlg.lam, TAlg.γ, lorBr_turn, g.map_sub, g.map_smul]

set_option backward.isDefEq.respectTransparency.types false in
theorem insertJ_turn (q I c) :
    insertJ (turnTcr q I) (turnLor q c) = turnAlg q (insertJ I c) := by
  have h := turnLeg_unit.lin q
  have g := turnLor_unit.lin q
  simp only [insertJ, turnAlg_eq, turnTcr_eq, Tcr.n, Tcr.Ω, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ,
    lorAct_turn, h.map_neg, h.map_zero, g.map_smul]

theorem lorAct_bil : IsBilinearMap ℝ LorAlg.act := by poly_fam

theorem skew_bil : IsBilinearMap ℝ skew := by poly_fam

theorem dual_lin : IsLinearMap ℝ LorAlg.dual := by poly_fam

theorem packAct_turn (q c x) :
    packAct (turnLor q c) (turnLeg q x) = turnHP q (packAct c x) := by
  rw [packAct, dual_turn, (lft lorAct_bil _).map_neg, lorAct_turn, lorAct_turn]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem couple_turn (q I m) :
    couple (turnTcr q I) (turnSlot q m) = turnAlg q (couple I m) := by
  have h := turnLeg_unit.lin q
  have g := turnLor_unit.lin q
  unfold couple turnSlot
  dsimp only
  rw [insertJ_turn, (turnAlg_unit.lin q).map_sub]
  congr 1
  simp only [turnAlg_eq, turnTcr_eq, Tcr.n, Tcr.Ω, Tcr.s, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ,
    turnHP, mdot_turn, h.map_smul, (rgt skew_bil _).map_neg, skew_turn, dual_lin.map_neg,
    dual_turn, neg_neg, g.map_neg]

theorem starSlot_turn (q m) : starSlot (turnSlot q m) = -turnSlot q (starSlot m) := by
  unfold starSlot turnSlot turnHP
  dsimp only
  rw [dual_turn, (turnLeg_unit.lin q).map_neg, neg_neg]
  rfl

theorem bCouple_turn (q I m) :
    bCouple (turnTcr q I) (turnSlot q m) = -turnAlg q (bCouple I m) := by
  rw [bCouple, starSlot_turn, (couple_lin _).map_neg, couple_turn]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem skewTractor_turn (q x y) :
    skewTractor (turnTcr q x) (turnTcr q y) = turnAlg q (skewTractor x y) := by
  have h := turnLeg_unit.lin q
  simp only [turnTcr_eq, turnAlg_eq, skewTractor, Tcr.n, Tcr.Ω, Tcr.s, TAlg.lam, TAlg.e,
    TAlg.p, TAlg.γ, skew_turn, h.map_sub, h.map_smul]

/-! ### Tractor compatibility -/

theorem rotT_xyz (q : S3) : rotT q *ᵥ S3.xyz q = -S3.xyz q := by
  rw [rotT_eq, neg_mulVec, S3.xyz, ← S3.adj_im, S3.adj, mulQ_assoc,
    S3.mulQ_inv_right, mulQ_one]

theorem turn_I (r : Reflection) (p) :
    turnTcr p.2 (ESU.I₀ (r.map p)) = connSign r • ESU.I₀ p := by
  have vm (a t : ℝ) (x : V 3) : a • vecT t x = vecT (a*t) (a • x) := by
    funext i; fin_cases i <;> rfl
  rw [turnTcr_eq, ESU.I₀, ESU.I₀]
  have hz : ESU.z (r.map p) = connSign r * ESU.z p := space_z ..
  rw [hz]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change turnLeg p.2 (vecT 0 (-S3.xyz (r.space p.2))) =
      connSign r • vecT 0 (-S3.xyz p.2)
    rw [vm, mul_zero, turnLeg_vecT, mulVec_neg]
    cases r
    · rw [Reflection.space, S3.xyz_mirror, rotT_xyz, connSign, neg_one_smul]
    · rw [Reflection.space, S3.xyz_inv, mulVec_neg, rotT_xyz, neg_neg, connSign, one_smul]
  · exact mul_div_assoc ..

theorem sign_sq (r) : connSign r * connSign r = 1 := by
  cases r <;> simp only [connSign, neg_one_mul, neg_neg, one_mul]

theorem need_I (r : Reflection) (p : ESU) :
    ESU.I₀ p = connSign r • turnTcr p.2 (ESU.I₀ (r.map p)) := by
  rw [turn_I, smul_smul, sign_sq, one_smul]

theorem act_bil : IsBilinearMap ℝ TAlg.act := by poly_fam
theorem skewTractor_bil : IsBilinearMap ℝ skewTractor := by poly_fam

theorem projectAlg_turn (r : Reflection) (p a) :
    projectAlg p (turnAlg p.2 a) = turnAlg p.2 (projectAlg (r.map p) a) := by
  unfold projectAlg AtI.projectAlg
  rw [need_I r p, act_bil.smul_right, act_turn, skewTractor_bil.smul_left,
    skewTractor_bil.smul_right, smul_smul, sign_sq, one_smul, skewTractor_turn,
    (turnAlg_unit.lin p.2).map_sub]

/-! ### Forms -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : S3 → E → E} {U : S3 → F → F} {V : S3 → G → G}
  {b : E → F → G} {q : S3}

theorem w11_turn (hb : IsBilinearMap ℝ b) (hl : IsLinearMap ℝ (V q))
    (he : ∀ x y, b (T q x) (U q y) = V q (b x y)) (x y) :
    w11 b (turnOne T q x) (turnOne U q y) = turnTwo V q (w11 b x y) := by
  rw [turnOne, turnOne, w11_pull _ hb, turnTwo]
  congr 1
  exact Two.ext fun i j => by simp only [get_map hl, get_w11, hl.map_sub, he]

theorem w12_turn (hb : IsBilinearMap ℝ b) (hu : IsLinearMap ℝ (U q))
    (hl : IsLinearMap ℝ (V q))
    (he : ∀ x y, b (T q x) (U q y) = V q (b x y)) (x y) :
    w12 b (turnOne T q x) (turnTwo U q y) = turnTri V q (w12 b x y) := by
  rw [turnOne, turnTwo, w12_pull _ hb, turnTri]
  unfold w12
  simp only [tri_lin hl, get_map hu, he]

variable {L M : E → F}

theorem map_row_signed {I : Type} [Fintype I] (R : S3 → Matrix I I ℝ)
    (s : ℝ) (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = s • U q (M x)) (x i) :
    L (row R T q x i) = s • row R U q (M ∘ x) i := by
  have sum (f : I → E) : L (∑ j, f j) = ∑ j, L (f j) := map_sum (hl.mk' _) _ _
  simp only [row, sum, hl.map_smul, he, Finset.smul_sum, Function.comp_apply, smul_comm _ s]

theorem map_turnOne_signed (s : ℝ) (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = s • U q (M x)) (x) :
    L ∘ turnOne T q x = s • turnOne U q (M ∘ x) := by
  rw [turnOne_row, turnOne_row]
  exact funext (map_row_signed rot4 s hl he x)

theorem map_turnTwo_signed (s : ℝ) (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = s • U q (M x)) (x) :
    map₂ L (turnTwo T q x) = s • turnTwo U q (map₂ M x) := by
  rw [turnTwo_row, turnTwo_row]
  refine Prod.ext (funext (map_row_signed rot s hl he x.1)) ?_
  funext i
  change L (-row rot T q x.2 i) = s • (-row rot U q (M ∘ x.2) i)
  rw [hl.map_neg, map_row_signed rot s hl he, smul_neg]

theorem map_turnOne (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = U q (M x)) (x) :
    L ∘ turnOne T q x = turnOne U q (M ∘ x) := by
  rw [← one_smul ℝ (turnOne U q (M ∘ x))]
  exact map_turnOne_signed 1 hl (fun a => by rw [one_smul, he]) x

theorem map_turnTwo (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = U q (M x)) (x) :
    map₂ L (turnTwo T q x) = turnTwo U q (map₂ M x) := by
  rw [← one_smul ℝ (turnTwo U ..)]
  exact map_turnTwo_signed 1 hl (fun a => by rw [one_smul, he]) x

theorem smul_bil : IsBilinearMap ℝ (fun (s : ℝ) (x : E) => s • x) := by poly_fam

end

theorem turn_dt (q) : turnOne (fun _ x => x) q (ESU.leg 0) = ESU.leg 0 :=
  pull₁_dt q

theorem turn_dt_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : S3 → E → E} {d} (hT : Turns T d) (q x) :
    turnTwo T q (w11 (· • ·) (ESU.leg 0) x) = w11 (· • ·) (ESU.leg 0) (turnOne T q x) := by
  conv => rhs; rw [← turn_dt q]
  exact (w11_turn smul_bil (hT.lin q) (fun s x => ((hT.lin q).map_smul s x).symm) _ _).symm

theorem turn_dt_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : S3 → E → E} {d} (hT : Turns T d) (q x) :
    turnTri T q (w12 (· • ·) (ESU.leg 0) x) = w12 (· • ·) (ESU.leg 0) (turnTwo T q x) := by
  conv => rhs; rw [← turn_dt q]
  exact (w12_turn smul_bil (hT.lin q) (hT.lin q)
    (fun s x => ((hT.lin q).map_smul s x).symm) _ _).symm

theorem br_one_turn (q A B) :
    w11 TAlg.br (turnOne turnAlg q A) (turnOne turnAlg q B) =
      turnTwo turnAlg q (w11 TAlg.br A B) :=
  w11_turn (by poly_fam) (turnAlg_unit.lin q) (br_turn q) ..

theorem op_one_turn (q A c) :
    w11 TAlg.op (turnOne turnAlg q A) (turnOne turnLor q c) =
      turnTwo turnLor q (w11 TAlg.op A c) :=
  w11_turn (by poly_fam) (turnLor_unit.lin q) (op_turn q) ..

theorem tSquare_turn (q A) :
    tSquare (turnOne turnAlg q A) = turnTwo turnAlg q (tSquare A) := by
  rw [tSquare_eq, tSquare_eq, br_one_turn, (turnAlg_unit.two.lin q).map_smul]

theorem insertJ_bil : IsBilinearMap ℝ insertJ := by poly_fam

theorem insertJ_I (r : Reflection) (p : ESU) (x) :
    insertJ (ESU.I₀ p) (turnLor p.2 x) =
      connSign r • turnAlg p.2 (insertJ (ESU.I₀ (r.map p)) x) := by
  rw [need_I r p, insertJ_bil.smul_left, insertJ_turn]

theorem insertJ_one_turn (r : Reflection) (p : ESU) (c) :
    insertJ₁ (ESU.I₀ p) (turnOne turnLor p.2 c) =
      connSign r • turnOne turnAlg p.2 (insertJ₁ (ESU.I₀ (r.map p)) c) :=
  map_turnOne_signed _ (rgt insertJ_bil _) (insertJ_I r p) c

theorem insertJ_two_turn (r : Reflection) (p : ESU) (F) :
    map₂ (insertJ (ESU.I₀ p)) (turnTwo turnLor p.2 F) =
      connSign r • turnTwo turnAlg p.2 (map₂ (insertJ (ESU.I₀ (r.map p))) F) :=
  map_turnTwo_signed _ (rgt insertJ_bil _) (insertJ_I r p) F

/-! ### Solder and metric -/

theorem turnSolder_apply (q e v) :
    turnSolder q e *ᵥ turnLeg q v = turnLeg q (e *ᵥ v) := by
  unfold turnSolder turnLeg
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, rot4_orth', Matrix.mul_one]

theorem col_turn (q e) :
    (turnSolder q e).col = turnOne turnLeg q e.col := by
  rw [turnSolder, turnOne_row]
  funext i j
  simp only [col_apply, mul_apply, row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    turnLeg, mulVec, dotProduct]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem legPart_col (x) : (legPart x).col = TAlg.e ∘ x := rfl

theorem legPart_turn (q A) :
    legPart (turnOne turnAlg q A) = turnSolder q (legPart A) := by
  suffices h : (legPart (turnOne turnAlg q A)).col = (turnSolder q (legPart A)).col from
    Matrix.ext fun i j => congrFun (congrFun h j) i
  rw [col_turn, legPart_col, legPart_col]
  apply map_turnOne
  · poly_fam
  · intro; rfl

theorem turnSolder_one (q) : turnSolder q 1 = 1 := by
  rw [turnSolder, Matrix.mul_one, rot4_orth]

theorem turnSolder_mul (q A B) :
    turnSolder q (A * B) = turnSolder q A * turnSolder q B := by
  unfold turnSolder
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rot4 _), rot4_orth', Matrix.one_mul]

theorem turnSolder_transpose (q A) :
    turnSolder q Aᵀ = (turnSolder q A)ᵀ := by
  unfold turnSolder; rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem turnSolder_inv (q A) :
    turnSolder q A⁻¹ = (turnSolder q A)⁻¹ := by
  unfold turnSolder
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (rot4_orth' q),
    inv_eq_right_inv (rot4_orth q), Matrix.mul_assoc]

theorem turnSolder_eta (q) : turnSolder q ESU.eta = ESU.eta := by
  have h : ESU.eta * rot4 q = rot4 q * ESU.eta := by
    ext i j
    rw [ESU.eta, diagonal_mul, mul_diagonal]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact mul_comm ..
    · rw [rot4, ESU.spatialBlock_zero_succ, mul_zero, zero_mul]
    · rw [rot4, ESU.spatialBlock_succ_zero, mul_zero, zero_mul]
    · rw [vecT_succ, vecT_succ, one_mul, mul_one]
  rw [turnSolder, Matrix.mul_assoc, h, ← Matrix.mul_assoc, rot4_orth, Matrix.one_mul]

theorem metric_turn (q e) :
    solderMetric (turnSolder q e) = turnSolder q (solderMetric e) := by
  rw [solderMetric, solderMetric, turnSolder_mul, turnSolder_mul, turnSolder_eta,
    turnSolder_transpose]

theorem raised_turn (q e ζ) :
    raised (turnSolder q e) (turnLeg q ζ) = turnLeg q (raised e ζ) := by
  rw [raised, raised, metric_turn, ← turnSolder_inv, turnSolder_apply]

/-! ### Action fields -/

theorem via_a (r q u) :
    (viaPhase r q u).a = connSign r • turnOne turnAlg q u.a := rfl

theorem via_b (r q u) :
    (viaPhase r q u).b = -connSign r • turnTwo turnAlg q u.b := rfl

theorem via_c (r q u) :
    (viaPhase r q u).c = turnOne turnLor q u.c := rfl

theorem via_F (r q u) :
    (viaPhase r q u).F = turnTwo turnLor q u.F := rfl

theorem solder_inversion (q u) :
    (viaPhase .inversion q u).solder = turnSolder q u.solder := by
  rw [solder_eq, solder_eq, via_a, connSign, one_smul, legPart_turn,
    (turnSolder_turns.lin q).map_add, turnSolder_one]

theorem otherSolder_eq (f p) :
    otherSolder f p = turnSolder p.2 (f (Reflection.wall.map p)).solder := by
  rw [← solder_inversion, otherSolder, Phase.solder, via_a, connSign, one_smul]
  rfl

theorem pair₂_turn (q x y) :
    turnTwo turnSlot q (pair₂ x y) = pair₂ (turnTwo turnLor q x) (turnTwo turnHP q y) := by
  have h (z : Two CEFE.Slot) : z = pair₂ (map₂ Prod.fst z) (map₂ Prod.snd z) := rfl
  have fx (m) : (turnSlot q m).1 = turnLor q m.1 := rfl
  have fy (m) : (turnSlot q m).2 = turnHP q m.2 := rfl
  rw [h (turnTwo ..), map_turnTwo _ fx, map_turnTwo _ fy]
  · rfl
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem kinetic_turn (q e c) :
    kinetic (turnOne turnLeg q e) (turnOne turnLor q c) =
      turnTwo turnHP q (kinetic e c) :=
  w11_turn packAct_bil (turnHP_turns.lin q) (packAct_turn q) ..

theorem plane_via (r q u e) :
    (viaPhase r q u).plane (turnSolder q e) = turnTwo turnSlot q (u.plane e) := by
  rw [Phase.plane, Phase.plane, via_F, via_c, col_turn, kinetic_turn, pair₂_turn]

theorem bCouple_bil : IsBilinearMap ℝ bCouple := by poly_fam

theorem bCouple_I (r : Reflection) (p : ESU) (m) :
    bCouple (ESU.I₀ p) (turnSlot p.2 m) =
      -connSign r • turnAlg p.2 (bCouple (ESU.I₀ (r.map p)) m) := by
  rw [need_I r p, bCouple_bil.smul_left, bCouple_turn, smul_neg, neg_smul]

theorem bCoord_turn (r : Reflection) (p : ESU) (x) :
    Generator.bCoord (ESU.I₀ p) (turnTwo turnSlot p.2 x) =
      -connSign r • turnTwo turnAlg p.2 (Generator.bCoord (ESU.I₀ (r.map p)) x) := by
  unfold Generator.bCoord
  exact map_turnTwo_signed _ (bCouple_lin _) (bCouple_I r p) x

theorem conjugateB_inversion (p : ESU) (u) :
    conjugateB ((viaPhase .inversion p.2 u).split p) =
      -turnTwo turnAlg p.2 (conjugateB (u.split (Reflection.inversion.map p))) := by
  rw [← canonical_split, ← canonical_split, solder_inversion, canonical, canonical,
    plane_via, bCoord_turn .inversion, connSign, neg_one_smul]

theorem projectOne_turn (r : Reflection) (p : ESU) (x) :
    projectOne p (turnOne turnAlg p.2 x) = turnOne turnAlg p.2 (projectOne (r.map p) x) :=
  map_turnOne (projectAlg_lin p) (projectAlg_turn r p) x

theorem projectTwo_turn (r : Reflection) (p : ESU) (x) :
    projectTwo p (turnTwo turnAlg p.2 x) = turnTwo turnAlg p.2 (projectTwo (r.map p) x) :=
  map_turnTwo (projectAlg_lin p) (projectAlg_turn r p) x

theorem project_def (p u) :
    project p u = (projectOne p u.a, projectTwo p u.b, u.c, u.F) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem project_via (r p u) :
    project p (viaPhase r p.2 u) = viaPhase r p.2 (project (r.map p) u) := by
  rw [project_def, project_def, via_a, via_b, via_c, via_F, (projectOne_lin p).map_smul,
    (projectTwo_lin p).map_smul, projectOne_turn r, projectTwo_turn r]
  simp only [viaPhase, viaConn, Phase.a, Phase.b, Phase.c, Phase.F]

theorem turn_inj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : S3 → E → E} {d} (h : Turns T d) (q) : Function.Injective (T q) :=
  Function.LeftInverse.injective (h.inv' .wall q)

theorem admissible_via (r p u) :
    Admissible p (viaPhase r p.2 u) ↔ Admissible (r.map p) u := by
  rw [admissible_iff, admissible_iff, project_via]
  exact (turn_inj (viaPhase_unit r).toTurns p.2).eq_iff

theorem fixes_turn (r : Reflection) (p : ESU) (A) :
    (∀ i, (turnOne turnAlg p.2 A i).act (ESU.I₀ p) = 0) ↔
      ∀ i, (A i).act (ESU.I₀ (r.map p)) = 0 := by
  change FixOne p _ ↔ FixOne (r.map p) _
  rw [fixOne_iff, fixOne_iff, projectOne_turn r]
  exact (turn_inj turnAlg_unit.one.toTurns p.2).eq_iff

theorem good_iff (p : ESU) (u : Phase) :
    u.Good p ↔ (∀ i, (u.a i).act (ESU.I₀ p) = 0) ∧ u.b = conjugateB (u.split p) :=
  ⟨fun h => ⟨h.fixes, h.dual⟩, fun h => ⟨h.1, h.2⟩⟩

theorem good_inversion (p : ESU) (u) :
    (viaPhase .inversion p.2 u).Good p ↔ u.Good (Reflection.inversion.map p) := by
  rw [good_iff, good_iff, via_a, via_b, connSign, one_smul, neg_one_smul,
    fixes_turn .inversion, conjugateB_inversion, neg_inj,
    (turn_inj turnAlg_unit.two.toTurns p.2).eq_iff]

end Sym

theorem makeCovarianceAPI : CovarianceAPI where
  turn_I := Sym.turn_I
  mdot_turn := Sym.mdot_turn
  dual_turn := Sym.dual_turn
  lorAct_turn := Sym.lorAct_turn
  lorBr_turn := Sym.lorBr_turn
  act_turn := Sym.act_turn
  br_turn := Sym.br_turn
  op_turn := Sym.op_turn
  couple_turn := Sym.couple_turn
  bCouple_turn := Sym.bCouple_turn
  insertJ_turn := Sym.insertJ_turn
  insertJ_two_turn := Sym.insertJ_two_turn
  insertJ_one_turn := Sym.insertJ_one_turn
  tSquare_turn := Sym.tSquare_turn
  br_one_turn := Sym.br_one_turn
  op_one_turn := Sym.op_one_turn
  turn_dt_one := Sym.turn_dt_one
  turn_dt_two := Sym.turn_dt_two
  legPart_turn := Sym.legPart_turn
  turnSolder_apply := Sym.turnSolder_apply
  plane_via := Sym.plane_via
  solder_inversion := Sym.solder_inversion
  otherSolder_eq := Sym.otherSolder_eq
  conjugateB_inversion := Sym.conjugateB_inversion
  fixes_turn := Sym.fixes_turn
  admissible_via := Sym.admissible_via
  good_inversion := Sym.good_inversion
  projectAlg_turn := Sym.projectAlg_turn
  project_via := Sym.project_via
  metric_turn := Sym.metric_turn
  raised_turn := Sym.raised_turn

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeCovarianceAPI
end

/-!
## Invariance of the generating family and action tensors

The (orientation-changing) conjugate coordinate transforms with
an extra sign. The graph relation in the generating family respects
this sign by choice of transverse polarization. The Hessian density
transforms as a scalar function (not a top form), with the connection
slots possibly signed as in `SymmetryAPI`.

Provides `SymmetryAPI`.
-/

section
namespace Sym
open Internal CEFE.FormCalc Generator

attribute [local instance] makePairingAPI makeErrorAPI makeTensorAPI

open PairingAPI

/-! ### Pairings, including the orientation sign -/

theorem algPair_turn (q x y) : algPair (turnAlg q x) (turnAlg q y) = algPair x y := by
  have neg (a b) : dot (-a) (-b) = dot a b := by
    rw [dot_eq, dot_eq, neg_dotProduct, dotProduct_neg, neg_neg]
  simp only [algPair, turnAlg_eq, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, turnLor, mdot_turn,
    neg, dot_turn]

theorem pair22_turn (q x y) :
    pair22 (turnTwo turnAlg q x) (turnTwo turnAlg q y) = -pair22 x y := by
  rw [pair22, turnTwo, turnTwo, w22_pull _ algPair_bil, rot4_det, neg_one_smul]
  simp only [w22, map₂, algPair_turn]

theorem pair13_turn (q x y) :
    w13 algPair (turnOne turnAlg q x) (turnTri turnAlg q y) = -w13 algPair x y := by
  rw [turnOne, turnTri, w13_pull _ algPair_bil, rot4_det, neg_one_smul]
  simp only [w13, algPair_turn]

theorem pairBracket_turn (q b A B) :
    pairBracket (turnTwo turnAlg q b) (turnOne turnAlg q A) (turnOne turnAlg q B) =
      -pairBracket b A B := by
  rw [pairBracket, br_one_turn, pair22_turn, pairBracket]

theorem moment_turn (q A b) :
    moment (turnOne turnAlg q A) (turnTwo turnAlg q b) = pull₃ (rot4 q) (moment A b) := by
  have h := w12_turn (T := turnAlg) (V := fun _ x => x) algPair_bil
    (turnAlg_unit.lin q) ((scalar 0).lin q) (algPair_turn q) A b
  rw [turnTri] at h
  exact h

theorem pair22_signed (r q x y) :
    pair22 (-connSign r • turnTwo turnAlg q x) (connSign r • turnTwo turnAlg q y) =
      pair22 x y := by
  rw [pair22_bil.smul_left, pair22_bil.smul_right, pair22_turn, smul_smul, neg_mul,
    sign_sq, neg_one_smul, neg_neg]

/-! ### Generating family -/

theorem timeFlip_turn (q x) : timeFlip (turnLeg q x) = turnLeg q (timeFlip x) := by
  unfold timeFlip
  rw [turnLeg_zero, turnLeg_vecT, turnLeg_eq, space_vecT]

set_option backward.isDefEq.respectTransparency.types false in
theorem cartan_turn (q a) : cartan (turnAlg q a) = turnAlg q (cartan a) := by
  simp only [cartan, turnAlg_eq, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, turnLor, mulVec_neg,
    timeFlip_turn, (turnLeg_unit.lin q).map_smul]

theorem transverse_turn (q x) :
    transverse (turnTwo turnAlg q x) = -turnTwo turnAlg q (transverse x) := by
  have hl : IsLinearMap ℝ cartan := by poly_fam
  have hs (f : Fin 3 → TAlg) : cartan (∑ i, f i) = ∑ i, cartan (f i) :=
    map_sum (hl.mk' _) _ _
  rw [turnTwo_row]
  apply Prod.ext <;> funext i <;>
    simp only [transverse, Function.comp_apply, Prod.fst_neg, Prod.snd_neg, row, Pi.neg_apply,
      hl.map_neg, hs, hl.map_smul, cartan_turn, (turnAlg_unit.lin q).map_neg, smul_neg,
      Finset.sum_neg_distrib, neg_neg]

theorem couple_bil : IsBilinearMap ℝ couple := by poly_fam

theorem couple_I (r : Reflection) (p : ESU) (m) :
    couple (ESU.I₀ p) (turnSlot p.2 m) =
      connSign r • turnAlg p.2 (couple (ESU.I₀ (r.map p)) m) := by
  rw [need_I r p, couple_bil.smul_left, couple_turn]

theorem pCoord_turn (r : Reflection) (p : ESU) (x) :
    pCoord (ESU.I₀ p) (turnTwo turnSlot p.2 x) =
      connSign r • turnTwo turnAlg p.2 (pCoord (ESU.I₀ (r.map p)) x) := by
  unfold pCoord
  exact map_turnTwo_signed _ (couple_lin _) (couple_I r p) x

def viaEntry (r : Reflection) (q : S3) (x : Entry) : Entry :=
  (-connSign r • turnTwo turnAlg q x.1, turnTwo turnSlot q x.2)

theorem form_via (r : Reflection) (p : ESU) (x y) :
    form (ESU.I₀ p) (viaEntry r p.2 x) (viaEntry r p.2 y) =
      form (ESU.I₀ (r.map p)) x y := by
  have h := turnAlg_unit.two.lin p.2
  have neg (c : ℝ) (z : Two TAlg) : -c • (-z) = c • z := by rw [neg_smul, smul_neg, neg_neg]
  simp only [form, viaEntry, bCoord_turn r, pCoord_turn r, ← smul_sub, ← h.map_sub,
    transverse_lin.map_smul, transverse_turn, neg, ← smul_add, ← h.map_add, pair22_signed]

theorem entry_via (r q e u) :
    entry (turnSolder q e) (viaPhase r q u) = viaEntry r q (entry e u) := by
  rw [entry, via_b, plane_via, viaEntry, entry]

set_option backward.isDefEq.respectTransparency.types false in
theorem dentry_via (r q d u) :
    dentry (turnSolder q d) (viaPhase r q u) = viaEntry r q (dentry d u) := by
  simp only [dentry, via_c, col_turn, kinetic_turn, viaEntry, pair₂_turn,
    (turnAlg_unit.two.lin q).map_zero, smul_zero, (turnLor_unit.two.lin q).map_zero]

theorem quadratic_via (r p e u v) :
    quadratic p (turnSolder p.2 e) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      quadratic (r.map p) e u v := by
  simp only [quadratic, AtI.quadratic, entry_via, form_via]

theorem current_via (r p e d u v) :
    current p (turnSolder p.2 e) (turnSolder p.2 d) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      current (r.map p) e d u v := by
  simp only [current, AtI.current, entry_via, dentry_via, form_via]

theorem contact_via (r p d g u v) :
    contact p (turnSolder p.2 d) (turnSolder p.2 g) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      contact (r.map p) d g u v := by
  simp only [contact, AtI.contact, dentry_via, form_via]

/-! ### Nonlinear tensors -/

theorem pairBracket_signed (r q b A B) :
    pairBracket (-connSign r • turnTwo turnAlg q b) (turnOne turnAlg q A)
      (connSign r • turnOne turnAlg q B) = pairBracket b A B := by
  rw [pairBracket, (show IsBilinearMap ℝ (w11 TAlg.br) from by poly_fam).smul_right,
    br_one_turn, pair22_signed, pairBracket]

theorem triple_turn (r p e A u v) :
    triple p (turnSolder p.2 e) (turnOne turnAlg p.2 A) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      triple (r.map p) e A u v := by
  simp only [triple_def, legPart_turn, current_via, via_b, via_a, pairBracket_signed]

theorem triple_via (r p e A u v) :
    triple p (turnSolder p.2 e) (viaConn r p.2 A) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      connSign r * triple (r.map p) e A u v := by
  unfold viaConn
  have h := (TensorAPI.triple_lin p (turnSolder p.2 e)
    (viaPhase r p.2 u) (viaPhase r p.2 v)).map_smul (connSign r) (turnOne turnAlg p.2 A)
  dsimp only at h
  rw [h, triple_turn, smul_eq_mul]

theorem quart_turn (r p A B u v) :
    quart p (turnOne turnAlg p.2 A) (turnOne turnAlg p.2 B) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      quart (r.map p) A B u v := by
  simp only [quart_def, legPart_turn, contact_via]

theorem sign_both {E : Type} [AddCommGroup E] [Module ℝ E] {f : E → E → ℝ}
    (h : IsBilinearMap ℝ f) (r x y) : f (connSign r • x) (connSign r • y) = f x y := by
  rw [h.smul_left, h.smul_right, smul_smul, sign_sq, one_smul]

theorem quart_via (r p A B u v) :
    quart p (viaConn r p.2 A) (viaConn r p.2 B) (viaPhase r p.2 u) (viaPhase r p.2 v) =
      quart (r.map p) A B u v := by
  unfold viaConn
  exact (sign_both (TensorAPI.quart_lin p _ _) r _ _).trans (quart_turn ..)

theorem pairBracket_pump (r q b A B) :
    pairBracket (-connSign .inversion • turnTwo turnAlg q b)
      (connSign r • turnOne turnAlg q A) (connSign r • turnOne turnAlg q B) =
        pairBracket b A B := by
  rw [sign_both (pairBracket_bil _)]
  have h := pairBracket_signed .inversion q b A B
  rwa [connSign, one_smul] at h

theorem second_via (r p P u κ v η) :
    second p (viaPhase .inversion p.2 P)
      (viaPhase r p.2 u) (connSign r • turnTwo turnAlg p.2 κ)
      (viaPhase r p.2 v) (connSign r • turnTwo turnAlg p.2 η) =
        second (r.map p) P u κ v η := by
  have ha : (viaPhase .inversion p.2 P).a = turnOne turnAlg p.2 P.a := by
    rw [via_a, connSign, one_smul]
  rw [second, second, solder_inversion, quadratic_via, ha]
  simp only [via_b, via_a, pair22_signed, pairBracket_signed, pairBracket_pump]

/-! ### Error covector -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : S3 → E → E} {U : S3 → F → F} {L M : E → F} {q : S3}

theorem turnTri_neg_one (x) : turnTri T q x = -turnOne T q x := by
  rw [turnTri_row, turnOne_row]

theorem map_turnTri_signed (s : ℝ) (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = s • U q (M x)) (x) :
    L ∘ turnTri T q x = s • turnTri U q (M ∘ x) := by
  rw [turnTri_neg_one, turnTri_neg_one, smul_neg, ← map_turnOne_signed s hl he]
  exact funext (fun i => hl.map_neg _)

theorem map_turnTri (hl : IsLinearMap ℝ L)
    (he : ∀ x, L (T q x) = U q (M x)) (x) :
    L ∘ turnTri T q x = turnTri U q (M ∘ x) := by
  rw [← one_smul ℝ (turnTri U q (M ∘ x))]
  exact map_turnTri_signed 1 hl (fun a => by rw [one_smul, he]) x

end

theorem pair_turnTri (q) (x : Tri LorAlg) (y : Tri HP) :
    turnTri turnSlot q (fun i => (x i, y i)) =
      fun i => (turnTri turnLor q x i, turnTri turnHP q y i) := by
  have fx (m) : (turnSlot q m).1 = turnLor q m.1 := rfl
  have fy (m) : (turnSlot q m).2 = turnHP q m.2 := rfl
  have h₁ := map_turnTri (by poly_fam) fx (fun i => (x i, y i))
  have h₂ := map_turnTri (by poly_fam) fy (fun i => (x i, y i))
  simp only [Function.comp_def] at h₁ h₂
  exact funext fun i => Prod.ext (congrFun h₁ i) (congrFun h₂ i)

theorem defectB_def (p : ESU) (x) :
    defectB p x = bCouple (ESU.I₀ p) ∘ (fun i => (x.G i, x.H i)) := rfl

theorem defectB_turn (r : Reflection) (p : ESU) {x y : Res}
    (hg : x.G = turnTri turnLor p.2 y.G)
    (hh : x.H = turnTri turnHP p.2 y.H) :
    defectB p x = -connSign r • turnTri turnAlg p.2 (defectB (r.map p) y) := by
  rw [defectB_def, hg, hh, ← pair_turnTri, defectB_def]
  exact map_turnTri_signed _ (bCouple_lin _) (bCouple_I r p) _

theorem defect_def (p : ESU) (x u) :
    defect p x u = pair22 u.b x.F + w13 algPair u.a (defectB p x) := rfl

theorem defect_via (r : Reflection) (p : ESU) {x y : Res}
    (hf : x.F = connSign r • turnTwo turnAlg p.2 y.F)
    (hg : x.G = turnTri turnLor p.2 y.G)
    (hh : x.H = turnTri turnHP p.2 y.H) (u) :
    defect p x (viaPhase r p.2 u) = defect (r.map p) y u := by
  rw [defect_def, via_b, hf, pair22_signed, via_a, defectB_turn r p hg hh,
    pair13_bil.smul_left, pair13_bil.smul_right, pair13_turn, smul_smul,
    mul_neg, sign_sq, neg_one_smul, neg_neg, defect_def]

theorem via_ext (r q) {x y : Phase}
    (h : ∀ u, Pack.phase (viaPhase r q u) ⬝ᵥ Pack.phase x =
      Pack.phase (viaPhase r q u) ⬝ᵥ Pack.phase y) :
    x = y := by
  apply Pack.phase.injective
  funext i
  have e := h (viaPhase r (r.space q) (Pack.phase.symm (Pi.single i 1)))
  rwa [(viaPhase_unit r).inv, LinearEquiv.apply_symm_apply, single_dotProduct,
    single_dotProduct, one_mul, one_mul] at e

theorem pushError_via (r p) {x y : Res} :
    x.F = connSign r • turnTwo turnAlg p.2 y.F →
    x.G = turnTri turnLor p.2 y.G →
    x.H = turnTri turnHP p.2 y.H →
    pushError p x = viaPhase r p.2 (pushError (r.map p) y) := by
  intro hf hg hh
  refine via_ext r p.2 fun u => ?_
  rw [(viaPhase_unit r).dot, ErrorAPI.pushError_pair, ErrorAPI.pushError_pair,
    defect_via r p hf hg hh]

end Sym

theorem makeSymmetryAPI : SymmetryAPI where
  algPair_turn := Sym.algPair_turn
  pair22_turn := Sym.pair22_turn
  pairBracket_turn := Sym.pairBracket_turn
  moment_turn := Sym.moment_turn
  quadratic_via := Sym.quadratic_via
  current_via := Sym.current_via
  contact_via := Sym.contact_via
  triple_via := Sym.triple_via
  quart_via := Sym.quart_via
  second_via := Sym.second_via
  pushError_via := Sym.pushError_via

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeSymmetryAPI
end

/-!
## Wall tangencies and reflection

At a fixed point of wall reflection, the fixed part of the adjoint
representation is precisely the stabilizer of the normal tractor.
Thus the phase components valued there transform like signed tensor
forms on tangential trace. We relate this description, the reflection
condition on traces, and the geometric vanishing condition on the
wall.

Provides `EdgeAPI`.
-/

section
namespace Sym
open scoped VRing
open Internal CEFE.FormCalc

/-! ### Frame reflection at a wall point -/

theorem rot_symm {p} (hz : ESU.z p = 0) : (rot p.2)ᵀ = rot p.2 := by
  rw [← rot_space .wall, Reflection.space, S3.mirror_eq_self_iff.mpr hz]

theorem rot4_symm {p} (hz : ESU.z p = 0) : (rot4 p.2)ᵀ = rot4 p.2 := by
  rw [← rot4_space .wall, Reflection.space, S3.mirror_eq_self_iff.mpr hz]

def normal (p : ESU) := -S3.xyz p.2
def perp (d : V 3) : Tcr := (0, vecT 0 d, 0)
def flip3 (d x : V 3) := x - (2 * dot d x) • d
def flip4 (d : V 3) (x : V 4) := vecT (x 0) (flip3 d (ADS.space x))
def flipLor (d : V 3) (c : LorAlg) : LorAlg := (flip3 d c.1, -flip3 d c.2)
def flipAlg (d : V 3) (a : TAlg) : TAlg := (a.lam, flip4 d a.e, flip4 d a.p, flipLor d a.γ)

section
variable {p : ESU} (hz : ESU.z p = 0)
include hz

theorem wall_perp : ESU.I₀ p = perp (normal p) := by
  rw [ESU.I₀, hz, zero_div]
  rfl

theorem wall_unit : (perp (normal p)).dot (perp (normal p)) = 1 := by
  rw [← wall_perp hz, unit_tractor]

theorem wall_flip3 (x) : rotT p.2 *ᵥ x = flip3 (normal p) x := by
  rw [rotT, rot_symm hz, flip3, normal, dot_eq, neg_dotProduct, mul_neg, neg_smul, smul_neg,
    neg_neg]
  exact ESU.mirrorO_wall hz x

theorem wall_leg (x) : turnLeg p.2 x = flip4 (normal p) x := by
  rw [turnLeg_eq, wall_flip3 hz, flip4]

theorem wall_lor (c) : turnLor p.2 c = flipLor (normal p) c := by
  rw [turnLor, wall_flip3 hz, wall_flip3 hz, flipLor]

theorem wall_alg (a) : turnAlg p.2 a = flipAlg (normal p) a := by
  rw [turnAlg_eq, wall_leg hz, wall_leg hz, wall_lor hz, flipAlg]

end

theorem flipAlg_action (d : V 3) (hu : (perp d).dot (perp d) = 1) (a) :
    flipAlg d a = a - (2 : ℝ) • skewTractor (a.act (perp d)) (perp d) := by
  vring_mod [hu]

theorem turnAlg_iff {p} (hz : ESU.z p = 0) (a) :
    turnAlg p.2 a = a ↔ a.act (ESU.I₀ p) = 0 := by
  rw [wall_alg hz, flipAlg_action _ (wall_unit hz), ← wall_perp hz]
  constructor
  · intro h
    replace h := congrArg (fun b : TAlg => b.act (ESU.I₀ p)) h
    rw [(lft act_bil _).map_sub, act_bil.smul_left, skewTractor_act, dot_act,
      unit_tractor, one_smul, zero_smul, sub_zero] at h
    exact (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left (by norm_num)
  · intro h; rw [h, skew_zero, smul_zero, sub_zero]

def pureLor (c : LorAlg) : TAlg := (0, 0, 0, c)

set_option backward.isDefEq.respectTransparency.types false in
theorem pureLor_turn (q c) : turnAlg q (pureLor c) = pureLor (turnLor q c) := by
  simp only [turnAlg_eq, pureLor, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ, (turnLeg_unit.lin q).map_zero]

theorem pureLor_act (d c) :
    (pureLor c).act (perp d) = 0 ↔ insertJ (perp d) c = 0 := by
  constructor <;> intro h <;> vring_mod [h]

theorem turnLor_iff {p} (hz : ESU.z p = 0) (c) :
    turnLor p.2 c = c ↔ insertJ (ESU.I₀ p) c = 0 := by
  have hi : Function.Injective pureLor := fun _ _ h => congrArg TAlg.γ h
  rw [← hi.eq_iff, ← pureLor_turn, turnAlg_iff hz, wall_perp hz, pureLor_act]

theorem flip_tangent (d x) :
    ((1 : ℝ) / 2) • (x + flip4 d x) = x - ((perp d).n ⬝ᵥ x) • (perp d).n := by
  rw [dotProduct, Fin.sum_univ_four]
  vring

theorem vecMulVec_eval (x y z : V 4) : vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec]
  exact funext fun i => mul_comm (x i) _

theorem tangent_eq {p} (hz : ESU.z p = 0) :
    tangent p = 1 - vecMulVec (ESU.I₀ p).n (ESU.I₀ p).n := by
  have hf (x) : rot4 p.2 *ᵥ x = flip4 (normal p) x := by
    rw [← wall_leg hz, turnLeg, rot4_symm hz]
  refine ext_of_mulVec_single fun i => ?_
  rw [tangent, smul_mulVec, add_mulVec, sub_mulVec, vecMulVec_eval, one_mulVec,
    hf, flip_tangent, wall_perp hz]

theorem tangent_symm {p} (hz : ESU.z p = 0) : (tangent p)ᵀ = tangent p := by
  rw [tangent, transpose_smul, transpose_add, transpose_one, rot4_symm hz]

theorem tangent_rot {p} (hz : ESU.z p = 0) :
    tangent p * rot4 p.2 = tangent p := by
  have h : rot4 p.2 * rot4 p.2 = 1 := by
    simpa only [rot4_symm hz] using rot4_orth p.2
  rw [tangent, smul_mul_assoc, add_mul, one_mul, h, add_comm]

theorem rot_tangent {p} (hz : ESU.z p = 0) :
    rot4 p.2 * tangent p = tangent p := by
  have h := congrArg transpose (tangent_rot hz)
  rwa [transpose_mul, tangent_symm hz, rot4_symm hz] at h

theorem half_self {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) :
    ((1 : ℝ) / 2) • (x+x) = x := by
  rw [← two_smul ℝ x, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul]

theorem tangent_mul {p} (hz : ESU.z p = 0) : tangent p * tangent p = tangent p := by
  conv => lhs; lhs; rw [tangent]
  rw [smul_mul_assoc, add_mul, one_mul, rot_tangent hz, half_self]

theorem tangent_n {p} (hz : ESU.z p = 0) :
    tangent p *ᵥ (ESU.I₀ p).n = 0 := by
  have h (d) : (perp d).n ⬝ᵥ (perp d).n = (perp d).dot (perp d) := by
    rw [dotProduct, Fin.sum_univ_four]
    vring
  rw [tangent_eq hz, sub_mulVec, vecMulVec_eval, wall_perp hz, h, wall_unit hz, one_mulVec,
    one_smul, sub_self]

/-! ### Traces -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E → F} {T : S3 → E → E}

theorem map_sum4' (h : IsLinearMap ℝ L) (x) :
    L (sum4 x) = sum4 fun i => L (x i) := by
  simp only [sum4, h.map_add]

theorem pull₁_map (h : IsLinearMap ℝ L) (P x) :
    pull₁ P (L ∘ x) = L ∘ pull₁ P x := by
  funext i
  simp only [pull₁, push, Function.comp_apply, map_sum4' h, h.map_smul]

theorem pull₂_map (h : IsLinearMap ℝ L) (P x) :
    pull₂ P (map₂ L x) = map₂ L (pull₂ P x) := by
  apply Two.ext; intro i j
  simp only [pull₂_get, get_map h, map_sum4' h, h.map_smul]

theorem pull₁_lin (P) : IsLinearMap ℝ (pull₁ (E := E) P) := by poly_fam
theorem pull₂_lin (P) : IsLinearMap ℝ (pull₂ (E := E) P) := by poly_fam

theorem pull₁_bil : IsBilinearMap ℝ (pull₁ (E := E)) := by poly_fam

theorem tangent_turnOne {p} (hz : ESU.z p = 0) (x) :
    pull₁ (tangent p) (turnOne T p.2 x) = pull₁ (tangent p) (T p.2 ∘ x) := by
  rw [turnOne, ← pull₁_mul, rot_tangent hz]
  rfl

theorem tangent_turnTwo {p} (hz : ESU.z p = 0) (x) :
    pull₂ (tangent p) (turnTwo T p.2 x) = pull₂ (tangent p) (map₂ (T p.2) x) := by
  rw [turnTwo, ← pull₂_mul, rot_tangent hz]

end

theorem fixes_alg {p} (hz : ESU.z p = 0) {A : Frm TAlg}
    (hA : ∀ i, (A i).act (ESU.I₀ p) = 0) :
    turnAlg p.2 ∘ A = A := funext fun i => (turnAlg_iff hz _).mpr (hA i)

theorem fixes_one {p} (hz : ESU.z p = 0) {A : Frm TAlg}
    (hA : ∀ i, (A i).act (ESU.I₀ p) = 0) :
    pull₁ (tangent p) A = pull₁ (tangent p) (turnOne turnAlg p.2 A) := by
  rw [tangent_turnOne hz, fixes_alg hz hA]

theorem fixes_two {p} (hz : ESU.z p = 0) {b : Two TAlg}
    (hb : ∀ i j, (b.get i j).act (ESU.I₀ p) = 0) :
    pull₂ (tangent p) b = pull₂ (tangent p) (turnTwo turnAlg p.2 b) := by
  have h : map₂ (turnAlg p.2) b = b := by
    apply Two.ext; intro i j
    rw [get_map (turnAlg_unit.lin _)]
    exact (turnAlg_iff hz _).mpr (hb i j)
  rw [tangent_turnTwo hz, h]

theorem vanishes_iff {p} (hz : ESU.z p = 0) {A : Frm TAlg}
    (hA : ∀ i, (A i).act (ESU.I₀ p) = 0) :
    pull₁ (tangent p) A = 0 ↔ viaConn .wall p.2 A = A := by
  have h : turnOne turnAlg p.2 A = pull₁ (rot4 p.2) A :=
    congrArg (pull₁ (rot4 p.2)) (fixes_alg hz hA)
  rw [viaConn, connSign, neg_one_smul, h, tangent, pull₁_bil.smul_left,
    pull₁_bil.add_left, pull₁_one, smul_eq_zero_iff_right (by norm_num : (1 : ℝ)/2 ≠ 0),
    neg_eq_iff_add_eq_zero, add_comm]

theorem traceOne_iff {p} (hz : ESU.z p = 0) (c) :
    traceOne p c ↔ pull₁ (tangent p) (insertJ₁ (ESU.I₀ p) c) = 0 := by
  rw [traceOne, tangent_turnOne hz, pull₁_map (turnLor_unit.lin _)]
  have h : insertJ₁ (ESU.I₀ p) c = insertJ (ESU.I₀ p) ∘ c := rfl
  rw [h, pull₁_map (rgt insertJ_bil _), eq_comm]
  simp only [funext_iff, Function.comp_apply, Pi.zero_apply, turnLor_iff hz]

theorem two_eq {E : Type} [AddCommGroup E] {x y : Two E} :
    x = y ↔ ∀ i j, x.get i j = y.get i j :=
  ⟨by rintro rfl; intros; rfl, Two.ext⟩

theorem get_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i j) :
    (0 : Two E).get i j = 0 :=
  (plin% (fun r : Two E => r.get i j)).map_zero

theorem traceTwo_iff {p} (hz : ESU.z p = 0) (F) :
    traceTwo p F ↔ pull₂ (tangent p) (map₂ (insertJ (ESU.I₀ p)) F) = 0 := by
  have l := turnLor_unit.lin p.2
  have k := rgt insertJ_bil (ESU.I₀ p)
  rw [traceTwo, tangent_turnTwo hz, pull₂_map l, pull₂_map k, eq_comm]
  simp only [two_eq, get_map l, get_map k, get_zero, turnLor_iff hz]

theorem traceOne_congr {p} (hz : ESU.z p = 0)
    {c c'} (hc : pull₁ (tangent p) c = pull₁ (tangent p) c') :
    traceOne p c ↔ traceOne p c' := by
  have eq (x) :
      pull₁ (tangent p) (turnOne turnLor p.2 x) = turnLor p.2 ∘ pull₁ (tangent p) x := by
    rw [tangent_turnOne hz, pull₁_map (turnLor_unit.lin _)]
  rw [traceOne, traceOne, eq, eq, hc]

theorem traceTwo_congr {p} (hz : ESU.z p = 0)
    {F F'} (hF : pull₂ (tangent p) F = pull₂ (tangent p) F') :
    traceTwo p F ↔ traceTwo p F' := by
  rw [traceTwo_iff hz, traceTwo_iff hz, pull₂_map (rgt insertJ_bil _),
    pull₂_map (rgt insertJ_bil _), hF]

theorem traceTwo_op {p} {A : Frm TAlg}
    (hA : pull₁ (tangent p) A = pull₁ (tangent p) (turnOne turnAlg p.2 A))
    {c} (hc : traceOne p c) :
    traceTwo p (w11 TAlg.op A c) := by
  have h : IsBilinearMap ℝ TAlg.op := by poly_fam
  rw [traceTwo, ← op_one_turn, ← w11_pull _ h, ← w11_pull _ h, ← hA, ← hc]

/-! ### Vanishing of flux -/

attribute [local instance] makePairingAPI

theorem pull₁_normal (n : V 4) (A : Frm TAlg) (i) :
    pull₁ (vecMulVec n n) A i = n i • ∑ j, n j • A j := by
  simp only [pull₁, push, sum4_eq, transpose_apply, vecMulVec_apply,
    Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm])

theorem normal_wedge {p} (hz : ESU.z p = 0) {A : Frm TAlg}
    (hA : pull₁ (tangent p) A = 0) :
    w11 (· • ·) (ESU.I₀ p).n A = 0 := by
  rw [tangent_eq hz, (lft pull₁_bil _).map_sub, pull₁_one, sub_eq_zero] at hA
  rw [hA]
  apply Two.ext; intro i j
  rw [get_w11, pull₁_normal, pull₁_normal, smul_comm, sub_self, get_zero]

theorem dot_moment (n : V 4) (A b) :
    n ⬝ᵥ moment A b = pair22 (w11 (· • ·) n A) b := by
  have hd (m : Tri ℝ) : n ⬝ᵥ m = w13 (· • ·) n m := by
    simp only [w13, dotProduct, smul_eq_mul, sum4_eq]
  have hb := PairingAPI.algPair_bil
  rw [hd, moment, pair22]
  exact (w22_assoc hb smul_bil hb (fun s a b => hb.smul_left s a b) n A b).symm

theorem vanishes_moment {p} (hz : ESU.z p = 0) {A}
    (hA : pull₁ (tangent p) A = 0) (b) :
    (ESU.I₀ p).n ⬝ᵥ moment A b = 0 := by
  rw [dot_moment, normal_wedge hz hA, pair22_zero_left]

/-! ### Linearity of the conditions -/

def traceSub {E : Type} [AddCommGroup E] [Module ℝ E] {P T : E → E}
    (hp : IsLinearMap ℝ P) (ht : IsLinearMap ℝ T) : Submodule ℝ E :=
  let f := hp.mk' _
  (f.eqLocus (f.comp (ht.mk' _))).copy {x | P x = P (T x)} rfl

def traceOneSub (p : ESU) : Submodule ℝ (Frm LorAlg) :=
  traceSub (pull₁_lin (tangent p)) (turnLor_unit.one.lin p.2)

def traceTwoSub (p : ESU) : Submodule ℝ (Two LorAlg) :=
  traceSub (pull₂_lin (tangent p)) (turnLor_unit.two.lin p.2)

def edgeSub (p : ESU) : Submodule ℝ Phase :=
  let a := (plin% Phase.a).mk' _
  let c := (plin% Phase.c).mk' _
  let f := (plin% Phase.F).mk' _
  let vanishes := LinearMap.ker (((pull₁_lin (tangent p)).mk' _).comp a)
  (vanishes ⊓ ((traceOneSub p).comap c ⊓ (traceTwoSub p).comap f)).copy {x | Edge p x}
    (Set.ext fun _ => ⟨fun h => ⟨h.vanishes, h.c, h.f⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩)

end Sym

theorem makeEdgeAPI : EdgeAPI where
  tangent_eq := Sym.tangent_eq
  tangent_mul := Sym.tangent_mul
  tangent_symm := Sym.tangent_symm
  tangent_rot := Sym.tangent_rot
  rot_tangent := Sym.rot_tangent
  tangent_n := Sym.tangent_n
  turnAlg_iff := Sym.turnAlg_iff
  turnLor_iff := Sym.turnLor_iff
  fixes_one := Sym.fixes_one
  fixes_two := Sym.fixes_two
  vanishes_iff := Sym.vanishes_iff
  vanishes_moment := Sym.vanishes_moment
  traceOne_iff := Sym.traceOne_iff
  traceTwo_iff := Sym.traceTwo_iff
  traceTwo_op := Sym.traceTwo_op
  traceOne_congr := Sym.traceOne_congr
  traceTwo_congr := Sym.traceTwo_congr
  traceOne_zero p := (Sym.traceOneSub p).zero_mem
  traceOne_add {p} := (Sym.traceOneSub p).add_mem
  traceOne_sub {p} := (Sym.traceOneSub p).sub_mem
  traceOne_smul {p _} t := (Sym.traceOneSub p).smul_mem t
  traceTwo_zero p := (Sym.traceTwoSub p).zero_mem
  traceTwo_add {p} := (Sym.traceTwoSub p).add_mem
  traceTwo_sub {p} := (Sym.traceTwoSub p).sub_mem
  traceTwo_smul {p _} t := (Sym.traceTwoSub p).smul_mem t
  edge_zero p := (Sym.edgeSub p).zero_mem
  edge_add {p} := (Sym.edgeSub p).add_mem
  edge_sub {p} := (Sym.edgeSub p).sub_mem
  edge_smul {p _} t := (Sym.edgeSub p).smul_mem t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeEdgeAPI
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
