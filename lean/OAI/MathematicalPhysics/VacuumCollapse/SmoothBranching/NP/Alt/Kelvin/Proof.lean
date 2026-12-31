module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelKelvinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelSphereAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereSky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin.Hodge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelInvert
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Rose.At
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Homogeneous model matching
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open Plane Filter Set Ultra News
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

local notation "g₀" => eta 4
local notation "⟪" a ", " b "⟫" => bil g₀ a b
local notation "X" => V 4
local notation "Y" => V 3
local notation "R" => T4 4
local notation "M" => Mat 4 4

/-! ## Domain -/

lemma zone_iff (z : X) : z ∈ zone 1 ↔ 0 ≤ Q z ∧ z ≠ 0 := by
  rw [Q_eq]
  simp only [zone, mem_ofPred_eq, one_mul]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, sub_nonneg,
    sq_le_sq, abs_of_nonneg (rad_nonneg _), abs_le]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨h, ?_⟩
    rintro rfl
    simp at hr
  · rintro ⟨⟨hl, hr⟩, h⟩
    refine ⟨(rad_nonneg _).lt_of_ne ?_, hl, hr⟩
    intro e
    apply h
    rw [← tx_sp z, rad_eq_zero.mp e.symm, show z 0 = 0 by linarith]
    simp

lemma zone_mulVec {z : X} (hz : z ∈ zone 1)
    {B : M} (hb : pull g₀ B = g₀) : (B *ᵥ z) ∈ zone 1 := by
  rw [zone_iff] at *
  rw [Q_mulVec hb]
  refine ⟨hz.1, fun e => hz.2 ?_⟩
  rw [← Matrix.one_mulVec z, ← mat_inv_mul (det_ne_of_pull_eta hb),
    ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]

lemma zone_pos {z : X} (h : 0 < Q z) : z ∈ zone 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (Q_pos.mp h)
  exact ⟨by linarith, hl.le, by rw [one_mul]; exact hr.le⟩

section
variable {o : Rose} {n : Y}

lemma zone_U (h : o.At n) : o.U n ∈ zone 1 := by
  rw [zone_iff, Q, h.uu, zero_div]
  exact ⟨le_rfl, fun e => by simpa [e] using h.past⟩

lemma edge_U (h : o.At n) : o.U n 0 = -rad (sp (o.U n)) := by
  apply neg_eq_iff_eq_neg.mp
  rw [← abs_of_neg h.past]
  apply (sq_eq_sq₀ (abs_nonneg _) (rad_nonneg _)).mp
  have he := Q_eq (o.U n)
  rw [Q, h.uu] at he
  rw [sq_abs]; linarith

end
/-! ## Lorentz covariance -/

lemma pull_inv {B : M} (hb : pull g₀ B = g₀) : pull g₀ B⁻¹ = g₀ := by
  calc
    _ = pull (pull g₀ B) B⁻¹ := by rw [hb]
    _ = g₀ := by rw [← pull_mul, mat_mul_inv (det_ne_of_pull_eta hb), pull_one]

lemma pair {B : M} (hb : pull g₀ B = g₀) (x y) :
    ∑ a, ∑ b, g₀⁻¹ a b * B x a * B y b = g₀⁻¹ x y := by
  have h := push_inv_pull g₀ (det_ne_of_pull_eta hb)
  rw [hb] at h
  conv_rhs => rw [← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring

lemma weyl_pull {A : R} (h : Weyl g₀ A)
    {B : M} (hb : pull g₀ B = g₀) : Weyl g₀ (pull4 A B) := by
  constructor <;> simp only [pull4, eval4, Matrix.col_apply] <;> intro i j
  · intro k l; tensor_ring [h.skew_left]
  · intro k l; tensor_ring [h.skew_right]
  · intro k l; tensor_ring [h.swap]
  · intro k l
    trans ∑ a, ∑ b, ∑ c, ∑ d, (A a b c d + A a c d b + A a d b c) *
      B a i * B b j * B c k * B d l
    · tensor_ring
    simp [h.bianchi]
  · tensor_ring [pair hb, h.trace]

lemma eval_add (T S : R) (a b c d : X) :
    eval4 (T + S) a b c d = eval4 T a b c d + eval4 S a b c d := by
  simp only [eval4, Pi.add_apply]
  tensor_ring

lemma pull_add (T S : R) (B : M) : pull4 (T + S) B = pull4 T B + pull4 S B :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => eval_add ..

lemma pull_smul (q : ℝ) (T : R) (B : M) : pull4 (q • T) B = q • pull4 T B := by
  funext i j k l
  simp only [pull4, eval4, Pi.smul_apply, smul_eq_mul]
  tensor_ring

def act (B : M) : R →L[ℝ] R :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => pull4 T B
    map_add' := fun _ _ => pull_add ..
    map_smul' := fun _ _ => pull_smul ..
  }

def vec (B : M) : X →L[ℝ] X := LinearMap.toContinuousLinearMap (Matrix.toLin' B)

lemma flat (D : X → R) (z : X) (a i j k l) :
    Coord.nabla4 (fun _ => g₀) D z a i j k l = pd a D z i j k l := by
  simp [Coord.nabla4, Coord.christ_const]

def reading (B : M) (D : X → R) (z : X) : R :=
  pull4 (D (B *ᵥ z)) B

lemma nabla {B : M} {D : X → R} {z : X} (h : DifferentiableAt ℝ D (B *ᵥ z)) (a i j k l) :
    Coord.nabla4 (fun _ => g₀) (reading B D) z a i j k l =
      ∑ r, ∑ s, ∑ t, ∑ w, ∑ x,
        Coord.nabla4 (fun _ => g₀) D (B *ᵥ z) r s t w x *
        B r a * B s i * B t j * B w k * B x l := by
  have hp : pd a (reading B D) z =
      pull4 (∑ r, B r a • pd r D (B *ᵥ z)) B := by
    have hchain := ((act B).hasFDerivAt.comp z
      (h.hasFDerivAt.comp z (vec B).hasFDerivAt)).fderiv
    change fderiv ℝ (reading B D) z = _ at hchain
    rw [pd, hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change pull4 (fderiv ℝ D (B *ᵥ z) (B *ᵥ Pi.single a 1)) B = _
    rw [Matrix.mulVec_single_one, fderiv_apply_eq_sum_pd]
    rfl
  simp only [flat, hp, pull4, eval4, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring

lemma maxwell {B : M} (hb : pull g₀ B = g₀) {z : X} {D : X → R}
    (h : MaxwellAt (fun _ => g₀) D (B *ᵥ z)) :
    MaxwellAt (fun _ => g₀) (reading B D) z := by
  have hd := h.cd.differentiableAt (by simp)
  constructor
  · exact (act B).contDiff.contDiffAt.comp z (h.cd.comp z (vec B).contDiff.contDiffAt)
  · exact weyl_pull h.weyl hb
  · intro j k l
    simp_rw [nabla hd]
    tensor_ring [pair hb, h.div]
  · intro a i j k l
    simp_rw [nabla hd]
    let D' := Coord.nabla4 (fun _ => g₀) D (B *ᵥ z)
    trans ∑ r, ∑ s, ∑ t, ∑ w, ∑ x,
      (D' r s t w x + D' s t r w x + D' t r s w x) *
        B r a * B s i * B t j * B w k * B x l
    · unfold D'
      tensor_ring
    simp [D', h.curl]

/-! ## Pure electric fields

`Potential` isolates the hypotheses we need from the circle integral
calculation. All computations in rest coordinates.
-/

def E (D : X → R) (a b z : X) : ℝ := eval4 (D z) z a z b

structure Potential (D : X → R) (o : Rose) (k : Y → ℝ) : Prop where
  frame : ∀ n ∈ sky, o.At n
  dU : ∀ n ∈ sky, DifferentiableAt ℝ o.U n
  dk : ∀ n ∈ sky, DifferentiableAt ℝ k n
  max : ∀ z ∈ zone 1, MaxwellAt (fun _ => g₀) D z
  curl : ∀ z ∈ zone 1, ∀ a b c,
    fderiv ℝ (E D a b) z c = fderiv ℝ (E D a c) z b
  mag : ∀ z ∈ zone 1, ∀ a b, eval4 (dual2 (D z)) z a z b = 0
  edge : ∀ n ∈ sky, ∀ a b,
    E D a b (o.U n) = -k n * ⟪o.U n, a⟫ * ⟪o.U n, b⟫

namespace Potential
open SmoothBranching.Extensions

variable {D : X → R} {o : Rose} {k : Y → ℝ} (h : Potential D o k)
include h
variable {z : X}

lemma skew (hz : z ∈ zone 1) (a b c d) :
    eval4 (D z) a b c d = -eval4 (D z) a b d c := by
  unfold eval4
  tensor_ring [(h.max _ hz).weyl.skew_right]

lemma swap (hz : z ∈ zone 1) (a b c d) :
    eval4 (D z) a b c d = eval4 (D z) c d a b := by
  unfold eval4
  tensor_ring [(h.max _ hz).weyl.swap]

lemma wedge (hz : z ∈ zone 1) (p a b c) :
    ⟪z, a⟫ * eval4 (D z) z p b c =
      ⟪z, b⟫ * eval4 (D z) z p a c - ⟪z, c⟫ * eval4 (D z) z p a b := by
  have e := dual2_wedge (D z) z p z (h.skew hz z p) (h.mag z hz p) a b c
  rw [h.skew hz z p c a] at e
  linear_combination e

/-! ### Kelvin transform -/

lemma normal (hq : 0 < Q z) (p a b) :
    eval4 (D z) z p a b =
      (⟪z, a⟫ * E D p b z - ⟪z, b⟫ * E D p a z) / ⟪z, z⟫ := by
  rw [eq_div_iff (by unfold Q at hq; linarith), mul_comm]
  exact h.wedge (zone_pos hq) p z a b

lemma flip (hz : z ∈ zone 1) (a b c d) :
    eval4 (D z) a b (reflection z *ᵥ c) (reflection z *ᵥ d) =
      eval4 (D z) a b c d
      - ⟪z, c⟫ / Q z * eval4 (D z) z d a b
      + ⟪z, d⟫ / Q z * eval4 (D z) z c a b := by
  rw [reflection_mulVec, reflection_mulVec]
  simp only [eval4_linear3.map_sub, eval4_linear3.map_smul,
    eval4_linear4.map_sub, eval4_linear4.map_smul, smul_eq_mul]
  tensor_ring [h.swap hz, h.skew hz]

lemma flip_comm (hq : 0 < Q z) (a b c d) :
    eval4 (D z) a b (reflection z *ᵥ c) (reflection z *ᵥ d) =
    eval4 (D z) c d (reflection z *ᵥ a) (reflection z *ᵥ b) := by
  have hz := zone_pos hq
  rw [h.flip hz, h.flip hz,
    h.normal hq, h.normal hq, h.normal hq, h.normal hq]
  unfold E
  tensor_ring [h.swap hz]

lemma invariant (hq : 0 < Q z) : pull4 (D z) (reflection z) = D z := by
  funext i j k l
  rw [← eval4_single (pull4 _ _), eval4_pull4, h.flip_comm hq]
  simp only [Matrix.mulVec_mulVec, reflection_mul_self, Matrix.one_mulVec]
  rw [h.swap (zone_pos hq), eval4_single]

omit h in
lemma det_reflection (hq : Q z ≠ 0) : (reflection z).det = -1 := by
  let A : Mat 4 1 := Matrix.of fun i _ => z i
  let B : Mat 1 4 := Matrix.of fun _ j => (Q z)⁻¹ * (g₀ *ᵥ z) j
  have e : reflection z = 1 - A * B := by
    ext i j
    simp only [reflection, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, A, B, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul]
    ring
  have p : (B * A) 0 0 = (Q z)⁻¹ * ⟪z, z⟫ := by
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
    change _ = (Q z)⁻¹ * ∑ j, z j * (g₀ *ᵥ z) j
    tensor_ring
  rw [e, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one, Matrix.sub_apply,
    Matrix.one_apply_eq, p, show ⟪z, z⟫ = Q z * 2 by unfold Q; ring,
    ← mul_assoc, inv_mul_cancel₀ hq]
  norm_num

lemma anti (hq : 0 < Q z) :
    pull4 (dual2 (D z)) (reflection z) = -dual2 (D z) := by
  rw [pull_dual2 _ (pull_reflection _), h.invariant hq, det_reflection hq.ne', neg_one_smul]

/-! ### Electric slots -/

lemma dE (hz : z ∈ zone 1) (a b : X) : DifferentiableAt ℝ (E D a b) z := by
  have hd := (h.max _ hz).cd.differentiableAt (by simp)
  unfold E eval4
  fun_prop

variable {n : Y}
local notation "L" => o.U n
local notation "N" => o.N n
local notation "e" => o.e n

lemma d_edge (hn : n ∈ sky) (i) :
    fderiv ℝ (E D N N) L (e i) = -da3 i k n := by
  have hf := h.frame n hn
  let P : X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (fun x => ⟪x, N⟫) bil_linear1)
  have dp := P.hasFDerivAt.comp n (h.dU n hn).hasFDerivAt
  have da := (h.dE (zone_U hf) N N).hasFDerivAt.comp n (h.dU n hn).hasFDerivAt
  have db := (((h.dk n hn).hasFDerivAt.neg).mul dp).mul dp
  have eq := da3_congr hn (by
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact h.edge m hm _ _) da.differentiableAt db.differentiableAt i
  simp only [da3, da.fderiv, db.fderiv] at eq
  change fderiv ℝ (E D N N) L (e i) =
    (-k n * ⟪L, N⟫) * ⟪e i, N⟫ +
      ⟪L, N⟫ * (-k n * ⟪e i, N⟫ + ⟪L, N⟫ * -da3 i k n) at eq
  simpa only [hf.en, hf.un, mul_zero, one_mul, zero_add] using eq

lemma along (hn : n ∈ sky) (i) {t : ℝ} (ht : 0 ≤ t) :
    let z := L + t • N
    2 * t * eval4 (D z) z N N (e i) = E D N (e i) z := by
  intro z
  have f := h.frame _ hn
  have q : ⟪z, z⟫ = 2 * t := by
    simp only [z, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
    rw [gswap N L, f.un, f.uu, f.nn]
    ring
  have en : ⟪z, N⟫ = 1 := by simp [z, bil_add_left, bil_smul_left, f.un, f.nn]
  have ee : ⟪z, e i⟫ = 0 := by
    rw [show z = L + t • N from rfl, bil_add_left, bil_smul_left, f.ue, gswap N, f.en]
    simp
  have hz : z ∈ zone 1 := by
    rw [zone_iff, Q, q]
    exact ⟨by positivity, fun hz => by simp [hz, bil_zero_left] at en⟩
  rw [← q, h.wedge hz, en, ee, one_mul, zero_mul, sub_zero]
  rfl

lemma last (hn : n ∈ sky) (i) :
    eval4 (D L) L N N (e i) = -da3 i k n / 2 := by
  let p (t : ℝ) := L + t • N
  have p0 : p 0 = L := by simp [p]
  have hz := zone_U (h.frame n hn)
  have hz0 : p 0 ∈ zone 1 := p0.symm ▸ hz
  have dp : HasDerivAt p N 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const N).const_add L)
  let f (z : X) := eval4 (D z) z N N (e i)
  have df : DifferentiableAt ℝ f (p 0) := by
    have hd := (h.max _ hz0).cd.differentiableAt (by simp)
    unfold f eval4
    fun_prop
  have da := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul
    (df.hasFDerivAt.comp_hasDerivAt _ dp)
  have db := (h.dE hz0 N (e i)).hasFDerivAt.comp_hasDerivAt _ dp
  have eq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ da.hasDerivWithinAt
    (db.hasDerivWithinAt.congr_of_mem (fun _ ht => h.along hn i ht) self_mem_Ici)
  simp only [Function.comp_apply, p0, mul_zero, zero_mul, add_zero, mul_one] at eq
  rw [h.curl _ hz, h.d_edge hn] at eq
  unfold f at eq
  linarith

lemma simple (hn : n ∈ sky) (a b) :
    eval4 (D L) L N a b =
      ⟪L, a⟫ * eval4 (D L) L N N b -
      ⟪L, b⟫ * eval4 (D L) L N N a := by
  have f := h.frame _ hn
  simpa only [f.un, one_mul] using h.wedge (zone_U f) N N a b

lemma electric (hn : n ∈ sky) :
    o.slots n (D L) = (0, 0, -k n, 0, fun i => -da3 i k n / 2) := by
  have f := h.frame _ hn
  have ed := h.edge _ hn
  unfold E at ed
  unfold Rose.slots printSlots
  simp only [ed, f.ue, f.un, mul_zero, mul_one, h.last hn]
  have mid (i j) : eval4 (D L) L N (e i) (e j) = 0 := by
    rw [h.simple hn, f.ue, f.ue, zero_mul, zero_mul, sub_self]
  simp_rw [mid]
  rfl

/-! ### Magnetic slots -/

lemma starred (hn : n ∈ sky) (a b) :
    eval4 (dual2 (D L)) L N a b =
      k n * orient a b L N +
      ∑ j, (-da3 j k n / 2) * orient a b L (e j) := by
  have f := h.frame _ hn
  obtain ⟨w, hw⟩ := repr (show IsLinearMap ℝ (fun v => eval4 (D L) L N N v)
    from eval4_linear4)
  have r : eval4 (dual2 (D L)) L N a b = orient a b L w := by
    rw [eval4_dual2_eq_of_simple (D L) L N L (fun v => eval4 (D L) L N N v) (h.simple hn)]
    simp_rw [hw]
    convert contract (show IsLinearMap ℝ (orient a b L) from orient_linear4) w using 1
    tensor_ring
  have z : orient a b L L = 0 := by
    linarith [orient_skew34 a b L L]
  have t : ⟪L, w⟫ = k n := by
    rw [← hw, h.skew (zone_U f)]
    change -E D N N L = k n
    rw [h.edge _ hn, f.un, mul_one, mul_one, neg_neg]
  rw [r, f.expand hn w]
  simp only [orient_linear4.map_add, orient_linear4.map_sum, orient_linear4.map_smul,
    smul_eq_mul, z, mul_zero, add_zero, t]
  simp_rw [← hw, h.last hn]

lemma star_ee (hn : n ∈ sky) (i j) :
    eval4 (dual2 (D L)) L N (e i) (e j) = k n * orient L N (e i) (e j) := by
  have f := h.frame _ hn
  have vanish (l) : orient (e i) (e j) L (e l) = 0 := by
    rw [orient_swap, ← mul_self_eq_zero, orient_mul]
    simp [f.uu, f.ue]
  rw [h.starred hn, orient_swap]
  simp [vanish]

lemma star_Ne (hn : n ∈ sky) (i) :
    eval4 (dual2 (D L)) L N N (e i) =
      -(∑ j, orient L N (e i) (e j) * da3 j k n) / 2 := by
  rw [h.starred hn]
  tensor_ring [orient_skew12, orient_skew23, orient_skew34]

lemma magnetic (hn : n ∈ sky) :
    o.slots n (dual2 (D L)) =
      (0, 0, 0, Matrix.of fun i j => k n * orient L N (e i) (e j),
        fun i => -(∑ j, orient L N (e i) (e j) * da3 j k n) / 2) := by
  unfold Rose.slots printSlots
  simp only [h.mag _ (zone_U (h.frame _ hn)), h.star_ee hn, h.star_Ne hn]
  rfl

end Potential

/-! ## Return to initial frame -/

def rest (A : M) (o : Rose) : Rose :=
  ⟨fun n => A *ᵥ o.U n, fun n => A *ᵥ o.N n⟩

section
variable {o : Rose} {n : Y}

lemma rest_der (ho : o.Valid) (hn : n ∈ sky) (A : M) :
    HasFDerivAt (rest A o).U ((vec A).comp (fderiv ℝ o.U n)) n :=
  (vec A).hasFDerivAt.comp n ((ho.cd n hn).differentiableAt (by simp)).hasFDerivAt

lemma rest_e (ho : o.Valid) (hn : n ∈ sky) (A : M) (i) :
    (rest A o).e n i = A *ᵥ o.e n i := by
  unfold Rose.e da3
  rw [(rest_der ho hn A).fderiv]
  rfl

lemma rest_frame (ho : o.Valid) (hn : n ∈ sky)
    {A : M} (ha : pull g₀ A = g₀) (hp : (A *ᵥ o.U n) 0 < 0) :
    (rest A o).At n := by
  constructor
  · exact hp
  all_goals
    try simp only [rest_e ho hn]
    simp only [rest, ← bil_pull, ha]
  · exact (ho.frame n hn).uu
  · exact (ho.frame n hn).ue
  · exact (ho.frame n hn).un
  · exact (ho.frame n hn).ee
  · exact (ho.frame n hn).en
  · exact (ho.frame n hn).nn

lemma rest_slots (ho : o.Valid) (hn : n ∈ sky) (A : M) (T : R) :
    o.slots n (pull4 T A) = (rest A o).slots n T := by
  simp only [Rose.slots, printSlots, eval4_pull4, rest_e ho hn]
  rfl

end

lemma slots_add (o : Rose) (n : Y) (T S : R) :
    o.slots n (T + S) = o.slots n T + o.slots n S := by
  simp only [Rose.slots, printSlots, eval_add]
  rfl

lemma leading (D : X → R) {o : Rose} (ho : o.Valid) {A : M} (ha : pull g₀ A = g₀)
    {c : Charge} (h : Leading (rest A o) c D) :
    Leading o c (reading A D) where
  maxwell _ hz := maxwell ha (h.maxwell _ (zone_mulVec hz ha))
  homog y hy d hd := by
    rw [reading, Matrix.mulVec_smul, ← pull_smul, h.homog _ (zone_mulVec hy ha) d hd]
    rfl
  slots n hn := by rw [reading, rest_slots ho hn]; exact h.slots n hn

lemma scale_pull (A : M) (q : ℝ) (T : R) :
    pull4 T (q • A) = q ^ 4 • pull4 T A := by
  funext i j k l
  simp only [pull4, eval4, Matrix.col_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring

lemma change_back {D : X → R} {o : Rose} {c : Charge}
    (h : Leading o c D) {B : M} (hb : pull g₀ B = g₀)
    {z : X} (hz : 0 < Q z) :
    Q z • pull4 (reading B⁻¹ D (invert B z)) (jacmat (invert B) z) =
      pull4 (D z) (reflection z) := by
  have s : Q z * (Q z)⁻¹ ^ 4 = (Q z)⁻¹ ^ 3 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  have m := mat_inv_mul (det_ne_of_pull_eta hb)
  rw [jacmat_invert B hz.ne', scale_pull, reading, ← pull4_mul,
    ← mul_assoc, m, one_mul,
    invert, Matrix.mulVec_smul, Matrix.mulVec_mulVec, m, Matrix.one_mulVec,
    smul_smul, s, ← pull_smul, h.homog _ (zone_pos hz) _ (inv_pos.mpr hz)]

/-! ## Assembly -/

lemma close {z : X} (hz : z ∈ zone 1) : z ∈ closedWedge :=
  ⟨abs_le.mpr ⟨hz.2.1, by simpa only [one_mul] using hz.2.2⟩, hz.1⟩

lemma potential [CircleAPI] {T} (ht : TT ∞ T)
    (pure : ∀ n, rad n = 1 → dd (roll T) n = 0) (m : ℝ)
    {o : Rose} (frame : ∀ n ∈ sky, o.At n)
    (dU : ∀ n ∈ sky, DifferentiableAt ℝ o.U n)
    {k} (cd : ∀ n ∈ sky, ContDiffAt ℝ ∞ k n)
    (edge : ∀ n ∈ sky,
      2 * m + dd T (-dir (sp (o.U n))) / 2 = k n * rad (sp (o.U n)) ^ 3) :
    Potential (arc m T) o k where
  frame := frame
  dU := dU
  dk n hn := (cd n hn).differentiableAt (by simp)
  max z hz := ht.arc_maxwell (close hz) m
  curl z hz := ht.radial_curl (close hz) m
  mag z hz := ht.radial_dual (close hz) pure m
  edge n hn a b := by
    have hu := frame n hn
    have hr := (zone_U hu).1
    change radialE (arc m T) a b _ = _
    rw [ht.radial_edge hr (edge_U hu)]
    specialize edge n hn
    unfold dir at edge
    rw [edge, ← neg_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]

def plus (s : Notes) : X → R :=
  arc s.m (s.T + roll s.S)

def blueprint (s : Notes) : Blueprint where
  B := s.B
  D := reading s.B⁻¹ (plus s)
  m := s.m
  T := s.T - roll s.S

lemma valid [CircleAPI] {s : Notes} {c : Charge} {o : Rose}
    (ho : o.Valid) (hc : c.Valid) (h : s.Valid o c) :
    (blueprint s).Valid o c := by
  have plus_split : ∀ z ∈ zone 1,
      plus s z = arc s.m s.T z + dual2 (arc 0 s.S z) := by
    intro z hz
    rw [h.tt_S.arc_dual (close hz), ← h.tt_T.arc_add (close hz) h.tt_S.roll_tt, add_zero]
    rfl
  have hp := pull_inv h.lorentz
  let u := rest s.B⁻¹ o
  have frame : ∀ n ∈ sky, u.At n := fun n hn => rest_frame ho hn hp (h.past _ hn)
  have du : ∀ n ∈ sky, DifferentiableAt ℝ u.U n :=
    fun n hn => (rest_der ho hn _).differentiableAt
  have el := potential h.tt_T h.pure_T _ frame du hc.cd h.electric
  have mag := potential h.tt_S h.pure_S 0 frame du h.cd (by
    rw [mul_zero]
    simp only [zero_add]
    exact h.magnetic)
  have lead : Leading u c (plus s) := by
    have tt := h.tt_T.add h.tt_S.roll_tt
    refine ⟨fun _ hz => tt.arc_maxwell (close hz) _,
      fun _ hz _ hd => tt.arc_homog (close hz) _ hd, ?_⟩
    intro n hn
    have vol (i j) : orient (u.U n) (u.N n) (u.e n i) (u.e n j) = s.ω o n i j := by
      unfold u; rw [rest_e ho hn, rest_e ho hn]; rfl
    rw [plus_split _ (zone_U (frame n hn)), slots_add, el.electric hn, mag.magnetic hn]
    simp only [vol, Prod.mk_add_mk, zero_add, add_zero, Charge.palette, Prod.mk.injEq,
      true_and]
    constructor
    · ext i j
      simp [h.mag n hn]
    · funext i
      rw [Pi.add_apply, h.div n hn]
      ring
  have tt := h.tt_T.sub h.tt_S.roll_tt
  refine ⟨leading _ ho hp lead, h.lorentz, tt, tt.rest s.m, ?_⟩
  intro z hz
  have hq := Q_pos.mpr hz
  have hz' := zone_pos hq
  simp only [Blueprint.H, blueprint]
  rw [← tt.arc_wedge hz, change_back lead h.lorentz hq, plus_split z hz', pull_add,
    el.invariant hq, mag.anti hq, h.tt_S.arc_dual (close hz'), ← sub_eq_add_neg,
    ← h.tt_T.arc_sub (close hz') h.tt_S.roll_tt, sub_zero]

lemma roll_zero : roll 0 = 0 := by
  funext n
  ext i j
  change -(crossProduct n 0 j) = 0
  simp

public theorem theory [CircleAPI] [NotesAPI] : BlueprintAPI where
  place ho hm hc near := by
    obtain ⟨s, small, hs⟩ := NotesAPI.place ho hm hc near
    refine ⟨blueprint s, small, ?_⟩
    refine (hs.and hc).mono ?_
    rintro _ ⟨⟨pos, hs, hs'⟩, hc⟩
    refine ⟨pos, valid ho hc hs, ?_⟩
    intro hs₀
    obtain ⟨ht, hs, hm⟩ := hs' hs₀
    simp [blueprint, ht, hs, roll_zero, hm]

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Kelvin.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin
