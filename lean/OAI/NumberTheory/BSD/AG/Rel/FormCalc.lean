module
public import OAI.NumberTheory.BSD.AG.Rel.Matrix

/-!
# Calculating degrees and forms

Both `DegWith U L d` and `FormWith U L A` are additive relations.
They give the polarization, and satisfy the expected pullback rules
along integer affine maps with offset in U.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

open Pic (cl)
open scoped Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {U : AddSubgroup M.K}

theorem pt_mem (t : Tors) : t.pt ∈ M.pt.range := ⟨t,rfl⟩

omit [Fintype ι] in
theorem pow_pt_mem (t : ι → Tors) (i) : (pow ι).pt t i ∈ M.pt.range := pt_mem _

omit [Fintype ι] in
theorem Map.ray_mem (v : ι → ℤ) {t} (ht : t ∈ U) (i) : ray v t i ∈ U :=
  U.zsmul_mem ht _

theorem Map.row_mem (v : ι → ℤ) {t : (pow ι).K} (ht : ∀ i, t i ∈ U) :
    row v t ∈ U := by
  rw [row_apply]
  exact U.sum_mem (fun i _ => U.zsmul_mem (ht i) _)

omit [Fintype κ] in
theorem Map.lin_mem (B : Matrix κ ι ℤ) {t : (pow ι).K} (ht : ∀ i, t i ∈ U) (j) :
    lin B t j ∈ U := row_mem (B j) ht

variable [Curve.CubeAPI]

namespace DegWith
variable {L N : Line M.sp} {d e : ℤ}

theorem add (h : DegWith U L d) (h' : DegWith U N e) :
    DegWith U (L + N) (d + e) := by
  obtain ⟨s,hs,p⟩ := h.repr
  obtain ⟨t,ht,q⟩ := h'.repr
  refine ⟨h.rigid.add h'.rigid, s+t, U.add_mem hs ht, ?_⟩
  rw [map_add,p,q,add_smul,Map.const_add]
  simp only [map_add,cl_P_add_right]
  exact add_add_add_comm ..

theorem neg (h : DegWith U L d) : DegWith U (-L) (-d) := by
  obtain ⟨s,hs,p⟩ := h.repr
  refine ⟨h.rigid.neg, -s, U.neg_mem hs, ?_⟩
  rw [map_neg,p,neg_smul,Map.const_neg,map_add,map_add,map_neg,cl_P_neg_right,neg_add]

def subgroup (U : AddSubgroup M.K) : AddSubgroup (Line M.sp × ℤ) where
  carrier := {p | DegWith U p.1 p.2}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

theorem sub (h : DegWith U L d) (h' : DegWith U N e) :
    DegWith U (L - N) (d - e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem nsmul (h : DegWith U L d) (n : ℕ) :
    DegWith U (n • L) (n • d) :=
  (subgroup U).nsmul_mem (show (L, d) ∈ subgroup U from h) n

theorem zsmul (h : DegWith U L d) (n : ℤ) :
    DegWith U (n • L) (n • d) :=
  (subgroup U).zsmul_mem (show (L, d) ∈ subgroup U from h) n

theorem sum {J : Type*} (s : Finset J) {L : J → Line M.sp} {d : J → ℤ}
    (h : ∀ i ∈ s, DegWith U (L i) (d i)) :
    DegWith U (∑ i ∈ s, L i) (∑ i ∈ s, d i) := by
  have : ∑ i ∈ s, (L i, d i) ∈ subgroup U := (subgroup U).sum_mem h
  rw [← Prod.eta (∑ i ∈ s, (L i, d i)),Prod.fst_sum,Prod.snd_sum] at this
  exact this

omit [Curve.CubeAPI] in
theorem pull_repr (h : DegWith U L d) :
    ∃ t ∈ U, ∀ {Y : Shape} (x : Map Y M),
      cl (L.pull x.hom) = d • cl (θ x) + cl (P x (.const t)) := by
  obtain ⟨t,ht,p⟩ := h.repr
  refine ⟨t,ht,?_⟩
  intro Y x
  rw [← Pic.pull_cl, p, Pic.pull_cl, Line.add_pull, Line.zsmul_pull,
    θ_pull, P_pull, Map.id_comp, Map.const_comp, map_add, map_zsmul]

theorem polar (h : DegWith U L d) (x y : Map X M) :
    cl (L.pull (x + y).hom) =
      cl (L.pull x.hom) + cl (L.pull y.hom) + cl (P x (d • y)) := by
  obtain ⟨t,_,p⟩ := h.pull_repr
  rw [p,p,p,cl_θ_add,cl_P_add_left,cl_P_zsmul_right,
    smul_add,smul_add,add_right_comm,add_add_add_comm (d • cl (θ x))]

theorem shift (h : DegWith U L d) (s : M.K) (x : Map X M) :
    cl (L.pull (Map.const s + x).hom) =
      cl (L.pull x.hom) + cl (P x (.const (d • s))) := by
  rw [add_comm,h.polar,h.rigid.pull_const,map_zero,add_zero,Map.const_zsmul]

theorem translate (h : DegWith U L d) {s} (hs : s ∈ U) :
    DegWith U (L.pull (Map.const s + Map.id).hom) d := by
  have H := h.add (poincare (U.zsmul_mem hs d))
  rw [add_zero] at H
  apply H.of_cl (h.rigid.pull _)
  rw [h.shift,Map.id_hom,Line.pull_id,map_add]

theorem mul_z (h : DegWith U L d) (n : ℤ) :
    DegWith U (L.pull (n • Map.id).hom) (d * n^2) := by
  obtain ⟨t,ht,p⟩ := h.pull_repr
  refine ⟨h.rigid.pull _, n • t, U.zsmul_mem ht n, ?_⟩
  rw [p,cl_θ_zsmul,cl_P_zsmul_left,Map.const_zsmul,map_add,
    cl_P_zsmul_right,map_zsmul,mul_smul]

theorem mul_n (h : DegWith U L d) (n : ℕ) :
    DegWith U (L.pull (n • Map.id).hom) (d * (n : ℤ)^2) := by
  rw [← natCast_zsmul]
  exact h.mul_z _

theorem affine (h : DegWith U L d) {s} (hs : s ∈ U) (n : ℤ) :
    DegWith U (L.pull (Map.const s + n • Map.id).hom) (d * n^2) := by
  have H := (h.translate hs).mul_z n
  rw [← Line.pull_comp,← Map.comp_hom,Map.add_comp,Map.const_comp,Map.id_comp] at H
  exact H

theorem theta_affine {s} (hs : s ∈ U) (n : ℤ) :
    DegWith U (θ (Map.const s + n • Map.id)) (n^2) := by
  simpa using theta.affine hs n

theorem row (h : DegWith U L d) (v : ι → ℤ) :
    FormWith U (L.pull (Map.row v).hom) (d • Matrix.vecMulVec v v) := by
  obtain ⟨t,ht,p⟩ := h.pull_repr
  refine ⟨h.rigid.pull _, (symm_row v).smul _, Map.ray v t, Map.ray_mem v ht, ?_⟩
  rw [p,map_add,mat_zsmul,map_zsmul,← cl_θ_row,← Map.comp_const,
    cl_pair_ray_right,Map.comp_id]

theorem affine_row (h : DegWith U L d) {s} (hs : s ∈ U) (v : ι → ℤ) :
    FormWith U (L.pull (Map.const s + Map.row v).hom) (d • Matrix.vecMulVec v v) := by
  have H := (h.translate hs).row v
  rw [← Line.pull_comp,← Map.comp_hom,Map.add_comp,Map.const_comp,Map.id_comp] at H
  exact H

end DegWith

namespace FormWith
variable {L N : Line (pow ι).sp} {A B : Matrix ι ι ℤ}

theorem add (h : FormWith U L A) (h' : FormWith U N B) :
    FormWith U (L + N) (A + B) := by
  obtain ⟨s,hs,p⟩ := h.repr
  obtain ⟨t,ht,q⟩ := h'.repr
  refine ⟨h.rigid.add h'.rigid, h.symm.add h'.symm, s+t, fun i => U.add_mem (hs i) (ht i), ?_⟩
  rw [map_add,p,q,mat_add,Map.const_add]
  simp only [map_add,cl_pair_add_right]
  exact add_add_add_comm ..

theorem neg (h : FormWith U L A) : FormWith U (-L) (-A) := by
  obtain ⟨s,hs,p⟩ := h.repr
  refine ⟨h.rigid.neg, h.symm.neg, -s, fun i => U.neg_mem (hs i), ?_⟩
  rw [map_neg,p,mat_neg,Map.const_neg,map_add,map_add,map_neg,cl_pair_neg_right,neg_add]

def subgroup (U : AddSubgroup M.K) : AddSubgroup (Line (pow ι).sp × Matrix ι ι ℤ) where
  carrier := {p | FormWith U p.1 p.2}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

theorem sub (h : FormWith U L A) (h' : FormWith U N B) :
    FormWith U (L - N) (A - B) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem nsmul (h : FormWith U L A) (n : ℕ) :
    FormWith U (n • L) (n • A) :=
  (subgroup U).nsmul_mem (show (L, A) ∈ subgroup U from h) n

theorem zsmul (h : FormWith U L A) (n : ℤ) :
    FormWith U (n • L) (n • A) :=
  (subgroup U).zsmul_mem (show (L, A) ∈ subgroup U from h) n

theorem sum {J : Type*} (s : Finset J) {L : J → Line (pow ι).sp} {A : J → Matrix ι ι ℤ}
    (h : ∀ i ∈ s, FormWith U (L i) (A i)) :
    FormWith U (∑ i ∈ s, L i) (∑ i ∈ s, A i) := by
  have : ∑ i ∈ s, (L i, A i) ∈ subgroup U := (subgroup U).sum_mem h
  rw [← Prod.eta (∑ i ∈ s, (L i, A i)),Prod.fst_sum,Prod.snd_sum] at this
  exact this

theorem theta_row (v : ι → ℤ) :
    FormWith U (θ (Map.row v)) (Matrix.vecMulVec v v) := by
  simpa using (DegWith.theta (U := U)).row v

theorem theta_affine_row {s} (hs : s ∈ U) (v : ι → ℤ) :
    FormWith U (θ (Map.const s + Map.row v)) (Matrix.vecMulVec v v) := by
  simpa using DegWith.theta.affine_row hs v

omit [Curve.CubeAPI] in
theorem pull_repr (h : FormWith U L A) :
    ∃ t : (pow ι).K, (∀ i, t i ∈ U) ∧ ∀ {Y : Shape} (x : Map Y (pow ι)),
      cl (L.pull x.hom) = cl (mat A x) + cl (pair x (.const t)) := by
  obtain ⟨t,ht,p⟩ := h.repr
  refine ⟨t,ht,?_⟩
  intro Y x
  rw [← Pic.pull_cl, p, Pic.pull_cl, Line.add_pull,
    mat_pull, pair_pull, Map.id_comp, Map.const_comp, map_add]

theorem polar (h : FormWith U L A) (x y : Map X (pow ι)) :
    cl (L.pull (x + y).hom) =
      cl (L.pull x.hom) + cl (L.pull y.hom) + cl (pair x ((Map.lin A).comp y)) := by
  obtain ⟨t,_,p⟩ := h.pull_repr
  rw [p,p,p,cl_mat_polar h.symm,cl_pair_add_left,
    add_right_comm,add_add_add_comm (cl (mat A x))]

theorem shift (h : FormWith U L A) (s : (pow ι).K) (x : Map X (pow ι)) :
    cl (L.pull (Map.const s + x).hom) =
      cl (L.pull x.hom) + cl (pair x (.const (Map.lin A s))) := by
  rw [add_comm,h.polar,h.rigid.pull_const,map_zero,add_zero,Map.comp_const]

theorem translate (h : FormWith U L A) {s : (pow ι).K} (hs : ∀ i, s i ∈ U) :
    FormWith U (L.pull (Map.const s + Map.id).hom) A := by
  have H := h.add (poincare (Map.lin_mem A hs))
  rw [add_zero] at H
  apply H.of_cl (h.rigid.pull _)
  rw [h.shift,Map.id_hom,Line.pull_id,map_add]

theorem lin (h : FormWith U L A) (B : Matrix ι κ ℤ) :
    FormWith U (L.pull (Map.lin B).hom) (Bᵀ * A * B) := by
  obtain ⟨t,ht,p⟩ := h.pull_repr
  refine ⟨h.rigid.pull _, symm_lin h.symm B, Map.lin Bᵀ t, Map.lin_mem _ ht, ?_⟩
  rw [p,map_add,← cl_mat_lin h.symm,← Map.comp_const,
    cl_pair_lin_right,Matrix.transpose_transpose,Map.comp_id]

theorem affine (h : FormWith U L A) {s : (pow ι).K} (hs : ∀ i, s i ∈ U) (B : Matrix ι κ ℤ) :
    FormWith U (L.pull (Map.const s + Map.lin B).hom) (Bᵀ * A * B) := by
  have H := (h.translate hs).lin B
  rw [← Line.pull_comp,← Map.comp_hom,Map.add_comp,Map.const_comp,Map.id_comp] at H
  exact H

theorem mul_z (h : FormWith U L A) (n : ℤ) :
    FormWith U (L.pull (n • Map.id).hom) (n^2 • A) := by
  classical
  have H := h.lin (n • (1 : Matrix ι ι ℤ))
  rw [Map.lin_zsmul_one,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    ← mul_smul, ← sq] at H
  exact H

theorem mul_n (h : FormWith U L A) (n : ℕ) :
    FormWith U (L.pull (n • Map.id).hom) (n^2 • A) := by
  have H := h.mul_z n
  rw [← Nat.cast_pow,natCast_zsmul,natCast_zsmul] at H
  exact H

theorem ray (h : FormWith U L A) (v : ι → ℤ) :
    DegWith U (L.pull (Map.ray v).hom) (v ⬝ᵥ A *ᵥ v) := by
  obtain ⟨t,ht,p⟩ := h.pull_repr
  refine ⟨h.rigid.pull _, Map.row v t, Map.row_mem v ht, ?_⟩
  rw [p,map_add,map_zsmul,← cl_mat_ray h.symm,← Map.comp_const,
    ← cl_pair_ray_left,Map.comp_id]

theorem col (h : FormWith U L A) {s : (pow ι).K} (hs : ∀ i, s i ∈ U) (v : ι → ℤ) :
    DegWith U (L.pull (Map.col s v).hom) (v ⬝ᵥ A *ᵥ v) := by
  have H := (h.translate hs).ray v
  rw [← Line.pull_comp,← Map.comp_hom,Map.add_comp,Map.const_comp,Map.id_comp] at H
  rw [Map.col_eq]
  exact H

end FormWith

/-! More instances: the Poincaré pairing of two affine maps. -/

theorem cl_P_affine (s t : M.K) (x y : Map X M) :
    cl (P (Map.const s + x) (Map.const t + y)) =
    cl (P x y) + cl (P x (.const t)) + cl (P y (.const s)) := by
  rw [cl_P_add_left,cl_P_add_right,cl_P_add_right,P_const,map_zero,zero_add,
    P_comm,add_comm,add_comm (cl (P x _)) (cl (P x _))]

theorem cl_pair_affine (s t : (pow ι).K) (x y : Map X (pow ι)) :
    cl (pair (Map.const s + x) (Map.const t + y)) =
    cl (pair x y) + cl (pair x (.const t)) + cl (pair y (.const s)) := by
  rw [cl_pair_add_left,cl_pair_add_right,cl_pair_add_right,pair_const,map_zero,zero_add,
    pair_comm,add_comm,add_comm (cl (pair x _)) (cl (pair x _))]

theorem cl_P_scalar (s t : M.K) (m n : ℤ) (x : Map X M) :
    cl (P (Map.const s + m • x) (Map.const t + n • x)) =
    (2*m*n) • cl (θ x) + cl (P x (.const (m • t + n • s))) := by
  rw [cl_P_affine,Map.const_add,cl_P_add_right,Map.const_zsmul,Map.const_zsmul]
  rw [cl_P_zsmul_left]
  simp only [cl_P_zsmul_left,cl_P_zsmul_right]
  rw [cl_P_self,← mul_smul,two_mul,add_mul,add_smul,smul_add,add_assoc]

theorem cl_pair_col (s t : (pow ι).K) (v w : ι → ℤ) :
    cl (pair (Map.col s v) (Map.col t w)) =
    (2 * (v ⬝ᵥ w)) • cl (θ .id) +
      cl (P .id (.const (Map.row v t + Map.row w s))) := by
  rw [Map.col_eq,Map.col_eq,cl_pair_affine,Map.const_add,cl_P_add_right,← add_assoc]
  have e (v : ι → ℤ) (z : Map M (pow ι)) :
      cl (pair (Map.ray v) z) = cl (P .id ((Map.row v).comp z)) :=
    cl_pair_ray_left v Map.id z
  rw [e,e,e,Map.comp_const,Map.comp_const, Map.row_ray, cl_P_zsmul_right,
    cl_P_self, smul_add, two_mul, add_smul]

theorem DegWith.P_affine {s t : M.K} (hs : s ∈ U) (ht : t ∈ U) (m n : ℤ) :
    DegWith U (P (Map.const s + m • Map.id) (Map.const t + n • Map.id)) (2*m*n) :=
  ⟨rigid_P _ _, _, U.add_mem (U.zsmul_mem ht m) (U.zsmul_mem hs n),
    by rw [cl_P_scalar,map_add,map_zsmul]⟩

theorem DegWith.pair_col {s t : (pow ι).K} (hs : ∀ i, s i ∈ U)
    (ht : ∀ i, t i ∈ U) (v w : ι → ℤ) :
    DegWith U (pair (Map.col s v) (Map.col t w)) (2 * (v ⬝ᵥ w)) :=
  ⟨rigid_pair _ _, _, U.add_mem (Map.row_mem v ht) (Map.row_mem w hs),
    by rw [cl_pair_col,map_add,map_zsmul]⟩

theorem cl_P_affine_const (s t : M.K) (m : ℤ) (x : Map X M) :
    cl (P (Map.const s + m • x) (.const t)) =
    cl (P x (.const (m • t))) := by
  rw [cl_P_add_left,P_const,map_zero,zero_add,cl_P_zsmul_left,
    Map.const_zsmul,cl_P_zsmul_right]

theorem cl_pair_col_const (s t : (pow ι).K) (v : ι → ℤ) :
    cl (pair (Map.col s v) (.const t)) = cl (P .id (.const (Map.row v t))) := by
  rw [Map.col_eq,cl_pair_add_left,pair_const,map_zero,zero_add,
    ← Map.comp_const,← cl_pair_ray_left, Map.comp_id]

theorem DegWith.P_affine_const (s : M.K) {t} (ht : t ∈ U) (m : ℤ) :
    DegWith U (P (Map.const s + m • Map.id) (.const t)) 0 :=
  (poincare (U.zsmul_mem ht m)).of_cl (rigid_P _ _) (cl_P_affine_const ..)

theorem DegWith.pair_col_const (s : (pow ι).K) {t : (pow ι).K}
    (ht : ∀ i, t i ∈ U) (v : ι → ℤ) :
    DegWith U (pair (Map.col s v) (.const t)) 0 :=
  (poincare (Map.row_mem v ht)).of_cl (rigid_pair _ _) (cl_pair_col_const ..)

theorem cl_P_rows (s t : M.K) (v w : ι → ℤ) :
    cl (P (Map.const s + Map.row v) (Map.const t + Map.row w)) =
    cl (mat (Matrix.vecMulVec v w + Matrix.vecMulVec w v) .id) +
      cl (pair .id (.const (Map.ray v t + Map.ray w s))) := by
  rw [cl_P_affine,Map.const_add,cl_pair_add_right,← add_assoc,
    ← Matrix.transpose_vecMulVec v w,← cl_pair_mat,← Map.ray_row,Map.comp_id,
    ← Map.comp_const,← Map.comp_const]
  simp only [cl_pair_ray_right,Map.comp_id]

theorem FormWith.P_rows {s t : M.K} (hs : s ∈ U) (ht : t ∈ U) (v w : ι → ℤ) :
    FormWith U (P (Map.const s + Map.row v) (Map.const t + Map.row w))
      (Matrix.vecMulVec v w + Matrix.vecMulVec w v) := by
  refine ⟨rigid_P _ _, ?_, Map.ray v t + Map.ray w s,
    fun i => U.add_mem (Map.ray_mem v ht i) (Map.ray_mem w hs i),
    by rw [cl_P_rows,map_add]⟩
  rw [← Matrix.transpose_vecMulVec v w]
  exact Matrix.isSymm_add_transpose_self _

theorem cl_P_row_const (s t : M.K) (v : ι → ℤ) :
    cl (P (Map.const s + Map.row v) (.const t)) =
    cl (pair .id (.const (Map.ray v t))) := by
  rw [cl_P_add_left,P_const,map_zero,zero_add,← Map.comp_const,
    cl_pair_ray_right,Map.comp_id]

theorem FormWith.P_row_const (s : M.K) {t} (ht : t ∈ U) (v : ι → ℤ) :
    FormWith U (P (Map.const s + Map.row v) (.const t)) 0 :=
  (poincare (Map.ray_mem v ht)).of_cl (rigid_P _ _) (cl_P_row_const ..)

theorem cl_pair_matrices (s t : (pow ι).K) (A B : Matrix ι κ ℤ) :
    cl (pair (Map.const s + Map.lin A) (Map.const t + Map.lin B)) =
    cl (mat (Aᵀ * B + Bᵀ * A) .id) +
      cl (pair .id (.const (Map.lin Aᵀ t + Map.lin Bᵀ s))) := by
  rw [cl_pair_affine,Map.const_add,cl_pair_add_right,← add_assoc,
    show Bᵀ * A = (Aᵀ * B)ᵀ by rw [Matrix.transpose_mul,Matrix.transpose_transpose],
    ← cl_pair_mat,Map.lin_mul,Map.comp_id,← Map.comp_const,← Map.comp_const]
  simp only [cl_pair_lin_right, Matrix.transpose_transpose,Map.comp_id]

theorem FormWith.pair_matrices {s t : (pow ι).K} (hs : ∀ i, s i ∈ U) (ht : ∀ i, t i ∈ U)
    (A B : Matrix ι κ ℤ) :
    FormWith U (pair (Map.const s + Map.lin A) (Map.const t + Map.lin B))
      (Aᵀ * B + Bᵀ * A) := by
  refine ⟨rigid_pair _ _, ?_, Map.lin Aᵀ t + Map.lin Bᵀ s,
    fun i => U.add_mem (Map.lin_mem _ ht i) (Map.lin_mem _ hs i),
    by rw [cl_pair_matrices,map_add]⟩
  rw [show Bᵀ * A = (Aᵀ * B)ᵀ by rw [Matrix.transpose_mul,Matrix.transpose_transpose]]
  exact Matrix.isSymm_add_transpose_self _

theorem cl_pair_matrix_const (s t : (pow ι).K) (A : Matrix ι κ ℤ) :
    cl (pair (Map.const s + Map.lin A) (.const t)) =
    cl (pair .id (.const (Map.lin Aᵀ t))) := by
  rw [cl_pair_add_left,pair_const,map_zero,zero_add,← Map.comp_const,
    cl_pair_lin_right,Matrix.transpose_transpose,Map.comp_id]

theorem FormWith.pair_matrix_const (s : (pow ι).K) {t : (pow ι).K}
    (ht : ∀ i, t i ∈ U) (A : Matrix ι κ ℤ) :
    FormWith U (pair (Map.const s + Map.lin A) (.const t)) 0 :=
  (poincare (Map.lin_mem _ ht)).of_cl (rigid_pair _ _) (cl_pair_matrix_const ..)

end OAI.NumberTheory.BSD.C11.AuxGeom
