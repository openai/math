module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Rows and vectors over intermediate fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ TensorProduct Module

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {ι : Type}

theorem repr_row (b : Basis ι ℚ V) (x : ℂ ⊗[ℚ] V) (i : ι) :
    (b.baseChange ℂ).repr x i = BC.row (b.coord i) x := by
  induction x with
  | tmul a v => simp [Basis.baseChange_repr_tmul,BC.row_tmul,Rat.smul_def,mul_comm]
  | add _ _ h k => simp [h,k]

theorem row_extQ {x y : ℂ ⊗[ℚ] V} (h : ∀ e, BC.row e x = BC.row e y) : x = y :=
  ((Free.chooseBasis ℚ V).baseChange ℂ).ext_elem (fun _ => by rw [repr_row,repr_row,h])

variable (K : IntermediateField ℚ ℂ)

/-- A vector over K. -/
def Over (x : ℂ ⊗[ℚ] V) : Prop := ∀ e, BC.row e x ∈ K

/-- A row over K. -/
def OverRow (e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ) : Prop := ∀ v, e (emb ℂ v) ∈ K

theorem over_emb (v : V) : Over K (emb ℂ v) := by
  simp [Over]

theorem overRow_row (e : V →ₗ[ℚ] ℚ) : OverRow K (V := V) (BC.row e) :=
  fun v => over_emb K v e

variable {K} {x y : ℂ ⊗[ℚ] V} {e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ}

/-- Apply a K-linear operator to coefficients. -/
def post (a : ℂ →ₗ[K] ℂ) : ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  TensorProduct.map (a.restrictScalars ℚ) LinearMap.id

theorem mul_comm_K (a : ℂ →ₗ[K] ℂ) (z) {w} (hw : w ∈ K) :
    a (z * w) = a z * w := by
  rw [mul_comm,mul_comm _ w]
  exact map_smul a (⟨w,hw⟩ : K) z

theorem OverRow.post_eq (h : OverRow K e) (a : ℂ →ₗ[K] ℂ) (x) :
    e (post a x) = a (e x) := by
  induction x with
  | tmul z v =>
    rw [post,map_tmul]
    simp [tmul_eq_smul_emb,mul_comm_K a _ (h v)]
  | add _ _ h k => simp [h,k]

theorem row_post (a : ℂ →ₗ[K] ℂ) (r : V →ₗ[ℚ] ℚ) (x) :
    BC.row r (post a x) = a (BC.row r x) :=
  (overRow_row K r).post_eq a x

theorem exists_retract (K : IntermediateField ℚ ℂ) :
    ∃ a : ℂ →ₗ[K] ℂ, ∀ z, a z = z ↔ z ∈ K := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Algebra.linearMap K ℂ ∘ₗ p, fun z => ⟨fun h => h ▸ (p z).2, fun h => ?_⟩⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hp ⟨z,h⟩)

theorem post_eq_iff {a : ℂ →ₗ[K] ℂ} (ha : ∀ z, a z = z ↔ z ∈ K) :
    post a x = x ↔ Over K x := by
  constructor
  · intro h r
    rw [←ha, ←row_post,h]
  · intro h
    exact row_extQ (fun r => by rw [row_post,ha]; exact h r)

theorem OverRow.eval (h : OverRow K e) (hx : Over K x) : e x ∈ K := by
  obtain ⟨a,ha⟩ := exists_retract K
  rw [←ha, ←h.post_eq,(post_eq_iff ha).mpr hx]

theorem OverRow.mono (h : OverRow K e) {B} (le : K ≤ B) : OverRow B e :=
  fun v => le (h v)

namespace Over

theorem zero : Over K (V := V) 0 := by intro r; rw [map_zero]; exact K.zero_mem

theorem add (hx : Over K x) (hy : Over K y) : Over K (x + y) := by
  intro r
  rw [map_add]; exact K.add_mem (hx r) (hy r)

theorem sub (hx : Over K x) (hy : Over K y) : Over K (x - y) := by
  intro r
  rw [map_sub]; exact K.sub_mem (hx r) (hy r)

theorem smul (hx : Over K x) {z} (hz : z ∈ K) : Over K (z • x) := by
  intro r
  rw [map_smul]; exact K.mul_mem hz (hx r)

theorem mono (hx : Over K x) {B} (le : K ≤ B) : Over B x :=
  fun r => le (hx r)

theorem map {W : Type} [AddCommGroup W] [Module ℚ W] (hx : Over K x) (f : V →ₗ[ℚ] W) :
    Over K (f.baseChange ℂ x) := by
  intro r; rw [←BC.row_comp]; exact hx _

theorem post_smul (hx : Over K x) (a : ℂ →ₗ[K] ℂ) (z : ℂ) :
    post a (z • x) = a z • x := by
  refine row_extQ (fun r => ?_)
  rw [row_post,map_smul,map_smul (BC.row r)]
  exact mul_comm_K a z (hx r)

end Over

variable [Fintype ι] (b : Basis ι ℂ (ℂ ⊗[ℚ] V)) (hb : ∀ i, Over K (b i))
include hb

theorem repr_post (a : ℂ →ₗ[K] ℂ) (x i) :
    b.repr (post a x) i = a (b.repr x i) := by
  classical
  conv_lhs => rw [←b.sum_repr x]
  simp only [map_sum,(hb _).post_smul]
  simp [Finsupp.single_apply]

theorem Over.repr (hx : Over K x) (i) : b.repr x i ∈ K := by
  obtain ⟨a,ha⟩ := exists_retract K
  rw [←ha, ←repr_post b hb,(post_eq_iff ha).mpr hx]

theorem overRow_repr (i) : OverRow K (b.coord i) :=
  fun x => (over_emb K x).repr b hb i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
