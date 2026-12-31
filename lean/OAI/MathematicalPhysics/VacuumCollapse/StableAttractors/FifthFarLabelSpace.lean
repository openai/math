module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCollision
public import Mathlib.Analysis.Normed.Module.TransferInstance

/-! # Ambient vector spaces of label and transmission data -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Label

@[ext]
theorem ext (L M : Label) (dir : L.dir = M.dir) (freq : L.freq = M.freq)
    (e₁ : L.e₁ = M.e₁) (e₂ : L.e₂ = M.e₂) : L = M := by
  cases L; cases M; congr

def equiv : Label ≃ X 3 × ℝ × X 3 × X 3 where
  toFun L := (L.dir, L.freq, L.e₁, L.e₂)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩

instance : NormedAddCommGroup Label := equiv.normedAddCommGroup
instance : NormedSpace ℝ Label := equiv.addEquiv.normedSpace ℝ

def isometryEquiv : Label ≃ₗᵢ[ℝ] X 3 × ℝ × X 3 × X 3 where
  toLinearEquiv := equiv.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

instance : FiniteDimensional ℝ Label :=
  isometryEquiv.toLinearEquiv.symm.finiteDimensional

lemma norm_eq (L : Label) :
    ‖L‖ = max ‖L.dir‖ (max ‖L.freq‖ (max ‖L.e₁‖ ‖L.e₂‖)) := rfl

@[fun_prop]
lemma continuous_dir : Continuous Label.dir := isometryEquiv.continuous.fst
@[fun_prop]
lemma continuous_freq : Continuous Label.freq := isometryEquiv.continuous.snd.fst
@[fun_prop]
lemma continuous_e₁ : Continuous Label.e₁ := isometryEquiv.continuous.snd.snd.fst
@[fun_prop]
lemma continuous_e₂ : Continuous Label.e₂ := isometryEquiv.continuous.snd.snd.snd

@[fun_prop]
lemma continuous_mk {α : Type*} [TopologicalSpace α]
    {d e f : α → X 3} {k : α → ℝ} (hd : Continuous d) (hk : Continuous k)
    (he : Continuous e) (hf : Continuous f) :
    Continuous fun x => Label.mk (d x) (k x) (e x) (f x) :=
  isometryEquiv.symm.continuous.comp (hd.prodMk (hk.prodMk (he.prodMk hf)))

@[simp] lemma dir_zero : (0 : Label).dir = 0 := rfl
@[simp] lemma dir_add (x y : Label) : (x + y).dir = x.dir + y.dir := rfl
@[simp] lemma dir_sub (x y : Label) : (x - y).dir = x.dir - y.dir := rfl
@[simp] lemma dir_neg (x : Label) : (-x).dir = -x.dir := rfl
@[simp] lemma dir_smul (c : ℝ) (x : Label) : (c • x).dir = c • x.dir := rfl
@[simp] lemma freq_zero : (0 : Label).freq = 0 := rfl
@[simp] lemma freq_add (x y : Label) : (x + y).freq = x.freq + y.freq := rfl
@[simp] lemma freq_sub (x y : Label) : (x - y).freq = x.freq - y.freq := rfl
@[simp] lemma freq_neg (x : Label) : (-x).freq = -x.freq := rfl
@[simp] lemma freq_smul (c : ℝ) (x : Label) : (c • x).freq = c • x.freq := rfl
@[simp] lemma e₁_zero : (0 : Label).e₁ = 0 := rfl
@[simp] lemma e₁_add (x y : Label) : (x + y).e₁ = x.e₁ + y.e₁ := rfl
@[simp] lemma e₁_sub (x y : Label) : (x - y).e₁ = x.e₁ - y.e₁ := rfl
@[simp] lemma e₁_neg (x : Label) : (-x).e₁ = -x.e₁ := rfl
@[simp] lemma e₁_smul (c : ℝ) (x : Label) : (c • x).e₁ = c • x.e₁ := rfl
@[simp] lemma e₂_zero : (0 : Label).e₂ = 0 := rfl
@[simp] lemma e₂_add (x y : Label) : (x + y).e₂ = x.e₂ + y.e₂ := rfl
@[simp] lemma e₂_sub (x y : Label) : (x - y).e₂ = x.e₂ - y.e₂ := rfl
@[simp] lemma e₂_neg (x : Label) : (-x).e₂ = -x.e₂ := rfl
@[simp] lemma e₂_smul (c : ℝ) (x : Label) : (c • x).e₂ = c • x.e₂ := rfl

end Label

namespace Tx

@[ext]
theorem ext (L M : Tx) (A : L.A = M.A) (d : L.d = M.d) (R : L.R = M.R) : L = M := by
  cases L; cases M; congr

def equiv : Tx ≃ Mat 3 × X 3 × Mat 2 where
  toFun L := (L.A, L.d, L.R)
  invFun z := ⟨z.1, z.2.1, z.2.2⟩

instance : NormedAddCommGroup Tx := equiv.normedAddCommGroup
instance : NormedSpace ℝ Tx := equiv.addEquiv.normedSpace ℝ

def isometryEquiv : Tx ≃ₗᵢ[ℝ] Mat 3 × X 3 × Mat 2 where
  toLinearEquiv := equiv.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

instance : FiniteDimensional ℝ Tx :=
  isometryEquiv.toLinearEquiv.symm.finiteDimensional

lemma norm_eq (L : Tx) : ‖L‖ = max ‖L.A‖ (max ‖L.d‖ ‖L.R‖) := rfl

@[fun_prop]
lemma continuous_A : Continuous Tx.A := isometryEquiv.continuous.fst
@[fun_prop]
lemma continuous_d : Continuous Tx.d := isometryEquiv.continuous.snd.fst
@[fun_prop]
lemma continuous_R : Continuous Tx.R := isometryEquiv.continuous.snd.snd

@[fun_prop]
lemma continuous_mk {α : Type*} [TopologicalSpace α]
    {A : α → Mat 3} {d : α → X 3} {R : α → Mat 2}
    (hA : Continuous A) (hd : Continuous d) (hR : Continuous R) :
    Continuous fun x => Tx.mk (A x) (d x) (R x) :=
  isometryEquiv.symm.continuous.comp (hA.prodMk (hd.prodMk hR))

@[simp] lemma A_zero : (0 : Tx).A = 0 := rfl
@[simp] lemma A_add (x y : Tx) : (x + y).A = x.A + y.A := rfl
@[simp] lemma A_sub (x y : Tx) : (x - y).A = x.A - y.A := rfl
@[simp] lemma A_neg (x : Tx) : (-x).A = -x.A := rfl
@[simp] lemma A_smul (c : ℝ) (x : Tx) : (c • x).A = c • x.A := rfl
@[simp] lemma d_zero : (0 : Tx).d = 0 := rfl
@[simp] lemma d_add (x y : Tx) : (x + y).d = x.d + y.d := rfl
@[simp] lemma d_sub (x y : Tx) : (x - y).d = x.d - y.d := rfl
@[simp] lemma d_neg (x : Tx) : (-x).d = -x.d := rfl
@[simp] lemma d_smul (c : ℝ) (x : Tx) : (c • x).d = c • x.d := rfl
@[simp] lemma R_zero : (0 : Tx).R = 0 := rfl
@[simp] lemma R_add (x y : Tx) : (x + y).R = x.R + y.R := rfl
@[simp] lemma R_sub (x y : Tx) : (x - y).R = x.R - y.R := rfl
@[simp] lemma R_neg (x : Tx) : (-x).R = -x.R := rfl
@[simp] lemma R_smul (c : ℝ) (x : Tx) : (c • x).R = c • x.R := rfl

end Tx

namespace Collision

variable {n : ℕ}

def equiv : Collision n ≃ (Fin n → Label) × Label where
  toFun L := (L.leaf, L.out)
  invFun z := ⟨z.1, z.2⟩

instance : NormedAddCommGroup (Collision n) := equiv.normedAddCommGroup
instance : NormedSpace ℝ (Collision n) := equiv.addEquiv.normedSpace ℝ

def isometryEquiv : Collision n ≃ₗᵢ[ℝ] (Fin n → Label) × Label where
  toLinearEquiv := equiv.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

instance : FiniteDimensional ℝ (Collision n) :=
  isometryEquiv.toLinearEquiv.symm.finiteDimensional

lemma norm_eq (L : Collision n) : ‖L‖ = max ‖L.leaf‖ ‖L.out‖ := rfl

@[fun_prop]
lemma continuous_leaf : Continuous (@Collision.leaf n) := isometryEquiv.continuous.fst
@[fun_prop]
lemma continuous_out : Continuous (@Collision.out n) := isometryEquiv.continuous.snd

@[fun_prop]
lemma continuous_mk {α : Type*} [TopologicalSpace α]
    {L : α → Fin n → Label} {o : α → Label}
    (hL : Continuous L) (ho : Continuous o) :
    Continuous fun x => Collision.mk (L x) (o x) :=
  isometryEquiv.symm.continuous.comp (hL.prodMk ho)

@[simp] lemma leaf_zero : (0 : Collision n).leaf = 0 := rfl
@[simp] lemma leaf_add (x y : Collision n) : (x + y).leaf = x.leaf + y.leaf := rfl
@[simp] lemma leaf_sub (x y : Collision n) : (x - y).leaf = x.leaf - y.leaf := rfl
@[simp] lemma leaf_neg (x : Collision n) : (-x).leaf = -x.leaf := rfl
@[simp] lemma leaf_smul (c : ℝ) (x : Collision n) : (c • x).leaf = c • x.leaf := rfl
@[simp] lemma out_zero : (0 : Collision n).out = 0 := rfl
@[simp] lemma out_add (x y : Collision n) : (x + y).out = x.out + y.out := rfl
@[simp] lemma out_sub (x y : Collision n) : (x - y).out = x.out - y.out := rfl
@[simp] lemma out_neg (x : Collision n) : (-x).out = -x.out := rfl
@[simp] lemma out_smul (c : ℝ) (x : Collision n) : (c • x).out = c • x.out := rfl

end Collision

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
