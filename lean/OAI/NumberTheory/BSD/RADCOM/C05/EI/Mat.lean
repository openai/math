module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy

structure Blocks where
  idx : Type
  [instFinite : Fintype idx]
  [instDec : DecidableEq idx]
  [instNonempty : Nonempty idx]
  κ : idx → ℝ
  pos : ∀ i, 0 < κ i
  le : ∀ i, κ i ≤ 1

attribute [instance] Blocks.instFinite Blocks.instDec Blocks.instNonempty

instance : CoeSort Blocks Type := ⟨Blocks.idx⟩

structure Dims (B : Blocks) where
  dim : B → Type
  [instFinite : ∀ i, Fintype (dim i)]
  [instDec : ∀ i, DecidableEq (dim i)]

attribute [instance] Dims.instFinite Dims.instDec

variable {B : Blocks}

instance : CoeFun (Dims B) (fun _ => B → Type) := ⟨Dims.dim⟩

structure Form (v : Dims B) where
  block : (i : B) → SymMat (v i)

variable {v : Dims B}

instance : CoeFun (Form v) (fun _ => (i : B) → SymMat (v i)) := ⟨Form.block⟩

namespace Form

theorem block_injective : Function.Injective (block (v := v)) := by
  rintro ⟨_⟩ ⟨_⟩ rfl; rfl

@[ext] theorem ext {A C : Form v} (h : ∀ i, A i = C i) : A = C :=
  block_injective (funext h)

@[simp] theorem mk_apply (f : (i : B) → SymMat (v i)) (i : B) : mk f i = f i := rfl

instance : Zero (Form v) := ⟨⟨0⟩⟩
instance : One (Form v) := ⟨⟨1⟩⟩
instance : Add (Form v) := ⟨fun A C => ⟨A.block + C.block⟩⟩
instance : Sub (Form v) := ⟨fun A C => ⟨A.block - C.block⟩⟩
instance : Neg (Form v) := ⟨fun A => ⟨-A.block⟩⟩
instance : SMul ℕ (Form v) := ⟨fun c A => ⟨c • A.block⟩⟩
instance : SMul ℤ (Form v) := ⟨fun c A => ⟨c • A.block⟩⟩
instance : SMul ℝ (Form v) := ⟨fun c A => ⟨c • A.block⟩⟩

@[simp] theorem zero_apply (i : B) : (0 : Form v) i = 0 := rfl
@[simp] theorem one_apply (i : B) : (1 : Form v) i = 1 := rfl
@[simp] theorem add_apply (A C : Form v) (i : B) : (A + C) i = A i + C i := rfl
@[simp] theorem sub_apply (A C : Form v) (i : B) : (A - C) i = A i - C i := rfl
@[simp] theorem neg_apply (A : Form v) (i : B) : (-A) i = -(A i) := rfl
@[simp] theorem smul_apply (c : ℝ) (A : Form v) (i : B) : (c • A) i = c • A i := rfl

instance : AddCommGroup (Form v) := fast_instance%
  block_injective.addCommGroup block rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Form v) := fast_instance%
  Function.Injective.module ℝ ⟨⟨block, rfl⟩, fun _ _ => rfl⟩ block_injective (fun _ _ => rfl)

def blocksEquiv (v : Dims B) : Form v ≃ₗ[ℝ] ((i : B) → SymMat (v i)) where
  toFun := block
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def proj (v : Dims B) (i : B) : Form v →ₗ[ℝ] SymMat (v i) where
  toFun A := A i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem proj_apply (A : Form v) (i : B) : proj v i A = A i := rfl

@[simp] theorem sum_apply {α : Type*} (s : Finset α) (f : α → Form v) (i : B) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (proj v i) _ _

instance : NormedAddCommGroup (Form v) := fast_instance%
  NormedAddCommGroup.induced _ _ (blocksEquiv v) block_injective

instance : NormedSpace ℝ (Form v) := fast_instance%
  NormedSpace.induced ℝ _ _ (blocksEquiv v)

instance : FiniteDimensional ℝ (Form v) :=
  .of_injective (blocksEquiv v).toLinearMap block_injective

theorem norm_apply_le (A : Form v) (i : B) : ‖A i‖ ≤ ‖A‖ := norm_le_pi_norm A.block i

instance : PartialOrder (Form v) := .lift block block_injective

theorem le_iff {A C : Form v} : A ≤ C ↔ ∀ i, A i ≤ C i := .rfl
theorem nonneg_iff {A : Form v} : 0 ≤ A ↔ ∀ i, 0 ≤ A i := .rfl

instance : IsOrderedAddMonoid (Form v) where
  add_le_add_left _ _ h P i := add_le_add_left (le_iff.mp h i) (P i)

instance : IsOrderedModule ℝ (Form v) :=
  .of_smul_nonneg fun _ hc _ hA i => smul_nonneg hc (nonneg_iff.mp hA i)

instance : OrderClosedTopology (Form v) where
  isClosed_le' := by
    simp only [le_iff, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      ((proj v i).continuous_of_finiteDimensional.comp continuous_fst)
      ((proj v i).continuous_of_finiteDimensional.comp continuous_snd)

def PD (A : Form v) : Prop := ∀ i, (A i).PD

theorem pd_one : (1 : Form v).PD := fun _ => SymMat.pd_one
theorem PD.nonneg {A : Form v} (h : A.PD) : 0 ≤ A := nonneg_iff.mpr fun i => (h i).nonneg

theorem PD.mono {A C : Form v} (h : A.PD) (h' : A ≤ C) : C.PD :=
  fun i => (h i).mono (le_iff.mp h' i)

instance : ZeroLEOneClass (Form v) := ⟨pd_one.nonneg⟩

def dot : Form v →ₗ[ℝ] Form v →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A C => ∑ i, (A i).dot (C i))
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib]) (by intros; simp [Finset.mul_sum])

theorem dot_eq (A C : Form v) : A.dot C = ∑ i, (A i).dot (C i) := rfl

theorem dot_comm (A C : Form v) : A.dot C = C.dot A :=
  Finset.sum_congr rfl fun _ _ => SymMat.dot_comm _ _

def ev (i : B) : Form v →ₗ[ℝ] (v i → ℝ) →ₗ[ℝ] (v i → ℝ) →ₗ[ℝ] ℝ :=
  SymMat.ev.comp (proj v i)

theorem ev_eq (A : Form v) (i : B) : A.ev i = (A i).ev := rfl

theorem ev_comm (A : Form v) (i : B) (x y : v i → ℝ) : A.ev i x y = A.ev i y x :=
  (A i).ev_comm x y

theorem ext_ev {A C : Form v} (h : ∀ i x, A.ev i x x = C.ev i x x) : A = C :=
  ext fun i => SymMat.ext_ev (h i)

theorem nonneg_iff_ev {A : Form v} : 0 ≤ A ↔ ∀ i x, 0 ≤ A.ev i x x :=
  nonneg_iff.trans (forall_congr' fun _ => SymMat.nonneg_iff)

def single (v : Dims B) (i : B) : SymMat (v i) →ₗ[ℝ] Form v :=
  (blocksEquiv v).symm.toLinearMap.comp (LinearMap.single ℝ (fun j => SymMat (v j)) i)

@[simp] theorem single_same (i : B) (A : SymMat (v i)) : single v i A i = A :=
  Pi.single_eq_same (M := fun j => SymMat (v j)) i A

@[simp] theorem single_of_ne {i j : B} (h : j ≠ i) (A : SymMat (v i)) :
    single v i A j = 0 := Pi.single_eq_of_ne (M := fun j => SymMat (v j)) h A

theorem single_dot (i : B) (A : SymMat (v i)) (C : Form v) :
    (single v i A).dot C = A.dot (C i) := by
  rw [dot_eq, Finset.sum_eq_single i, single_same]
  · intro j _ h
    rw [single_of_ne h, map_zero, LinearMap.zero_apply]
  · simp

def xy (v : Dims B) (i : B) : (v i → ℝ) →ₗ[ℝ] (v i → ℝ) →ₗ[ℝ] Form v :=
  SymMat.xy.compr₂ (single v i)

def sq (v : Dims B) (i : B) (x : v i → ℝ) : Form v := xy v i x x

@[simp] theorem xy_self (i : B) (x : v i → ℝ) : xy v i x x = sq v i x := rfl

theorem xy_eq (i : B) (x y : v i → ℝ) :
    xy v i x y = single v i (SymMat.xy x y) := rfl

theorem sq_eq (i : B) (x : v i → ℝ) :
    sq v i x = single v i (SymMat.sq x) := rfl

theorem xy_comm (i : B) (x y : v i → ℝ) : xy v i x y = xy v i y x := by
  rw [xy_eq, xy_eq, SymMat.xy_comm]

theorem xy_dot (i : B) (x y : v i → ℝ) (A : Form v) :
    (xy v i x y).dot A = A.ev i x y := by
  rw [xy_eq, single_dot, SymMat.xy_dot, ev_eq]

theorem dot_xy (A : Form v) (i : B) (x y : v i → ℝ) :
    A.dot (xy v i x y) = A.ev i x y := by rw [dot_comm, xy_dot]

theorem sq_dot (i : B) (x : v i → ℝ) (A : Form v) :
    (sq v i x).dot A = A.ev i x x := xy_dot _ _ _ _

theorem dot_sq (A : Form v) (i : B) (x : v i → ℝ) :
    A.dot (sq v i x) = A.ev i x x := dot_xy _ _ _ _

theorem sq_nonneg (i : B) (x : v i → ℝ) : 0 ≤ sq v i x := by
  rw [sq_eq, nonneg_iff]
  intro j
  by_cases h : j = i
  · subst j; rw [single_same]; exact SymMat.sq_nonneg x
  · rw [single_of_ne h]

end Form

/-- A block and vector, testing a diagonal entry in some basis (vector may be zero). -/
structure Probe (v : Dims B) where
  idx : B
  vec : v idx → ℝ

instance : Nonempty (Probe v) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty B)
  exact ⟨⟨i, 0⟩⟩

namespace Probe

instance : SMul ℝ (Probe v) := ⟨fun c p => ⟨p.idx, c • p.vec⟩⟩

def sq (p : Probe v) : Form v := Form.sq v p.idx p.vec

def xy (p q : Probe v) : Form v :=
  if h : p.idx = q.idx then Form.xy v p.idx p.vec (h.symm ▸ q.vec) else 0

def k (p q : Probe v) : ℝ := if p.idx = q.idx then B.κ p.idx else 0

@[simp] theorem mk_sq (i : B) (x : v i → ℝ) :
    (mk i x).sq = Form.sq v i x := rfl
@[simp] theorem mk_xy (i : B) (x y : v i → ℝ) :
    (mk i x).xy (mk i y) = Form.xy v i x y := by simp [xy]
@[simp] theorem mk_k (i : B) (x y : v i → ℝ) :
    (mk i x).k (mk i y) = B.κ i := by simp [k]

theorem sq_nonneg (p : Probe v) : 0 ≤ p.sq := Form.sq_nonneg p.idx p.vec

end Probe

abbrev Euler (v : Dims B) := Form v →L[ℝ] Form v →L[ℝ] ℝ

def Euler.IsSymm (e : Euler v) : Prop := ∀ X Y, e X Y = e Y X

@[ext]
structure Subst (v w : Dims B) where
  mat : (i : B) → Matrix (v i) (w i) ℝ

namespace Subst

variable {w u : Dims B}
open scoped Matrix

def id (v : Dims B) : Subst v v := ⟨fun _ => 1⟩
def comp (S : Subst v w) (T : Subst w u) : Subst v u := ⟨fun i => S.mat i * T.mat i⟩

variable (S : Subst v w)

def vec (i : B) : (w i → ℝ) →ₗ[ℝ] v i → ℝ := (S.mat i).mulVecLin

def probe (p : Probe w) : Probe v := ⟨p.idx, S.vec p.idx p.vec⟩

def transpose : Subst w v := ⟨fun i => (S.mat i)ᵀ⟩

def pull : Form v →ₗ[ℝ] Form w where
  toFun A := ⟨fun i => SymMat.pull (S.mat i) (A i)⟩
  map_add' A C := Form.ext fun i => map_add (SymMat.pull (S.mat i)) (A i) (C i)
  map_smul' c A := Form.ext fun i => map_smul (SymMat.pull (S.mat i)) c (A i)

def push : Form w →ₗ[ℝ] Form v := S.transpose.pull

theorem dot_pull (X : Form w) (A : Form v) :
    X.dot (S.pull A) = (S.push X).dot A :=
  Finset.sum_congr rfl fun i _ => SymMat.dot_pull (X i) (S.mat i) (A i)

def euler : Euler v →ₗ[ℝ] Euler w := by
  let P := S.push.toContinuousLinearMap
  exact {
    toFun := fun e => ContinuousLinearMap.bilinearComp e P P
    map_add' e e' := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
    map_smul' c e := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  }

theorem euler_apply (e : Euler v) (X Y : Form w) :
    S.euler e X Y = e (S.push X) (S.push Y) := rfl

end Subst
end OAI.NumberTheory.BSD.RADCOM.Energy
