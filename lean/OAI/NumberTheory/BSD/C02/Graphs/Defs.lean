module

public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import OAI.NumberTheory.HeckeWeil.G.Stage
public import OAI.NumberTheory.HeckeWeil.AR.Present

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02
open Lit Filter
open HeckeWeil AR G
open scoped Topology Kronecker RankCircuits

namespace Graphs
variable {F : NF} {D : ℕ+} {i j k : ℕ}

/-- Coordinate tuple. -/
abbrev Idx (j : ℕ) (D : ℕ+) := Fin j → Fin (K D)

@[simp] theorem card_idx (j D) : Fintype.card (Idx j D) = K D ^ j := by simp [Idx]

theorem idx_nonempty (j D) : Nonempty (Idx j D) := ⟨fun _ => ⟨0, K_pos _⟩⟩

/-- Concatenation of tuples. -/
def append (e : i + j = k) (D : ℕ+) : Idx i D × Idx j D ≃ Idx k D where
  toFun a := Fin.append a.1 a.2 ∘ Fin.cast e.symm
  invFun a := (fun x => a (Fin.cast e (Fin.castAdd j x)),
               fun x => a (Fin.cast e (Fin.natAdd i x)))
  left_inv := by subst k; rintro ⟨_,_⟩; simp
  right_inv := by subst k; intro x; exact Fin.append_castAdd_natAdd

lemma append_unit_left (a : Idx 0 D) (b : Idx j D) :
    append (Nat.zero_add _) D (a, b) = b := by
  show Fin.append a b ∘ _ = _
  rw [Fin.append_left_nil a b rfl]
  rfl

lemma append_unit_right (a : Idx i D) (b : Idx 0 D) :
    append (Nat.add_zero _) D (a, b) = a := by
  show Fin.append a b ∘ _ = _
  rw [Fin.append_right_nil a b rfl]
  rfl

lemma append_assoc {ij jk ijk : ℕ}
    (e₁ : i + j = ij) (e₂ : ij + k = ijk)
    (e₃ : j + k = jk) (e₄ : i + jk = ijk)
    (a : Idx i D) (b : Idx j D) (c : Idx k D) :
    append e₂ D (append e₁ D (a, b), c) =
      append e₄ D (a, append e₃ D (b, c)) := by
  subst ij
  subst jk
  subst_vars
  -- both sides as concatenation cast from left/right associations
  simp only [append, Equiv.coe_fn_mk]
  rw [Fin.append_cast_left, Fin.append_cast_right, Fin.append_assoc]
  rfl

def swap (e : i + j = k) (e' : j + i = k) (D : ℕ+) : Equiv.Perm (Idx k D) :=
  (append e D).symm.trans ((Equiv.prodComm ..).trans (append e' D))

/-- Finite archimedean rate test. -/
def Growth (m : ∀ D, Matrix (Idx j D) (Idx j D) F) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ ε > 0, ∀ᶠ D in dlarge, ∀ (f : F →+* ℂ) a c,
    ‖f (m D a c)‖ ≤ Real.exp ((K D : ℝ) * (b + ε))

/-- Squares for which we require graphs. -/
structure Sq (F : NF) (j : ℕ) where
  val : ∀ D, Matrix (Idx j D) (Idx j D) F
  integral (D a c) : IsIntegral ℤ (val D a c)
  growth : ∃ b, Growth val b

instance : DFunLike (Sq F j) ℕ+ (fun D => Matrix (Idx j D) (Idx j D) F) where
  coe := Sq.val
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

def Sq.rank (M : Sq F j) (D : ℕ+) : ℝ := ((M D).rank : ℝ) / (K D : ℝ) ^ j

/-- Strict depth test for a scalar. -/
def Sq.Deeper (M : Sq F 0) (v : F.Pl) (t : ℝ) : Prop :=
  ∃ s : ℝ, t < s ∧ ∀ᶠ D in dlarge, ∀ a c,
    ‖v.2 (M D a c)‖ ≤ Real.exp (- ((K D : ℝ) * s))

/-- Cylinder in first factor, passive second factor. -/
def IsCyl (e : i + j = k) (M : Sq F i) (N : Sq F k) : Prop :=
  ∀ D, N D = Matrix.reindex (append e D) (append e D) (M D ⊗ₖ (1 : Matrix _ _ F))

/-- Block swap permutation. -/
def IsSwap (e : i + j = k) (e' : j + i = k) (M : Sq F k) : Prop :=
  ∀ D a c, M D a c = if swap e e' D c = a then 1 else 0

variable {T : Frame}

/-- Registers modeling powers of the basic size. -/
structure Regs (T : Frame) where
  reg : ℕ → T
  merge {i j k : ℕ} (e : i + j = k) : reg i ▣ reg j ⟶ᵍ reg k
  unit : T.unit ⟶ᵍ reg 0
  merge_assoc {i j k ij jk ijk : ℕ}
      (e₁ : i + j = ij) (e₂ : ij + k = ijk)
      (e₃ : j + k = jk) (e₄ : i + jk = ijk) :
    merge e₁ ⊠ᵍ T.id _ ≫ᵍ merge e₂ =
      T.assoc _ _ _ ≫ᵍ T.id _ ⊠ᵍ merge e₃ ≫ᵍ merge e₄
  merge_unit (i : ℕ) : T.id _ ⊠ᵍ unit ≫ᵍ merge (Nat.add_zero i) = T.unitor _

def Regs.swapGate (r : Regs T) (e : i + j = k) (e' : j + i = k) :
    r.reg k ⟶ᵍ r.reg k :=
  (r.merge e)⁻¹ᵍ ≫ᵍ T.swap _ _ ≫ᵍ r.merge e'

variable [Copies T]

abbrev pairReg (A : T) := T.copy Slots.two ▣ A

def transposeGate (A : T) : pairReg (pairReg A) ⟶ᵍ pairReg (pairReg A) :=
  (T.assoc _ _ _)⁻¹ᵍ ≫ᵍ T.swap _ _ ⊠ᵍ T.id A ≫ᵍ T.assoc _ _ _

def Regs.cylGate (r : Regs T) (e : i + j = k) :
    pairReg (r.reg i) ▣ r.reg j ⟶ᵍ pairReg (r.reg k) :=
  T.assoc _ _ _ ≫ᵍ T.id _ ⊠ᵍ r.merge e

def sndGate {A : T} (g : A ⟶ᵍ A) : pairReg A ⟶ᵍ pairReg A :=
  T.ctrl .two (fun | false => T.id A | true => g)

/- For each pair M,N we ask for *a* fork: it need not be part of the data
  but keeping it as a field makes transfers convenient. -/
end Graphs

open Graphs

/-- Graphs at scale σ: all data simultaneous, rank probabilities. -/
structure GraphData (F : NF) (C : Set F.Pl) (S : Stage F.wt) (σ : ℝ) where
  U : Ultrafilter ℕ+
  large : (U : Filter ℕ+) ≤ dlarge
  r : Regs S.F
  /-- Graph on two slots: `(x, Mx)`. -/
  graph {j} (M : Sq F j) : S.X (pairReg (r.reg j))
  /-- Fork on two-by-two slots: `((x,Mx), (x,Nx))`. -/
  fork {j} (M N : Sq F j) : S.X (pairReg (pairReg (r.reg j)))
  graph_ind {j} (M : Sq F j) : IsInd (graph M)
  graph_len {j} (M : Sq F j) : len (graph M) = 1 / 2
  graph_h {j} {M : Sq F j} {b} : Growth M b →
    S.h (graph M) ≤ ↑(σ * b / 2)
  graph_inf {j} (M : Sq F j) :
    graph M ⊓ (0 ⊕ᵍ anchor 1) = 0
  rank {j} (M : Sq F j) :
    Tendsto M.rank U (𝓝 (2 * len (graph M ⊔ (anchor 1 ⊕ᵍ 0)) - 1))
  cylinder {i j k} {e : i + j = k} {M : Sq F i} {N : Sq F k} :
    IsCyl e M N → graph N = r.cylGate e ▷ᵍ (graph M ⊗ᵍ 0)
  swap {i j k} {e : i + j = k} {e' : j + i = k} {M : Sq F k} :
    IsSwap e e' M →
      graph M = sndGate (r.swapGate e e') ▷ᵍ shear (anchor 1) 0
  depth {M : Sq F 0} {v} {t} :
    v ∈ C → 0 < t → M.Deeper v t →
      S.R v (dil (σ*t) (graph M)) =
        S.R v (dil (σ*t) (anchor 1 ⊕ᵍ 0))
  fork_ind {j} (M N : Sq F j) : IsInd (fork M N)
  fork_len {j} (M N : Sq F j) : len (fork M N) = 1 / 4
  fork_h {j} {M N : Sq F j} {b} : Growth M b → Growth N b →
    S.h (fork M N) ≤ ↑(σ * b / 4)
  fork_graph {j} (M N : Sq F j) :
    fork M N ≤ graph M ⊕ᵍ graph N
  fork_diag {j} (M N : Sq F j) :
    transposeGate _ ▷ᵍ fork M N ≤ shear (anchor 1) 0 ⊕ᵍ anchor 1
  fork_mul {j} {M N P : Sq F j} :
    (∀ D, N D = P D * M D) →
      transposeGate _ ▷ᵍ fork M N ≤ anchor 1 ⊕ᵍ graph P
  fork_add {j} {M N P : Sq F j} :
    (∀ D, M D + N D = P D + P D) →
      mix .two Slots.boolShear (fork M N) ≤ anchor 1 ⊕ᵍ graph P

/-- Stage carries graphs at every scale. -/
def HasGraphs (F : NF) (C : Set F.Pl) (S : Stage F.wt) : Prop :=
  ∀ σ : ℝ, 0 < σ → Nonempty (GraphData F C S σ)

end OAI.NumberTheory.BSD.C02
