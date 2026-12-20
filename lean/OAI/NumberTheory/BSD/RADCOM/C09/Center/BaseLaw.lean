module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Coeff
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical

variable {ι κ : Type} {a : ℕ}
variable {G : QGroup}

/-- A centering family along a filter: its matrix tends to `D`, and its
forward error (including both orientations on ties in `r`) tends to zero. -/
structure Centering (a : ℕ) {α : Type} (l : Filter α) [Finite ι]
    (r : ι → ℕ) (A : α → Edges ι Packet) (k : α → ι → ℝ) (D : HMat ι) : Prop where
  err : Tendsto (fun n => (A n).err r) l (𝓝 0)
  coeff : Tendsto (fun n => (A n).coeff a (k n)) l (𝓝 D)

namespace Sky

variable (S : Sky G a)

/-- Characterization of the centered value. -/
def IsCenter [Finite ι] (B : Edges ι Packet) (D : HMat ι) (x : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃r A k⦄, Centering a l r A k D →
    Tendsto (fun n => S.v (B + A n) (k n)) l (𝓝 x)

/-- Centered volume in background `B`. -/
def center [Finite ι] (B : Edges ι Packet) (D : HMat ι) : ℝ :=
  Classical.epsilon (S.IsCenter B D)

/-- Centered probe loss. -/
def loss [Finite ι] (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (t : ℝ) : ℝ :=
  t * S.center B D - S.center (B.aug 0) (D.aug x (t/a))

/-- Centered probe loss at infinity; later, derivative. -/
def rate [Finite ι] (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) : ℝ :=
  ⨆ t : Set.Ici (0:ℝ), S.loss B D x t

class BaseLaw (S : Sky G a) : Prop extends Laws S where
  isCenter {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.IsCenter B D (S.center B D)
  continuous_center {ι : Type} [Finite ι] (B : Edges ι Packet) :
    Continuous (S.center B)
  center_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    0 ≤ S.center B D
  center_bound {ι : Type} [Fintype ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ ∏ i, max (widths a D i) 0
  center_le_budget {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ budget (widths a D)
  center_eq_zero {ι : Type} [Finite ι] (B : Edges ι Packet) {D} {i}
      (hi : widths a D i ≤ 0) :
    S.center B D = 0
  center_wdiag {ι : Type} [Finite ι] (B : Edges ι Packet) (k) :
    S.center B (wdiag a k) = S.v B k
  center_wdiag_zero {ι : Type} [Fintype ι] (k : ι → ℝ) :
    S.center 0 (wdiag a k) = ∏ i, max (k i) 0
  center_reindex {ι κ : Type} [Finite ι] [Finite κ] (B : Edges ι Packet)
      (D : HMat ι) (f : κ ≃ ι) :
    S.center (B.submatrix f) (D.select f) = S.center B D
  center_block {ι κ : Type} [Finite ι] [Finite κ]
      (B : Edges ι Packet) (B' : Edges κ Packet) (D D') :
    S.center (B.block B' 0) (HMat.block D 0 D') = S.center B D * S.center B' D'
  center_secant {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : HMat ι) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + wdiag a (atOne i s)) - S.center B D ∈
      Set.Icc 0 (s * S.center (B.erase i) (D.select Subtype.val))
  center_convex {ι : Type} [Finite ι] (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.center B (D + wdiag a (atOne i s)))
  center_scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (D : HMat ι)
      (s : ι → ℝ) (hs : 0 ≤ s) (hsupp : ∀ i, s i ≠ 1 → ∀ j, B i j = 0) :
    S.center B (D.push (HMat.diag s).mat) = (∏ i, s i ^ 2) * S.center B D

export BaseLaw (isCenter continuous_center center_nonneg center_bound center_le_budget
  center_eq_zero center_wdiag center_wdiag_zero center_reindex center_block
  center_secant center_convex center_scale)

end Sky

lemma Centering.vol [Finite ι] {α : Type} {l : Filter α} {r A k} {D : HMat ι}
    (h : Centering a l r A k D) (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet) :
    Tendsto (fun n => S.v (B + A n) (k n)) l (𝓝 (S.center B D)) :=
  S.isCenter _ _ h

end OAI.NumberTheory.BSD.RADCOM.C09
