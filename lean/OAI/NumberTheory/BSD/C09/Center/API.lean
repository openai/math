module

public import OAI.NumberTheory.BSD.C09.Vol.Basic
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C09.Center.Estimates

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology
open scoped Quaternion Matrix Matrix.Norms.Frobenius

section Defs

variable (N : Numerics)
variable {ι α : Type}

/-- Effective widths corresponding to a matrix argument for center volume. -/
def width (D : QHerm ι) : ι → ℝ := fun i => N.a * D.diag i

/-- Augment by a probe column and probe effective width. -/
def aug (D : QHerm ι) (x : QCol ι) (t : ℝ) : QHerm (ι ⊕ Unit) :=
  D.aug x (t / N.a)

/-- A centering scheme: widths and mixed degrees converge to a
prescribed matrix; errors converge to zero; in a fixed order (`ord`
allows ties, meaning forward both ways), the forward edges have
comass tending to zero.

Orientation: an edge i→j has target degree D_{ji}. In
`(A n).aug (p n)`, on i→probe the target degree is the conjugate of
the corresponding entry of the target column. -/
structure Centering (l : Filter α) (ord : ι → ℕ) (A : α → WGraph ι)
    (k : α → ι → ℝ) (D : QHerm ι) : Prop where
  width (i : ι) : Tendsto (fun n => k n i) l (𝓝 (N.width D i))
  q {i j : ι} (h : i ≠ j) : Tendsto (fun n => (A n i j).q) l (𝓝 (D j i))
  err (i j : ι) : Tendsto (fun n => (A n i j).err) l (𝓝 0)
  forward {i j : ι} (h : ord i ≤ ord j) :
    Tendsto (fun n => (A n i j).comass) l (𝓝 0)

/-- Coarse discrepancy price per edge in the centering infimum. -/
def discrepancy (p : WaveSum) (q : ℍ) : ℝ :=
  Real.sqrt N.a * ‖p.q - q‖ + Real.sqrt N.C * p.err

variable [Fintype ι]

def M (D : QHerm ι) : ℝ :=
  envelope (N.width D)

/-- Uncentered probe loss. -/
def loss (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum) (t : ℝ) : ℝ :=
  t * N.vol B k - N.vol (B.aug p) (Sum.elim k (fun _ => t))

open Classical in
/-- Total off-diagonal discrepancy on an addition versus a center target.
(Summing *all* directed edges is enough.) -/
def mismatch (A : WGraph ι) (D : QHerm ι) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else N.discrepancy (A i j) (D j i)

@[irreducible] def V (B : WGraph ι) (D : QHerm ι) : ℝ :=
  ⨅ A : WGraph ι, N.vol (B + A) (N.width D) +
    2 * (Real.exp 1 * N.M D) * N.mismatch A D

/-- Centered probe loss at fixed width. -/
def Rt (B : WGraph ι) (D : QHerm ι) (x : QCol ι) (t : ℝ) : ℝ :=
  t * N.V B D - N.V (B.aug 0) (N.aug D x t)

/-- Centered probe loss at infinite width. -/
def R (B : WGraph ι) (D : QHerm ι) (x : QCol ι) : ℝ :=
  ⨆ t : ℝ, N.Rt B D x t

end Defs

class CenterLimit (N : Numerics) : Prop where
  V_tendsto (N) {ι α : Type} [Fintype ι] {l : Filter α}
      {ord : ι → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι}
      (B : WGraph ι) (h : N.Centering l ord A k D) :
    Tendsto (fun n => N.vol (B + A n) (k n)) l (𝓝 (N.V B D))

class CenterBasic (N : Numerics) : Prop where
  V_continuous (N) {ι : Type} [Fintype ι] (B : WGraph ι) :
    Continuous (N.V B)
  V_locallyLipschitz (N) {ι : Type} [Fintype ι] (B : WGraph ι) :
    LocallyLipschitz (N.V B)
  V_nonneg (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) :
    0 ≤ N.V B D
  V_le (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) :
    N.V B D ≤ ∏ i, max 0 (N.width D i)
  V_le_M (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) :
    N.V B D ≤ N.M D
  V_eq_zero (N) {ι : Type} [Fintype ι] (B : WGraph ι) {D : QHerm ι}
      {i : ι} (h : N.width D i ≤ 0) :
    N.V B D = 0
  V_diagonal (N) {ι : Type} [Fintype ι] [DecidableEq ι] (B : WGraph ι)
      (d : ι → ℝ) :
    N.V B (.diagonal d) = N.vol B (fun i => N.a * d i)
  V_zero_diagonal (N) {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    N.V 0 (.diagonal d) = ∏ i, max 0 (N.a * d i)
  V_add_diagonal (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) {d : ι → ℝ} (hd : 0 ≤ d) :
    N.V B D ≤ N.V B (D + .diagonal d)
  V_sub_diagonal_le (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) {d : ι → ℝ} (hd : 0 ≤ d) :
    N.V B D - N.V B (D - .diagonal d) ≤ (N.a * Real.exp 1 * N.M D) * ∑ i, d i
  V_secant_le (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    N.V B (D + .diagonal (Pi.single i (s / N.a))) - N.V B D ≤
      s * N.V (B.sub (Subtype.val : {j // j ≠ i} → ι)) (D.submatrix Subtype.val)
  V_reindex (N) {ι κ : Type} [Fintype ι] [Fintype κ] (B : WGraph ι) (D : QHerm ι)
      (e : κ ≃ ι) :
    N.V (B.sub e) (D.submatrix e) = N.V B D
  V_join (N) {ι κ : Type} [Fintype ι] [Fintype κ] (B : WGraph ι) (C : WGraph κ)
      (D : QHerm ι) (E : QHerm κ) :
    N.V (B.join C) (D.block 0 E) = N.V B D * N.V C E
  V_weight (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι)
      {w : ι → ℝ} (hw : ∀ i, 0 < w i) (h : ∀ i j, w i ≠ 1 → B i j = 0) :
    N.V B (D.weight w) = (∏ i, w i ^ 2) * N.V B D
  /-- Absorb a centering background with zero target widths. -/
  V_absorb (N) {ι α : Type} [Fintype ι] {l : Filter α} {ord : ι → ℕ}
      {A : α → WGraph ι} {D : QHerm ι} (B : WGraph ι) (h : N.Centering l ord A 0 D)
      {m : α → QHerm ι} {E : QHerm ι} (hm : Tendsto m l (𝓝 E)) :
    Tendsto (fun n => N.V (B + A n) (m n)) l (𝓝 (N.V B (D + E)))
  Rt_mono (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) :
    Monotone (N.Rt B D x)
  Rt_nonneg (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ N.Rt B D x t
  Rt_continuous (N) {ι : Type} [Fintype ι] (B : WGraph ι) :
    Continuous (fun p : QHerm ι × QCol ι × ℝ => N.Rt B p.1 p.2.1 p.2.2)

class CenterLoss (N : Numerics) : Prop where
  Rt_le (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) (t : ℝ) :
    N.Rt B D x t ≤ N.R B D x
  Rt_tendsto (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) :
    Tendsto (N.Rt B D x) atTop (𝓝 (N.R B D x))
  R_nonneg (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) :
    0 ≤ N.R B D x
  R_eq_zero (N) {ι : Type} [Fintype ι] (B : WGraph ι) {D : QHerm ι} (x : QCol ι)
      {i : ι} (h : N.width D i ≤ 0) :
    N.R B D x = 0
  R_lsc (N) {ι : Type} [Fintype ι] (B : WGraph ι) :
    LowerSemicontinuous (fun p : QHerm ι × QCol ι => N.R B p.1 p.2)
  R_le_M (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) :
    N.R B D x ≤ (∑ i, ‖x i ()‖) ^ 2 * N.a * Real.exp 1 * N.M D
  /-- This lower bound only needs convergence at each fixed probe width.
  In the centering hypothesis use zero probe width. -/
  loss_eventually_gt (N) {ι α : Type} [Fintype ι] {l : Filter α}
      {ord : ι ⊕ Unit → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ}
      {D : QHerm ι} {x : QCol ι} {p : α → ι → WaveSum} (B : WGraph ι)
      (h : N.Centering l ord (fun n => (A n).aug (p n))
        (fun n => Sum.elim (k n) 0) (N.aug D x 0))
      {s : ℝ} (hs : s < N.R B D x) :
    ∃ t₀ : ℝ, ∀ᶠ n in l, ∀ t ≥ t₀, s < N.loss (B + A n) (k n) (p n) t

class CenterProj (N : Numerics) : Prop where
  Rt_add_diagonal (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) (x : QCol ι) {t : ℝ} (ht : 0 ≤ t)
      {d : ι → ℝ} (hd : 0 ≤ d) :
    N.Rt B D x t ≤ N.Rt B (D + .diagonal d) x t
  R_add_diagonal (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) (x : QCol ι) {d : ι → ℝ} (hd : 0 ≤ d) :
    N.R B D x ≤ N.R B (D + .diagonal d) x
  V_proj (N) {ι : Type} [Fintype ι] [DecidableEq ι] (D : QHerm ι) (x : QCol ι)
      (i : ι) {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let E := D + .diagonal (Pi.single i (s / N.a))
    let f := (Subtype.val : {j // j ≠ i} → ι)
    N.V 0 (N.aug E x T) - N.V 0 (N.aug D x T) ≤
      (T - t) * (N.V 0 E - N.V 0 D)
       + s * N.V 0 (N.aug (D.submatrix f) (x.submatrix f id) t)

class CenterTwo (N : Numerics) : Prop where
  Rt_aug_le (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x y : QCol ι)
      {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    N.Rt (B.aug 0) (N.aug D y s)
      (Matrix.of (Sum.elim (fun i => x i) 0)) t ≤
    s * N.Rt B D x t
  R_aug_le (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x y : QCol ι)
      {s : ℝ} (hs : 0 ≤ s) :
    N.R (B.aug 0) (N.aug D y s)
      (Matrix.of (Sum.elim (fun i => x i) 0)) ≤
    s * N.R B D x

class CenterLarge (N : Numerics) : Prop where
  R_le_shift (N) {ε : ℝ} (hε : 0 < ε) (M : ℝ) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) (x : QCol ι)
      (S : Finset ι), S.card ≤ m → (∀ i ∉ S, x i () = 0) →
      N.M D ≤ M → (∀ i, ‖x i ()‖ ≤ M) →
      N.R B (D - .diagonal (fun i => if i ∈ S then ε else 0)) x ≤
        N.Rt B D x t + ε
  /-- Upper bound uniform even if the probe width tends to infinity. -/
  loss_eventually_lt (N) {ι α : Type} [Fintype ι] [DecidableEq ι] {l : Filter α}
      {ord : ι ⊕ Unit → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ}
      {D : QHerm ι} {x : QCol ι} {p : α → ι → WaveSum} (B : WGraph ι)
      (h : N.Centering l ord (fun n => (A n).aug (p n))
        (fun n => Sum.elim (k n) 0) (N.aug D x 0))
      {ε s : ℝ} (hε : 0 < ε) (hs : N.R B (D + .diagonal (fun _ => ε)) x < s) :
    ∀ᶠ n in l, ∀ t, N.loss (B + A n) (k n) (p n) t < s

class Centered (N : Numerics) : Prop extends CenterLimit N, CenterBasic N, CenterLoss N,
    CenterProj N, CenterTwo N, CenterLarge N

export CenterLimit (V_tendsto)
export CenterBasic (V_continuous V_locallyLipschitz V_nonneg V_le V_le_M V_eq_zero V_diagonal
  V_zero_diagonal V_add_diagonal V_sub_diagonal_le V_secant_le V_reindex V_join V_weight
  V_absorb Rt_mono Rt_nonneg Rt_continuous)
export CenterLoss (Rt_le Rt_tendsto R_nonneg R_eq_zero R_lsc R_le_M loss_eventually_gt)
export CenterProj (Rt_add_diagonal R_add_diagonal V_proj)
export CenterTwo (Rt_aug_le R_aug_le)
export CenterLarge (R_le_shift loss_eventually_lt)

end OAI.NumberTheory.BSD.C09.Numerics
