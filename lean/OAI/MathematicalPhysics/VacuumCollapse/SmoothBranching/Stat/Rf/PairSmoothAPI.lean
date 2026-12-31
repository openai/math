module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdDefs

/-!
# Estimates for pairs and their diagonals

A special case of a pair of controlled cost is a smooth, rapid pair,
one also rapid with respect to the frequency shift (in pair convention:
sum). This is the case of the target covariance in Rf2.5, and is stable
under the action of standard pseudodifferential operators in either slot.

`pairDiag` evaluates a (normalized) pair on the diagonal. We also use
this to compare to a mean computed in phase space.

Contracts:

* `PairBoundsAPI`: Slot actions on `PairBall` and `PairBd`, and diagonal
  evaluation on `PairBall`.
* `SmoothFastAPI`: Bounds when also rapid with respect to shift.
* `TargetAPI`: Slot actions on `target`.
* `FiberMeanAPI`: Diagonal of target vs phase space fiber integral.

Methods also provided via dot notation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable {I J K : Type}

/-! ## Flipping slots -/

/-- Flip the slots of a pair array. -/
abbrev swapPair : Op (I × J) (J × I) :=
  reindexOp Prod.swap

theorem swapPair_apply (T : Arr (I × J)) (p) :
    swapPair T p = T p.swap := rfl

theorem swapPair_twice (T : Arr (I × J)) : swapPair (swapPair T) = T := rfl

theorem swapPair_onFst (A : Op I K) (T : Arr (I × J)) :
    swapPair (onFst J A T) = onSnd J A (swapPair T) := rfl

theorem swapPair_onSnd (B : Op J K) (T : Arr (I × J)) :
    swapPair (onSnd I B T) = onFst I B (swapPair T) := rfl

theorem swapPair_outer (u : Arr I) (v : Arr J) :
    swapPair (outer u v) = outer v u := funext fun _ => mul_comm _ _

theorem swapPair_pairing (N : ℝ) [Fintype K] (a : K → Arr I) (b : K → Arr J) :
    swapPair (pairing N a b) = pairing N b a := by
  simp only [pairing_def, map_smul, map_sum, swapPair_outer]

theorem swapPair_supported {S : Set I} {U : Set J} {T : Arr (I × J)}
    (h : Supported (S ×ˢ U) T) :
    Supported (U ×ˢ S) (swapPair T) :=
  fun _ g => h _ fun e => g ⟨e.2, e.1⟩

/-! ## Diagonal -/

/-- Evaluate an `N^3`-normalized pair on the diagonal, giving Fourier
coefficients in frequency `d` (the sum of the two frequencies). -/
def pairDiag (N : ℝ) : FPair I J →ₗ[ℂ] FSeq 3 (I × J) :=
  (((N ^ 3)⁻¹ : ℝ) : ℂ) • LinearMap.pi fun (d, i, j) =>
    hsum ∘ₗ reindexOp fun k => ((k, i), (d - k, j))

theorem pairDiag_apply (N : ℝ) (T : FPair I J) (d : Λ 3) (i j) :
    pairDiag N T (d, i, j) =
      (((N ^ 3)⁻¹ : ℝ) : ℂ) * hsum (fun k => T ((k, i), (d - k, j))) :=
  rfl

attribute [irreducible] pairDiag

/-- Fiber mean in pair output format. -/
def pairMean [Fintype I] [Fintype J] (N : ℝ) (a : MSym 3 J I) :
    V 3 → Arr (I × J) :=
  fun x p => fiberMean N a x p.1 p.2

end

local notation "N" => Freq.N

/-! ## Slot actions and diagonal -/

class PairBoundsAPI : Prop where
  swapHS [Freq] {I J : Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {T : Hy (FPair I J)} {C : Hy ℝ}
      (h : PairBall R T C) :
    PairBall R (swapPair T) C

  swapOp [Freq] {I J : Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {T : Hy (FPair I J)} {C : Hy ℝ}
      (h : PairBd R T C) :
    PairBd R (swapPair T) C

  leftHS [Freq] {I J K : Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {T : Hy (FPair I J)} {C : Hy ℝ}
      (h : PairBall R T C)
      {m : ℝ} {A : Hy (FOp 3 I K)} {D : Hy ℝ}
      (ha : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) A D) :
    PairBall R (onFst (Port J) A T) (N ^ m * D * C)

  leftOp [Freq] {I J K : Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {T : Hy (FPair I J)} {C : Hy ℝ}
      (h : PairBd R T C)
      {m : ℝ} {A : Hy (FOp 3 I K)} {D : Hy ℝ}
      (ha : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) A D) :
    PairBd R (onFst (Port J) A T) (N ^ m * D * C)

  diag [Freq] {I J : Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {T : Hy (FPair I J)} {C : Hy ℝ}
      (h : PairBall R T C) {s : ℝ} (hs : 0 ≤ s) :
    RBall R (vsob s) (pairDiag N T) (N ^ s * C)

  diag_outer {I J : Type} [Fintype I] [Fintype J] (n : ℝ)
      {u : FSeq 3 I} {v : FSeq 3 J}
      (hu : Fits (vsob 2) u) (hv : Fits (vsob 2) v) :
    vsynth (pairDiag n (outer u v)) =
      fun x => (((n ^ 3)⁻¹ : ℝ) : ℂ) • outer (vsynth u x) (vsynth v x)

namespace PairBall
export PairBoundsAPI (swapHS leftHS diag)
end PairBall

namespace PairBd
export PairBoundsAPI (swapOp leftOp)
end PairBd

/-- Spatial diagonal of a covariance, in terms of the individual fields. -/
theorem diag_pairing [PairBoundsAPI]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {n : ℝ} (hn : n ≠ 0)
    {a : K → FSeq 3 I} {b : K → FSeq 3 J}
    (ha : ∀ k, Fits (vsob 2) (a k)) (hb : ∀ k, Fits (vsob 2) (b k)) :
    vsynth (pairDiag n (pairing n a b)) =
      fun x => ∑ k, outer (vsynth (a k) x) (vsynth (b k) x) := by
  funext x
  have eq (k) := PairBoundsAPI.diag_outer n (ha k) (hb k)
  simp only [pairing_def, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, eq]
  rw [← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hn),
      Complex.ofReal_one, one_smul]

section
variable [Freq] {I J K : Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
  [PairBoundsAPI] {T : Hy (FPair I J)} {C : Hy ℝ} {m : ℝ} {B : Hy (FOp 3 J K)} {D : Hy ℝ}

theorem PairBall.rightHS (h : PairBall R T C)
    (hb : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) B D) :
    PairBall R (onSnd (Port I) B T) (N ^ m * D * C) :=
  (h.swapHS.leftHS hb).swapHS

theorem PairBd.rightOp (h : PairBd R T C)
    (hb : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) B D) :
    PairBd R (onSnd (Port I) B T) (N ^ m * D * C) :=
  (h.swapOp.leftOp hb).swapOp

end

/-! ## Smooth rapid pairs -/

section
variable [Freq] {I J : Type}

/-- Pair bounded entrywise, with rapid decay in both ports (away
from scale `N`) and in the frequency sum (away from zero). -/
def SmoothFast (T : Hy (FPair I J)) (C : Hy ℝ) : Prop :=
  ∀ (d e s : ℝ) (k : Hy (Port I)) (l : Hy (Port J)),
    ‖T (k, l)‖ ≲[sharp]
      ((brk (freq k.1) / N) ^ d * (brk (freq l.1) / N) ^ e *
        brk (freq (k.1 + l.1)) ^ s) * C

namespace SmoothFast

variable {T S : Hy (FPair I J)} {C D : Hy ℝ}

theorem trans (h : SmoothFast T C) (ha : C ≲[sharp] D) :
    SmoothFast T D :=
  fun d e s k l => (h d e s k l).trans (.mul .rfl ha)

theorem congr (h : SmoothFast T C) (he : Ev (T = S)) :
    SmoothFast S C :=
  fun d e s k l =>
    .trans (.of_ev_eq (he.mono fun h' => by beta_reduce; rw [h'])) (h d e s k l)

theorem swap (h : SmoothFast T C) : SmoothFast (swapPair T) C := by
  intro d e s k l
  exact (h e d s l k).trans (.of_ev_eq (.of_forall (by
    intro
    rw [add_comm l.1 k.1, mul_comm (_ ^ e) (_ ^ d)])))

theorem zero : SmoothFast (I := I) (J := J) 0 C := by
  intro _ _ _ _ _
  simp only [Pi.zero_apply, norm_zero]
  exact .zero

theorem neg (h : SmoothFast T C) : SmoothFast (-T) C :=
  fun d e s k l => by simpa only [Pi.neg_apply, norm_neg] using h d e s k l

theorem add (h : SmoothFast T C) (g : SmoothFast S C) :
    SmoothFast (T + S) C :=
  fun d e s k l =>
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      ((h d e s k l).add (g d e s k l))

theorem sub (h : SmoothFast T C) (g : SmoothFast S C) :
    SmoothFast (T - S) C := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem smul (h : SmoothFast T C) {a : Hy ℂ} (ha : ‖a‖ ≲[sharp] D) :
    SmoothFast (a • T) (D * C) := by
  intro d e s k l
  simp only [Pi.smul_apply, norm_smul]
  exact (ha.mul (h d e s k l)).trans (.of_ev_eq (.of_forall (mul_left_comm ..)))

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FPair I J)}
    (h : ∀ i ∈ s, SmoothFast (f i) C) :
    SmoothFast (∑ i ∈ s, f i) C := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end SmoothFast
end

class SmoothFastAPI : Prop where
  pairCost [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {T : Hy (FPair I J)} {C : Hy ℝ} (h : SmoothFast T C) :
    PairCost sharp T C

  pairOpCost [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {T : Hy (FPair I J)} {C : Hy ℝ} (h : SmoothFast T C) :
    PairOpCost sharp T C

  diag [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {T : Hy (FPair I J)} {C : Hy ℝ} (h : SmoothFast T C) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N T) C

  left [Freq] [Later] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {T : Hy (FPair I J)} {C : Hy ℝ} (h : SmoothFast T C)
      {m : ℝ} {A : Hy (FOp 3 I K)} (ha : StdOp sharp m A) :
    SmoothFast (onFst (Port J) A T) (N ^ m * C)

  left_lpLow [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {T : Hy (FPair I J)} {C : Hy ℝ} (h : SmoothFast T C) (d : ℝ) :
    SmoothFast (onFst (Port J) (lpLow (N ^ 2)) T - T) (N ^ d * C)

namespace SmoothFast
export SmoothFastAPI (pairCost pairOpCost diag left left_lpLow)

variable [SmoothFastAPI] [Freq] [Later] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {T : Hy (FPair I J)} {C : Hy ℝ}

theorem right (h : SmoothFast T C)
    {m : ℝ} {B : Hy (FOp 3 J K)} (hb : StdOp sharp m B) :
    SmoothFast (onSnd (Port I) B T) (N ^ m * C) :=
  (h.swap.left hb).swap

theorem right_lpLow (h : SmoothFast T C) (d : ℝ) :
    SmoothFast (onSnd (Port I) (lpLow (N ^ 2)) T - T) (N ^ d * C) :=
  (h.swap.left_lpLow d).swap

end SmoothFast

/-! ## The target -/

/-- Symbol for slot-swapping (at principal order): transpose the matrix
and negate the frequency. -/
def swapSym {I J : Type} (a : MSym 3 J I) : MSym 3 I J :=
  fun z => (a (z.1, -z.2))ᵀ

class TargetAPI : Prop where
  fast [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) :
    SmoothFast (target N a) (N ^ m)

  swap [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) :
    RapidSym m (swapSym a)

  swap_fast [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) :
    SmoothFast (swapPair (target N a) - target N (swapSym a)) (N ^ (m - 1))

  left_mul [Freq] [Later] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {m r : ℝ} {a : Hy (MSym 3 J I)} {b : Hy (MSym 3 I K)}
      (ha : RapidSym m a) (hb : Symb sharp 1 0 r b) :
    RapidSym (m + r) (fun z => b z * a z)

  right_mul_swap [Freq] [Later] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {m r : ℝ} {a : Hy (MSym 3 J I)} {b : Hy (MSym 3 J K)}
      (ha : RapidSym m a) (hb : Symb sharp 1 0 r b) :
    RapidSym (m + r) (fun z => a z * swapSym b z)

  left_fast [Freq] [Later] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {m r : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a)
      {b : Hy (MSym 3 I K)} {A : Hy (FOp 3 I K)} (hA : Leading sharp r A b) :
    SmoothFast (onFst (Port J) A (target N a) - target N (fun z => b z * a z))
      (N ^ (m + r - 1))

  right_fast [Freq] [Later] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {m r : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a)
      {b : Hy (MSym 3 J K)} {B : Hy (FOp 3 J K)} (hB : Leading sharp r B b) :
    SmoothFast (onSnd (Port I) B (target N a) - target N (fun z => a z * swapSym b z))
      (N ^ (m + r - 1))

class FiberMeanAPI : Prop where
  synth_mean [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) :
    Ev (vsynth (vanalyze (pairMean N a)) = pairMean N a)

  mean_integrable [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) :
    Ev (∀ x, MeasureTheory.Integrable (fun ξ => a (x, ξ)))

  mean_ball [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) (s : ℝ) :
    OBall sharp (vsob s) (vanalyze (pairMean N a)) (N ^ m)

  diag_target [Freq] [Later] {I J : Type} [Fintype I] [Fintype J]
      {m : ℝ} {a : Hy (MSym 3 J I)} (ha : RapidSym m a) (s : ℝ) :
    OBall sharp (vsob s)
      (pairDiag N (target N a) - vanalyze (pairMean N a))
      (N ^ (m - 1))

namespace RapidSym
export TargetAPI (fast swap swap_fast left_mul right_mul_swap left_fast right_fast)
export FiberMeanAPI (synth_mean mean_integrable mean_ball diag_target)
end RapidSym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
