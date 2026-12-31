module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs

/-!
# Pair notation (Rf)

We will use ordinary (non-conjugated) pairs of fields. Thus an array
representing a covariance operator will have its **second frequency
flipped**: entry at `(k,l)` is kernel entry at `(k,-l)`. The frequency
of a pair, as seen on the diagonal, is naturally the sum `k+l`.
This convention makes it convenient to handle both quadratic sources
and covariance evolution equations.

We store covariance pairs *volume-normalized*, i.e. multiplied by
`N^3`. Roughly they should behave like semiclassical pseudodifferential
operators with order-one amplitude.

* `PairCost` is a Hilbert–Schmidt cost (divided by `N^1.5`) including
  rapid weights.
* `Match` and `InsertOK`: covariance match (Rf2.5, Rf7)
  and the analogous single-insertion hypothesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev FPair (I J : Type) := Arr (Port I × Port J)

variable {I J K : Type}

/-! ## Columns and rows -/

/-- Use the given columns to make an operator. No flips or conjugation. -/
def cols : (J → Arr I) →ₗ[ℂ] Op J I :=
  liftK ∘ₗ {
    toFun := fun a i j => a j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-- Operator of a pair array. No flips or conjugation. -/
def asOp : Arr (I × J) →ₗ[ℂ] Op J I :=
  cols ∘ₗ {
    toFun := fun T j i => T (i, j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem cols_def (a : J → Arr I) : cols a = liftK (fun i j => a j i) := rfl

theorem asOp_def (T : Arr (I × J)) : asOp T = liftK (fun i j => T (i, j)) := rfl

attribute [irreducible] cols asOp

theorem mat_cols (a : J → Arr I) (i j) : mat (cols a) i j = a j i := by
  rw [cols_def, mat_liftK]

theorem mat_asOp (T : Arr (I × J)) (i j) : mat (asOp T) i j = T (i, j) := by
  rw [asOp_def, mat_liftK]

theorem vecOp_asOp (T : Arr (I × J)) : vecOp (asOp T) = T :=
  funext (fun p => mat_asOp _ p.1 p.2)

theorem box_asOp {S : Set I} {U : Set J} {T : Arr (I × J)}
    (h : Supported (S ×ˢ U) T) : Box U S (asOp T) := by
  rw [asOp_def]
  exact ⟨inSupp_by_lift fun _ _ hj => h _ fun g => hj g.2,
    outSupp_by_lift fun _ hi _ => h _ fun g => hi g.1⟩

/-! ## Pairings -/

/-- Pair corresponding fields of two families and volume-normalize. -/
def pairing (N : ℝ) [Fintype K] : (K → Arr I) →ₗ[ℂ] (K → Arr J) →ₗ[ℂ] Arr (I × J) :=
  ((N ^ 3 : ℝ) : ℂ) •
    ∑ k : K, LinearMap.compl₁₂ outer (LinearMap.proj k) (LinearMap.proj k)

theorem pairing_def (N : ℝ) [Fintype K] (a : K → Arr I) (b : K → Arr J) :
    pairing N a b = ((N ^ 3 : ℝ) : ℂ) • ∑ k, outer (a k) (b k) := by
  simp only [pairing, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

attribute [irreducible] pairing

/-- Covariance pair of a field linear in the noise. -/
def cov (N : ℝ) [Fintype K] (A : K → FSeq 3 I) : FPair I I :=
  pairing N A A

/-- Cross term in the covariance. -/
def crossCov (N : ℝ) [Fintype K] (A B : K → FSeq 3 I) : FPair I I :=
  pairing N A B + pairing N B A

/-- Capped pair. -/
abbrev PairCapped (N : ℝ) (T : FPair I J) : Prop :=
  Supported (cap N ×ˢ cap N) T

theorem supported_pairing (N : ℝ) [Fintype K] {S : Set I} {U : Set J}
    {a : K → Arr I} {b : K → Arr J}
    (ha : ∀ k, Supported S (a k)) (hb : ∀ k, Supported U (b k)) :
    Supported (S ×ˢ U) (pairing N a b) := by
  rw [pairing_def]
  refine .smul _ (supported_sum fun k _ p h => ?_)
  rw [outer_apply]
  by_cases h₁ : p.1 ∈ S
  · rw [hb k p.2 (fun h₂ => h ⟨h₁, h₂⟩), mul_zero]
  · rw [ha k p.1 h₁, zero_mul]

theorem onFst_pairing {L : Type} (N : ℝ) [Fintype K]
    (A : Op I L) (a : K → Arr I) (b : K → Arr J) :
    onFst J A (pairing N a b) = pairing N (fun k => A (a k)) b := by
  simp only [pairing_def, map_smul, map_sum, onFst_outer]

theorem onSnd_pairing {L : Type} (N : ℝ) [Fintype K]
    (B : Op J L) (a : K → Arr I) (b : K → Arr J) :
    onSnd I B (pairing N a b) = pairing N a (fun k => B (b k)) := by
  simp only [pairing_def, map_smul, map_sum, onSnd_outer]

/-! ## Pair from an operator -/

/-- Negate the frequency of a port. -/
def revFreq (p : Port I) : Port I := (-p.1, p.2)

theorem revFreq_twice (p : Port I) : revFreq (revFreq p) = p := by
  simp only [revFreq, neg_neg]

theorem revFreq_mem_fball (p : Port I) (r : ℝ) :
    revFreq p ∈ fball r ↔ p ∈ fball r := by
  simp only [mem_fball, revFreq, freq_neg, brk_neg]

/-- Pair from operator: flip the second frequency. -/
def toPair : FOp 3 J I →ₗ[ℂ] FPair I J :=
  reindexOp (fun p => (p.1, revFreq p.2)) ∘ₗ vecOp

theorem toPair_apply (A : FOp 3 J I) (p) :
    toPair A p = mat A p.1 (revFreq p.2) := rfl

theorem toPair_comp (A : FOp 3 J I) (B : FOp 3 K J) :
    toPair (A ∘ₗ B) = onFst (Port K) A (toPair B) := rfl

attribute [irreducible] toPair

theorem toPair_capped {N : ℝ} {A : FOp 3 J I} (h : Box (cap N) (cap N) A) :
    PairCapped N (toPair A) := by
  intro p hp
  rw [toPair_apply]
  by_cases hi : p.1 ∈ cap N
  · exact h.inp.mat_eq_zero _ (fun hj => hp ⟨hi, (revFreq_mem_fball ..).mp hj⟩)
  · exact h.out.mat_eq_zero hi _

section

variable [Fintype J]

/-- Covariance target given a matrix-valued symbol. Left quantization cut
to the Galerkin band, and converted to a pair with second frequency flipped. -/
def target (N : ℝ) : MSym 3 J I →ₗ[ℂ] FPair I J :=
  toPair ∘ₗ
    LinearMap.compRight ℂ (lpLow (N ^ 2)) ∘ₗ
    LinearMap.lcomp ℂ _ (lpLow (N ^ 2)) ∘ₗ qt 0

theorem target_def (N : ℝ) (q : MSym 3 J I) :
    target N q = toPair (lpLow (N ^ 2) ∘ₗ qt 0 q ∘ₗ lpLow (N ^ 2)) := rfl

attribute [irreducible] target

theorem target_capped {N : ℝ} (hN : 1 ≤ N) (q : MSym 3 J I) :
    PairCapped N (target N q) := by
  have h : 1 ≤ N ^ 2 := one_le_pow₀ hN
  rw [target_def]
  exact toPair_capped ⟨((inSupp_lpLow h).comp _).comp _, (outSupp_lpLow h).comp _⟩

end

/-- Scaled phase-space fiber integral. -/
def fiberMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℝ) (a : PS 3 → E) (x : V 3) : E :=
  ((2 * Real.pi * N) ^ 3)⁻¹ • ∫ ξ, a (x, ξ)

attribute [irreducible] fiberMean

/-! ## Pair norms -/

/-- Product of Sobolev weights for the two ports. -/
abbrev pairSob (d e : ℝ) : Wt (Port I × Port J) :=
  (vsob d).pull Prod.fst * (vsob e).pull Prod.snd

theorem pairSob_zero : pairSob (I := I) (J := J) 0 0 = 1 := by
  ext
  simp [pairSob]

variable [Freq]

local notation "N" => Freq.N

/-- Rapid Hilbert–Schmidt cost. Compared after dividing Hilbert–Schmidt
norm by `bern N`. Like `RBall`, the relation parameter can be big-O
or little-o with a budget. -/
def PairBall (R : Hy ℝ → Hy ℝ → Prop) (T : Hy (FPair I J)) (C : Hy ℝ) : Prop :=
  ∀ d e : ℝ, RBall R (pairSob d e) T (bern N * N ^ (d + e) * C)

/-- Rapid operator cost. Compare `PairBall`; here no `bern N` rescaling. -/
def PairBd (R : Hy ℝ → Hy ℝ → Prop) (T : Hy (FPair I J)) (C : Hy ℝ) : Prop :=
  ∀ d e : ℝ, RBd R ((vsob e)⁻¹) (vsob d) (asOp T) (N ^ (d + e) * C)

abbrev PairCost (b : Budget) := PairBall (I := I) (J := J) b.Bound

abbrev PairOpCost (b : Budget) := PairBd (I := I) (J := J) b.Bound

section

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} {T S : Hy (FPair I J)} {C D : Hy ℝ}

namespace PairBall

theorem plain (h : PairBall R T C) :
    RBall R 1 T (bern N * C) := by
  simpa only [pairSob_zero, add_zero, Real.rpow_zero, mul_one] using h 0 0

theorem mono {b' : Budget} (h : PairCost b T C) (hb : b ≤ b') :
    PairCost b' T C :=
  fun d e => (h d e).mono hb

theorem congr (h : PairBall R T C) (he : Ev (T = S)) :
    PairBall R S C :=
  fun d e => (h d e).congr he

theorem neg (h : PairBall R T C) : PairBall R (-T) C :=
  fun d e => (h d e).neg

variable [rel : GRel R b]

include rel

theorem bound (h : PairBall R T C) : PairCost b T C :=
  fun d e => (h d e).bound

theorem trans (h : PairBall R T C) (ha : C ≲[b] D) : PairBall R T D :=
  fun d e => (h d e).trans (.mul .rfl ha)

theorem trans_rel (h : PairCost b T C) (ha : R C D) : PairBall R T D :=
  fun d e => (h d e).trans_rel (GRel.mul_right .rfl ha)

theorem zero : PairBall (I := I) (J := J) R 0 C := fun _ _ => .zero

theorem add (h : PairBall R T C) (g : PairBall R S C) : PairBall R (T + S) C :=
  fun d e => (h d e).add (g d e)

theorem sub (h : PairBall R T C) (g : PairBall R S C) : PairBall R (T - S) C :=
  fun d e => (h d e).sub (g d e)

theorem smul (h : PairBall R T C) {a : Hy ℂ} (ha : ‖a‖ ≲[b] D) :
    PairBall R (a • T) (D * C) :=
  fun d e => ((h d e).smul ha).trans (.of_ev_eq (.of_forall (mul_left_comm ..)))

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FPair I J)}
    (h : ∀ i ∈ s, PairBall R (f i) C) : PairBall R (∑ i ∈ s, f i) C :=
  fun d e => RBall.sum (fun i hi => h i hi d e)

end PairBall

namespace PairBd

theorem plain (h : PairBd R T C) :
    RBd R 1 1 (asOp T) C := by
  simpa only [vsob_zero, inv_one, add_zero, Real.rpow_zero, one_mul] using h 0 0

theorem mono {b' : Budget} (h : PairOpCost b T C) (hb : b ≤ b') :
    PairOpCost b' T C :=
  fun d e => (h d e).mono hb

theorem congr (h : PairBd R T C) (he : Ev (T = S)) :
    PairBd R S C :=
  fun d e => (h d e).congr (he.mono fun h' => congrArg asOp h')

theorem neg (h : PairBd R T C) : PairBd R (-T) C :=
  fun d e => by simp only [map_neg]; exact (h d e).neg

variable [rel : GRel R b]

include rel

theorem bound (h : PairBd R T C) : PairOpCost b T C :=
  fun d e => (h d e).bound

theorem trans (h : PairBd R T C) (ha : C ≲[b] D) : PairBd R T D :=
  fun d e => (h d e).trans (.mul .rfl ha)

theorem trans_rel (h : PairOpCost b T C) (ha : R C D) : PairBd R T D :=
  fun d e => (h d e).trans_rel (GRel.mul_right .rfl ha)

theorem zero : PairBd (I := I) (J := J) R 0 C := fun _ _ => by simp only [map_zero]; exact .zero

theorem add (h : PairBd R T C) (g : PairBd R S C) : PairBd R (T + S) C :=
  fun d e => by simp only [map_add]; exact (h d e).add (g d e)

theorem sub (h : PairBd R T C) (g : PairBd R S C) : PairBd R (T - S) C :=
  fun d e => by simp only [map_sub]; exact (h d e).sub (g d e)

theorem smul (h : PairBd R T C) {a : Hy ℂ} (ha : ‖a‖ ≲[b] D) :
    PairBd R (a • T) (D * C) :=
  fun d e => by
    simp only [map_smul]
    exact ((h d e).smul ha).trans (.of_ev_eq (.of_forall (mul_left_comm ..)))

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FPair I J)}
    (h : ∀ i ∈ s, PairBd R (f i) C) : PairBd R (∑ i ∈ s, f i) C :=
  fun d e => by simp only [map_sum]; exact RBd.sum (fun i hi => h i hi d e)

end PairBd

end

/-! ## Match -/

/-- A gain in rapid operator norm. -/
abbrev PairLittle (T : Hy (FPair I J)) : Prop := PairBd subpow.Little T 1

section

variable {L : Hy Type} [∀ [UIdx], Fintype L]

/-- Covariance is close to its target in operator norm, with a power gain. -/
def CloseCov [Fintype I] (q : Hy (MSym 3 I I)) (A : Family (L → FSeq 3 I)) : Prop :=
  PairLittle (cov N A - target N q)

/-- Covariance matches the target in operator and Hilbert–Schmidt norm.

Here `q` is a single symbol (matrix-valued); one can specialize to the sum
of both signs of a modeled covariance at a single time. -/
structure Match [Fintype I] (q : Hy (MSym 3 I I)) (A : Family (L → FSeq 3 I)) : Prop where
  close : CloseCov q A
  cost : PairCost sharp (cov N A - target N q) N⁻¹

/-- Single-insertion match against a zero target, in Hilbert–Schmidt. -/
def InsertOK (A B : Family (L → FSeq 3 I)) : Prop :=
  PairCost sharp (crossCov N A B) N⁻¹

end

/-! ## Rapid symbols -/

/-- A standard symbol satisfying estimates at **all orders** with
frequency scaling. For example if `m = 0`, symbol jets pay sharp at
the nominal frequency and decay rapidly toward both lower and higher
frequencies. -/
def RapidSym {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (a : Hy (PS 3 → E)) : Prop :=
  ∀ d : ℝ, Symb sharp 1 0 (m + d) ((N ^ d : ℝ) • a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
