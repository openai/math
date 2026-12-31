module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairSmoothAPI

/-!
# Cost rules for pairing

Our pairs are often formed out of families (fields indexed by noise slots).
This file describes cost estimates for pairing up two families. In particular,
it matters when we can use a Hilbert–Schmidt estimate and when we need
the stronger information of a good operator estimate.

* `ColBall`: rapid HS cost of the family.
* `ColBd`: rapid operator cost. **Rescaled**, so that it implies the same
  HS cost.
* `PairingAPI`: contract including rules for these and `PairBall`, `PairBd`,
  also available via dot notation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra

local notation "N" => Freq.N

section

variable [Freq] {I : Type} {K : Hy Type}

/-- Rapid Hilbert–Schmidt cost for a family of fields. -/
def ColBall (R : Hy ℝ → Hy ℝ → Prop) (A : Family (K → FSeq 3 I)) (C : Hy ℝ) : Prop :=
  ∀ d : ℝ, RBall R ((vsob d).pull Prod.snd) (Function.uncurry A) (N ^ d * C)

/-- Rapid rescaled operator cost for a family of fields, as columns. -/
def ColBd (R : Hy ℝ → Hy ℝ → Prop) (A : Family (K → FSeq 3 I)) (C : Hy ℝ) : Prop :=
  ∀ d : ℝ, RBd R 1 (vsob d) (cols A) (N ^ d * ((bern N)⁻¹ * C))

abbrev ColCost (b : Budget) := ColBall (I := I) (K := K) b.Bound

abbrev ColOpCost (b : Budget) := ColBd (I := I) (K := K) b.Bound

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {A B : Family (K → FSeq 3 I)} {C D : Hy ℝ}

namespace ColBall

theorem plain (h : ColBall R A C) : RBall R 1 (Function.uncurry A) C := by
  simpa only [vsob_zero, Real.rpow_zero, one_mul] using! h 0

theorem mono {b' : Budget} (h : ColCost b A C) (hb : b ≤ b') :
    ColCost b' A C :=
  fun d => (h d).mono hb

theorem congr (h : ColBall R A C) (he : Ev (A = B)) :
    ColBall R B C :=
  fun d => (h d).congr (he.mono fun he' => congrArg Function.uncurry he')

theorem neg (h : ColBall R A C) : ColBall R (-A) C :=
  fun d => (h d).neg

variable [rel : GRel R b]

include rel

theorem bound (h : ColBall R A C) : ColCost b A C :=
  fun d => (h d).bound

theorem trans (h : ColBall R A C) (ha : C ≲[b] D) : ColBall R A D :=
  fun d => (h d).trans (.mul .rfl ha)

theorem trans_rel (h : ColCost b A C) (ha : R C D) : ColBall R A D :=
  fun d => (h d).trans_rel (GRel.mul_right .rfl ha)

theorem zero : ColBall (I := I) (K := K) R 0 C := fun _ => .zero

theorem add (h : ColBall R A C) (g : ColBall R B C) : ColBall R (A + B) C :=
  fun d => (h d).add (g d)

theorem sub (h : ColBall R A C) (g : ColBall R B C) : ColBall R (A - B) C :=
  fun d => (h d).sub (g d)

theorem smul (h : ColBall R A C) {a : Hy ℂ} (ha : ‖a‖ ≲[b] D) :
    ColBall R (a • A) (D * C) :=
  fun d => ((h d).smul ha).trans (.of_ev_eq (.of_forall (mul_left_comm ..)))

theorem sum {ι : Type*} {s : Finset ι} {F : Family (ι → K → FSeq 3 I)}
    (h : ∀ i ∈ s, ColBall R (F i) C) : ColBall R (∑ i ∈ s, F i) C := by
  intro d
  refine (RBall.sum (fun i hi => h i hi d)).congr (.of_forall ?_)
  intro _
  funext x
  simp only [Finset.sum_apply, Function.uncurry]

end ColBall

namespace ColBd

theorem plain (h : ColBd R A C) : RBd R 1 1 (cols A) ((bern N)⁻¹ * C) := by
  simpa only [vsob_zero, Real.rpow_zero, one_mul] using h 0

theorem mono {b' : Budget} (h : ColOpCost b A C) (hb : b ≤ b') :
    ColOpCost b' A C :=
  fun d => (h d).mono hb

theorem congr (h : ColBd R A C) (he : Ev (A = B)) :
    ColBd R B C :=
  fun d => (h d).congr (he.mono fun h' => congrArg cols h')

theorem neg (h : ColBd R A C) : ColBd R (-A) C :=
  fun d => by simp only [map_neg]; exact (h d).neg

variable [rel : GRel R b]

include rel

theorem bound (h : ColBd R A C) : ColOpCost b A C :=
  fun d => (h d).bound

theorem trans (h : ColBd R A C) (ha : C ≲[b] D) : ColBd R A D :=
  fun d => (h d).trans (.mul .rfl (.mul .rfl ha))

theorem trans_rel (h : ColOpCost b A C) (ha : R C D) : ColBd R A D :=
  fun d => (h d).trans_rel (GRel.mul_right .rfl (GRel.mul_right .rfl ha))

theorem zero : ColBd (I := I) (K := K) R 0 C := fun _ => by simp only [map_zero]; exact .zero

theorem add (h : ColBd R A C) (g : ColBd R B C) : ColBd R (A + B) C :=
  fun d => by simp only [map_add]; exact (h d).add (g d)

theorem sub (h : ColBd R A C) (g : ColBd R B C) : ColBd R (A - B) C :=
  fun d => by simp only [map_sub]; exact (h d).sub (g d)

theorem smul (h : ColBd R A C) {a : Hy ℂ} (ha : ‖a‖ ≲[b] D) :
    ColBd R (a • A) (D * C) :=
  fun d => by
    simp only [map_smul]
    exact ((h d).smul ha).trans (.of_ev_eq (.of_forall (by
      intro
      beta_reduce
      rw [mul_left_comm, mul_left_comm D])))

theorem sum {ι : Type*} {s : Finset ι} {F : Family (ι → K → FSeq 3 I)}
    (h : ∀ i ∈ s, ColBd R (F i) C) : ColBd R (∑ i ∈ s, F i) C :=
  fun d => by simp only [map_sum]; exact RBd.sum (fun i hi => h i hi d)

end ColBd

end

/-! ## Estimate rules -/

class PairingAPI : Prop where
  /-- A rapid operator estimate gives a rapid Hilbert–Schmidt estimate. -/
  toColBall [Freq] {I : Type} [Fintype I] {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ} (h : ColBd R A C) :
    ColBall R A C

  /-- Likewise for pairs. -/
  toPairBall [Freq] {I J : Type} [Fintype I]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {T : Hy (FPair I J)} {C : Hy ℝ} (h : PairBd R T C) :
    PairBall R T C

  /-- Hilbert–Schmidt bound via frequency support. -/
  hs_fball {I : Type} [Fintype I] {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C p : Hy ℝ}
      (h : RBd R 1 1 (cols A) C)
      (hp : Ev (1 ≤ p)) (hs : Ev (∀ k, Supported (fball p) (A k))) :
    RBall R 1 (Function.uncurry A) (bern p * C)

  pairingHS_single {I J : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {B : Family (K → FSeq 3 J)}
      {C D : Hy ℝ} {d e : ℝ} (n : Hy ℝ)
      (h : OBd b 1 (vsob d) (cols A) C)
      (g : RBall R ((vsob e).pull Prod.snd) (Function.uncurry B) D) :
    RBall R (pairSob d e) (pairing n A B) (n ^ 3 * (C * D))

  pairingHS [Freq] {I J : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {B : Family (K → FSeq 3 J)} {C D : Hy ℝ}
      (h : ColOpCost b A C) (g : ColBall R B D) :
    PairBall R (pairing N A B) (C * D)

  pairingOp [Freq] {I J : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {B : Family (K → FSeq 3 J)} {C D : Hy ℝ}
      (h : ColOpCost b A C) (g : ColBd R B D) :
    PairBd R (pairing N A B) (C * D)

  mapHS [Freq] {I J : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ} (h : ColBall R A C)
      {m : ℝ} {L : Hy (FOp 3 I J)} {D : Hy ℝ}
      (hl : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) L D) :
    ColBall R (fun k => L (A k)) (N ^ m * D * C)

  lpHS [Freq] {I : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ} (h : ColBall R A C)
      {p : Hy ℝ} (hp : Dyad p) (j : ℕ) :
    RBall R 1 (Function.uncurry (fun k => lpBand p (A k))) (C / wt N p ^ j)

  of_lpHS [Freq] {I : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ}
      (hcap : Ev (∀ k, Capped N (A k)))
      (h : ∀ p : Hy ℝ, Dyad p → ∀ j : ℕ,
        RBall R 1 (Function.uncurry (fun k => lpBand p (A k))) (C / wt N p ^ j)) :
    ColBall R A C

  mapOp [Freq] {I J : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ} (h : ColBd R A C)
      {m : ℝ} {L : Hy (FOp 3 I J)} {D : Hy ℝ}
      (hl : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) L D) :
    ColBd R (fun k => L (A k)) (N ^ m * D * C)

  lpOp [Freq] {I : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ} (h : ColBd R A C)
      {p : Hy ℝ} (hp : Dyad p) (j : ℕ) :
    RBd R 1 1 (cols (fun k => lpBand p (A k))) (((bern N)⁻¹ * C) / wt N p ^ j)

  of_lpOp [Freq] {I : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
      {A : Family (K → FSeq 3 I)} {C : Hy ℝ}
      (hcap : Ev (∀ k, Capped N (A k)))
      (h : ∀ p : Hy ℝ, Dyad p → ∀ j : ℕ,
        RBd R 1 1 (cols (fun k => lpBand p (A k))) (((bern N)⁻¹ * C) / wt N p ^ j)) :
    ColBd R A C

namespace ColBall
export PairingAPI (mapHS lpHS of_lpHS)
end ColBall

namespace ColBd
export PairingAPI (toColBall pairingHS pairingOp mapOp lpOp of_lpOp)
end ColBd

namespace PairBd
export PairingAPI (toPairBall)
end PairBd

theorem ColBd.crossHS [PairingAPI] [PairBoundsAPI]
    [Freq] {I : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {A B : Family (K → FSeq 3 I)} {C D : Hy ℝ}
    (h : ColOpCost b A C) (g : ColBall R B D) :
    PairBall R (crossCov N A B) (C * D) :=
  let hab := h.pairingHS g
  hab.add (hab.swapHS.congr (.of_forall (swapPair_pairing ..)))

theorem ColBd.crossOpBd [PairingAPI] [PairBoundsAPI]
    [Freq] {I : Type} {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {A B : Family (K → FSeq 3 I)} {C D : Hy ℝ}
    (h : ColOpCost b A C) (g : ColBd R B D) :
    PairBd R (crossCov N A B) (C * D) :=
  let hab := h.pairingOp g
  hab.add (hab.swapOp.congr (.of_forall (swapPair_pairing ..)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
