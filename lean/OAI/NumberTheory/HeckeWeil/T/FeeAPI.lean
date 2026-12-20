module
public import OAI.NumberTheory.HeckeWeil.T.VolAPI

/-!
# API: row fees for finite hubs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical

namespace Price
variable {K R : Type} [Field K] {C : Tariff K}

/-- Hub price in ℝ with extra scores on rows. -/
def feeReal (P : Price Site C) (r : ℝ) [Finite R]
    (g : Gen K R) (J : ℝ) (w : R → ℝ) : ℝ :=
  P.scoreReal (g.place r (hub J)) (fun i => w i.1 + g.s i.2) g.tensor

end Price

/-- In `fee_lower`/`fee_upper`, q is probability per row, constant on
classes the columns can see. Setting row score proportional to log q
connects fee price (far hub) to probability-weighted average of class volumes,
up to error depending on cloud region and class count. -/
class FeeAPI : Prop where
  fee_prod {K R D : Type} [Field K] {C : Tariff K} [C.Full]
      (P : Price Site C) (r : ℝ) [Finite R] [Finite D]
      {g : Gen K R} (hg : g.tensor ≠ 0) {h : Gen K D} (hh : h.tensor ≠ 0)
      (J : ℝ) (w : R → ℝ) (v : D → ℝ) :
    P.feeReal r (g.prod h) J (fun i => w i.1 + v i.2) =
      P.feeReal r g J w + P.feeReal r h J v
  fee_concat {K R I : Type} [Field K] {C : Tariff K} [C.Full]
      (P : Price Site C) (r : ℝ) [Finite R] [Fintype I] [Nonempty I]
      {g : I → Gen K R} (hg : ∀ i, (g i).tensor ≠ 0)
      {s : Finset Plane} (ig : ∀ i, (g i).In s) {t} (ht : t ⊆ s)
      {J : ℝ} (hJ : 0 < J) (w : R → ℝ) :
    P.feeReal r (Gen.concat t g) J w ≤
      (J + C.c) * Real.log (∑ i, Real.exp (P.feeReal r (g i) J w / (J + C.c))) +
      10 * C.unit r s * Real.log (Nat.card I)
  fee_wire {K R : Type} [Field K] {C : Tariff K} [C.Full]
      (P : Price Site C) (r : ℝ) [Fintype R]
      {J : ℝ} (hJ : 0 < J) (w : R → ℝ) :
    P.feeReal r (Gen.wire K R 0) J w =
      (J + C.c) * Real.log (∑ x, Real.exp (w x / (J + C.c)))
  fee_shift {K R : Type} [Field K] {C : Tariff K} [C.Full]
      (P : Price Site C) (r : ℝ) [Finite R]
      {g : Gen K R} (hg : g.tensor ≠ 0) (J : ℝ) (w : R → ℝ) (c : ℝ) :
    P.feeReal r (g.shift c) J w = P.feeReal r g J w + c
  fee_lower {K R I : Type} [Field K] {C : Tariff K} [C.Full]
      (P : Price Site C) (r : ℝ) [Fintype R] [Fintype I]
      {g : Gen K R} {l : R → I} (sees : g.Sees l)
      (hg : ∀ i, (g.rows (Subtype.val : {x // l x = i} → R)).Full)
      {s} (ig : g.In s) (q : I → ℝ) (hq : ∀ x, 0 < q (l x)) (sum : ∑ x, q (l x) = 1)
      {J : ℝ} (hJ : 0 < J) :
    (∑ i, q i * P.total r (g.rows (Subtype.val : {x // l x = i} → R))) ≤
      P.feeReal r g J (fun x => (J + C.c) * Real.log (q (l x))) +
        10 * C.unit r s * Real.log (Nat.card I)
  fee_upper {K R I : Type} [Field K] {C : Tariff K} [C.Full]
      (P : Price Site C) (r : ℝ) [Fintype R] [Fintype I]
      {g : Gen K R} {l : R → I} (sees : g.Sees l)
      (hg : ∀ i, (g.rows (Subtype.val : {x // l x = i} → R)).Full)
      {s} (ig : g.In s) (q : I → ℝ) (hq : ∀ x, 0 < q (l x)) (sum : ∑ x, q (l x) = 1)
      {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop,
      P.feeReal r g J (fun x => (J + C.c) * Real.log (q (l x))) ≤
        (∑ i, q i * P.total r (g.rows (Subtype.val : {x // l x = i} → R))) +
        10 * C.unit r s * Real.log (Nat.card I) + ε

namespace Price
export FeeAPI (fee_prod fee_concat fee_wire fee_shift fee_lower fee_upper)
end Price

end OAI.NumberTheory.HeckeWeil.T
