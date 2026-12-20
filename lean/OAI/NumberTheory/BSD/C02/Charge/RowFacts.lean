module

public import OAI.NumberTheory.BSD.C02.Charge.Rows

public section

namespace OAI.NumberTheory.BSD.C02.RingPrism

open scoped Pointwise

class RowFacts : Prop where
  col_nonneg {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Finite ι] (r : ι → P.Row M) (d : ι → ℝ) :
      0 ≤ P.col r d
  col_le_of_snapKer {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M]
      [Module P.R M] {ι : Type} [Finite ι] {ι' : Type} [Finite ι'] (r : ι → P.Row M)
      (d : ι → ℝ) (r' : ι' → P.Row M) (d' : ι' → ℝ)
      (h : ∀ t ∈ Set.Ico (0:ℝ) 1, P.snapKer r' d' t ≤ P.snapKer r d t) :
      P.col r d ≤ P.col r' d'
  col_mono {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Finite ι] (r : ι → P.Row M) (d d' : ι → ℝ)
      (h : ∀ i, (d i)⁺ ≤ (d' i)⁺) :
      P.col r d ≤ P.col r d'
  col_zero {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Finite ι] (r : ι → P.Row M) (d : ι → ℝ) (h : ∀ i, d i ≤ 0) :
      P.col r d = 0
  col_sub_le {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Fintype ι] (r : ι → P.Row M) (d d' : ι → ℝ) :
      P.col r d - P.col r d' ≤ ∑ i, (r i).k * ( (d i)⁺ - (d' i)⁺ )⁺
  col_abs_sub_le {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M]
      [Module P.R M] {ι : Type} [Fintype ι] (r : ι → P.Row M) (d d' : ι → ℝ) :
      |P.col r d - P.col r d'| ≤ ∑ i, (r i).k * |d i - d' i|
  col_continuous {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M]
      [Module P.R M] {ι : Type} [Finite ι] (r : ι → P.Row M) :
      Continuous (P.col r)
  col_discrete {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Finite ι] (r : ι → P.Row M) (n : ι → ℕ) :
      P.DLen ⊤ (P.rowKer r n) (P.col r (fun i => n i * P.μ))
  col_le_elim {p : Nat.Primes} (P : RingPrism p) {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Finite ι] {ι' : Type} [Finite ι'] (r : ι → P.Row M) (d : ι → ℝ)
      (r' : ι' → P.Row M) (d' : ι' → ℝ) :
      P.col r d ≤ P.col (Sum.elim r r') (Sum.elim d d')
  col_unitRows {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] (k : ℕ) (w : ℝ) :
      P.col (P.unitRows k) (fun _ : X => w) = (Nat.card X * (k : ℝ)) * w⁺
  col_shift {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type} [Finite ι]
      (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (hr : P.RowsBound r k)
      {w : ℝ} (hw : 0 ≤ w) :
      P.col (Sum.elim r (P.unitRows k))
          (Sum.elim (fun i => d i + w) (fun _ => w)) =
        P.col r d + (Nat.card X * (k : ℝ)) * w
  col_le_width {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type}
      [Finite ι] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (hr : P.RowsBound r k)
      {w : ℝ} (hw : 0 ≤ w) (hd : ∀ i, d i ≤ w) :
      P.col r d ≤ (Nat.card X * (k : ℝ)) * w
  col2_symm {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type} [Finite ι]
      {ι' : Type} [Finite ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (r' : ι' → P.Row
      (X → P.R)) (d' : ι' → ℝ) (hr : P.RowsBound r k) (hr' : P.RowsBound r' k) (w : ℝ) :
      P.col2 k r d r' d' w = P.col2 k r' d' r d (-w) + (Nat.card X * (k : ℝ)) * w
  colG_nonneg {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type} [Finite ι]
      {ι' : Type} [Finite ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (r' : ι' → P.Row
      (X → P.R)) (d' : ι' → ℝ) (hr : P.RowsBound r k) (hr' : P.RowsBound r' k) {w : ℝ}
      (hw : 0 ≤ w) :
      0 ≤ P.colG k r d r' d' w
  colG_self {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type} [Finite ι]
      (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (hr : P.RowsBound r k)
      {w : ℝ} (hw : 0 ≤ w) :
      P.colG k r d r d w = 0
  colG_antitone {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type}
      [Finite ι] {ι' : Type} [Finite ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ)
      (r' : ι' → P.Row (X → P.R)) (d' : ι' → ℝ) (hr : P.RowsBound r k)
      (hr' : P.RowsBound r' k) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) :
      P.colG k r d r' d' w ≤ P.colG k r d r' d' v
  colG_lip {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type} [Finite ι]
      {ι' : Type} [Finite ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (r' : ι' → P.Row
      (X → P.R)) (d' : ι' → ℝ) (hr : P.RowsBound r k) (hr' : P.RowsBound r' k) (v w : ℝ) :
      |P.colG k r d r' d' w - P.colG k r d r' d' v| ≤ (Nat.card X * (k : ℝ)) * |w-v|
  colG_lip_rows {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type}
      [Fintype ι] {ι' : Type} [Fintype ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ)
      (r' : ι' → P.Row (X → P.R)) (d' : ι' → ℝ) (g : ι → ℝ) (g' : ι' → ℝ) (w : ℝ) :
      |P.colG k r d r' d' w - P.colG k r g r' g' w| ≤
        (∑ i, (r i).k * |d i - g i|) + 2 * ∑ i, (r' i).k * |d' i - g' i|
  colG_zero {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type} [Finite ι]
      {ι' : Type} [Finite ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (r' : ι' → P.Row
      (X → P.R)) (d' : ι' → ℝ) (hr : P.RowsBound r k) (hr' : P.RowsBound r' k) {w : ℝ}
      (hw : 0 ≤ w) (hd : ∀ i, d i ≤ w) :
      P.colG k r d r' d' w = 0
  colG_discrete {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] {ι : Type}
      [Finite ι] {ι' : Type} [Finite ι'] (k : ℕ) (r : ι → P.Row (X → P.R)) (n : ι → ℕ)
      (r' : ι' → P.Row (X → P.R)) (n' : ι' → ℕ) (hr : P.RowsBound r k)
      (hr' : P.RowsBound r' k) (m : ℕ) :
      P.DLen ((P.u ^ m) • P.rowKer r' n') (P.rowKer r n)
        (P.colG k r (fun i => n i * P.μ) r' (fun i => n' i * P.μ) (m * P.μ))
  exists_rows {p : Nat.Primes} (P : RingPrism p) {X : Type} [Finite X] (k : ℕ) (n : ℕ)
      (U : Submodule P.R (X → P.R))
      (hU : P.rowKer (P.unitRows k) (fun _ : X => n) ≤ U) :
      ∃ (ι : Type) (_ : Finite ι) (r : ι → P.Row (X → P.R)),
        (∀ i, (r i).k = k) ∧ U = P.rowKer r (fun _ => n)

export RowFacts (
  col_nonneg
  col_le_of_snapKer
  col_mono
  col_zero
  col_sub_le
  col_abs_sub_le
  col_continuous
  col_discrete
  col_le_elim
  col_unitRows
  col_shift
  col_le_width
  col2_symm
  colG_nonneg
  colG_self
  colG_antitone
  colG_lip
  colG_lip_rows
  colG_zero
  colG_discrete
  exists_rows
)

end OAI.NumberTheory.BSD.C02.RingPrism
