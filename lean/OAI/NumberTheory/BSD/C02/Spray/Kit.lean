module

public import OAI.NumberTheory.BSD.C02.Spray.Prize
public import OAI.NumberTheory.BSD.C02.Spray.Read
public import OAI.NumberTheory.BSD.C02.Pair.Defs

/-!
Interface between the raw price formulas and the abstract local construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter

def Catalog.bare (S : Type) : Catalog S where
  kind := Empty
  alphabet := Empty.elim
  site := Empty.elim

variable {I : Type 1} {K : Type} [Field K] [CharZero K]
variable {c : Canvas I K} [c.toAtmos.Air] {D : Catalog Arena2}

/-- Pairing compatible with ink prices. `B.q` uses ink `hi j` at distance `j` and
`low` uses a single ink `lo`. -/
structure Sprayer (lo : Ink c D) (hi : ℝ → Ink c D) where
  L : Read c.toAtmos (Catalog.bare Arena2)
  R : Read c.toAtmos D
  B : Bilateral L.P R.P
  [sound : B.Sound]

  low {r A} : ℝ → L.P.T 1 A → R.P.T r A → EReal

  low_emit {j : ℝ} (hj : 0 < j) (r : Rack D) {A}
      (x : Mist c.U K 1 A) (y : Mist c.U K r.slot A) :
    low j (L.emit 1 x) (R.emit r y) = Cost.stB (lo.prize r j x y)
  q_emit {j : ℝ} (hj : 0 < j) (r : Rack D) {A}
      (x : Mist c.U K 1 A) (y : Mist c.U K r.slot A) :
    B.q j (L.emit 1 x) (R.emit r y) = Cost.stB ((hi j).prize r j x y)

  q_ordinary {j : ℝ} (hj : 0 < j) {A} (x y : Mist c.U K 1 A) :
    B.q j (L.emit 1 x) (R.emit 1 y) = Cost.stB (Cost.mkB c.U (c.reward j x y))

  low_le {j : ℝ} (hj : 0 < j) {r A} (x : L.P.T 1 A) (y : R.P.T r A) :
    low j x y ≤ B.q j x y
  low_ordinary {j : ℝ} (hj : 0 < j) {A} (x : L.P.T 1 A) (y : R.P.T 1 A) :
    low j x y = B.q j x y
  low_origin {j : ℝ} (hj : 0 < j) {A} (x : L.P.T 1 A) (r) :
    low j x (R.P.o r A) = B.q j x (R.P.o 1 A)
  low_mono {j : ℝ} (hj : 0 < j) {r A} (x : L.P.T 1 A) :
    Monotone (low (r := r) j x)
  low_shift {j : ℝ} (hj : 0 < j) {r A} (x : L.P.T 1 A) (y : R.P.T r A) (s) :
    low j x (R.P.shift y s) = low j x y + (s : ℝ)

  low_split {j : ℝ} (hj : 0 < j) {r A} (x : L.P.T 1 A) (y : R.P.T r A) :
    B.q (j/2) x (R.P.o 1 A) ≠ ⊤ → low (j/2) (L.P.o 1 A) y ≠ ⊤ →
    low j x y ≤ B.q (j/2) x (R.P.o 1 A) + low (j/2) (L.P.o 1 A) y

  gen_compare (r : Rack D) {A b} {y : Mist c.U K r.slot A} :
    y.Compare c.toAtmos b → B.Gen (R.emit r y)
  low_compare {j : ℝ} (hj : 0 < j) (r : Rack D)
      {A b} (hb : 0 ≤ b) {y : Mist c.U K r.slot A}
      (hy : y.Compare c.toAtmos b) :
    (B.v (R.emit r y) : EReal) ≤ low j (L.P.o 1 A) (R.emit r y) ∧
    low j (L.P.o 1 A) (R.emit r y) ≤ (B.v (R.emit r y) + 8*b^2/j : ℝ)

  q_gap_compare {j : ℝ} (hj : 0 < j) (r : Rack D)
      {A b} (hb : 0 ≤ b) {y : Mist c.U K r.slot A}
      (hy : y.Compare c.toAtmos b) (x : L.P.T 1 A) :
    B.q j x (R.emit r y) ≤ low j x (R.emit r y) +
      (512 * Fintype.card r.Pos * b^2 / j : ℝ)

  normalize {j : ℝ} (hj : 0 < j) {A} (x : Mist c.U K 1 A)
      (hx : ∀ᶠ i in c.U, (x i).val ≠ 0) :
    ∃ s : I → ℝ, B.Q j (L.P.o 1 A) (R.emit 1 (x.shift s)) = 1

attribute [instance] Sprayer.sound

end OAI.NumberTheory.BSD.C02
