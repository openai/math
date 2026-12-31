module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Euchre

/-!
# Solo-mode hypotheses and saturation

These inputs for a finer conclusion are separate from the ordinary Crown theorem.
That theorem gives arithmetic inequalities for a combined cargo. When the upper
bound matches, and we can count constituent mode weights summing to the same
number, diagram ranks too should match, even for individual modes. The goal is a
variant of the rank comparison and reconstruction in P9, in this project's
one-shot/variable precision setting.

* Each mode is an archimedean coefficient injecting into the archimedean
  coefficient of our cargo. Conveniently we can encode it by a rotor as
  well, with irrelevant p-part. It's intended to be the **realification** of
  a complex coefficient.
* The marker-count target per mode is four times its analytic order (for our
  doubled-scale comparison).
* The injections are split as real matrices, jointly.
* The evening of bounds we need concerns the numerical benchmarks only;
  `Ceiling` is intended to be deduced arithmetically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

variable {K : Type} [Group K] [TopologicalSpace K]
  {p : ℕ} [Fact p.Prime]
  {D I d : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

structure Mode (_c : Cargo K p D I d) (J : Type) where
  R : Rotor K p J
  C : Choir K d J
  order : ℕ
  ins : Matrix (D × I) J ℝ
  test : Matrix J (D × I) ℝ

variable {c : Cargo K p D I d}
  {J : Type} [Fintype J] [DecidableEq J]

structure Mode.Good (s : Mode c J) : Prop where
  sound : s.R.Sound
  lesser : s.R.Lesser c.q
  rate : s.R.rate = 1 / 2
  choir : s.C.Sound c.χ s.R.U
  rank : 4 * s.order ≤ s.C.rank
  intertwine (z) : c.R.X z * s.ins = s.ins * s.R.X z

def total {ι : Type} [Fintype ι] (m : ι → Mode c J) : ℕ := ∑ i, 4 * (m i).order

structure Solos {ι : Type} [DecidableEq ι] (m : ι → Mode c J) : Prop where
  good (i) : (m i).Good
  split (i j) : (m i).test * (m j).ins = if i = j then 1 else 0

open CMP Filter

/-- If the Tate tests match, then `2*rate` after shaving the reflected rank
is at most κ. Intended κ is four times the total of the individual orders. -/
def Ceiling (c : Cargo K p D I d) (t : Toy 2) (u : Toy p) (r κ : ℕ) : Prop :=
  ∀ (E : Point) (W : Nominal E.R) (B : Album W) (b : ℕ → ℝ), B.Checked b →
    B.Benchmark 2 → B.Benchmark p →
    ∀ᶠ S in atTop, ∀ x y z, B.Throws S t.ink x → B.Throws S u.ink y →
      B.Throws S c.ink z → (x = 0 → y = 0) → 2 * (z - r) ≤ κ

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
