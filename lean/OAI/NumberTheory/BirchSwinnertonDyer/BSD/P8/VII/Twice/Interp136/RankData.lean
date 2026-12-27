module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Forms

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136


/-- Raw pair-chart data over `ℚ`. -/
structure MyPt where
  s : ℚ
  t : ℚ
  a : ℚ
  b : ℚ

def step (p : MyPt) : MyPt :=
  let c := (1 - p.b) / p.t
  let l := p.a - p.s * c
  let s := c * c - p.s
  let t := (1 - 2 * l) / p.t
  ⟨s, t, -(l + c * s), c * t - 1⟩

/-- Samples to represent `(n+3)P`, `0 ≤ n ≤ 97`. -/
def sample : ℕ → MyPt
| 0 => ⟨9 / 64, 5 / 8, -283 / 512, -49 / 64⟩
| n + 1 => step (sample n)

def k (p : MyPt) : Fin 4 → ℚ :=
  ![1, p.s, p.t, p.a ^ 2 - p.s ^ 3 + p.s * p.t - p.s - 1]

abbrev Mon := Fin 4 × Fin 4 × Fin 4 × Fin 4

abbrev keyOK (m : Mon) : Prop :=
  m.1 ≤ m.2.1 ∧ m.2.1 ≤ m.2.2.1 ∧ m.2.2.1 ≤ m.2.2.2 ∧ m ≠ (1, 1, 3, 3)

abbrev Key := {m : Mon // keyOK m}

variable {R : Type} [CommRing R]

def mono (x : Fin 4 → R) (m : Mon) : R :=
  x m.1 * x m.2.1 * x m.2.2.1 * x m.2.2.2

noncomputable def eval [Algebra ℚ R] (q : Key → ℚ) (x : Fin 4 → R) : R :=
  ∑ m : Key, algebraMap ℚ R (q m) * mono x m.val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136
