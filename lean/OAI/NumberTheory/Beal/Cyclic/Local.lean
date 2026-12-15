module

public import OAI.NumberTheory.Beal.Cyclic.Cover
public import OAI.NumberTheory.Beal.Jets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

/-- Value of discriminating integer n. -/
def wild (s : Shape) (p : ℕ) : ℝ := if p = s.n then 1 else 0

/-- Value of determinant. -/
def vd (s : Shape) (p : ℕ) : ℝ :=
  match s with
  | .square => s.wild p
  | .hex => s.wild p / 2

/-- Value of content of a flag row (cyclic matrix at flag root). -/
def vf (s : Shape) (p : ℕ) (short : Bool) : ℝ :=
  if short then s.vd p else if s = .square then s.vd p / 2 else 0

/-- Depth in flag coordinates. -/
def depth (s : Shape) (p : ℕ) (short : Bool) (m : ℝ) : ℝ :=
  m - s.wild p + s.vd p - 2 * s.vf p short

/-- Active sign: short flags near +1. -/
def ε {R : Type*} [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

/-- Weight estimate per unit in jet parameters c,d. -/
def score (q σ c d : ℝ) : ℝ :=
  2 * (exp (-σ / 2) * sqrt q * sqrt (d * (2*c - d)) - c) / (q - 1)

/-- Local estimates available in cyclic height inequality. -/
inductive Local (s : Shape) (p : Nat.Primes) (q : ℝ) (x : PadicAlgCl p.val) (gain : ℝ) : Prop where
  | inactive {m D : ℝ} (h : JExact x m (m - D)) (hD : 0 ≤ D)
      (hg : gain ≤ min (-s.vd p.val)
        (s.vd p.val - s.wild p.val - D + |m|/s.n))
  | active (short : Bool) {m : ℝ} (c d : ℝ)
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hc : c ≤ s.depth p.val short m)
      (hd : d ≤ s.depth p.val short m - 1)
      (hd0 : 0 ≤ d)
      (hdc : d ≤ c)
      (hg : gain ≤ 2 * s.vf p.val short + score q (s.weightLog short) c d)
  | light (short : Bool) {m : ℝ}
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hg : gain ≤ 2 * s.vf p.val short + min 0 (s.depth p.val short m - 1))

theorem Local.mono {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {g g' : ℝ}
    (h : Local s p q x g) (hle : g' ≤ g) : Local s p q x g' := by
  cases h with
  | inactive h hd hg => exact .inactive h hd (hle.trans hg)
  | active b c d h hm hc hd hd₀ hdc hg =>
      exact .active b c d h hm hc hd hd₀ hdc (hle.trans hg)
  | light b h hm hg => exact .light b h hm (hle.trans hg)

end OAI.NumberTheory.Beal.Cyclic.Shape
