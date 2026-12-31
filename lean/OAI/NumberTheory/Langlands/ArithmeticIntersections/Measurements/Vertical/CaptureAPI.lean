module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Means

/-!
# Capturing frequency projections

Uniform **prefixes**, before asking for the final upgrade of a polynomial.
Stocks include all records; offset normalizes bill to that of the records,
within tolerance. Prefixes carry signals, which must have the interpretation
of the prescribed frequency projections in any world using them.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable {M V : Type}

/-- Base kit to record. -/
def ledger (c : LocalScene p N) (t : ℝ) (f : L → M) :=
  (Kit.empty : Kit c.s p N L).add (slate (0,t) f)

/-- Witness kit, with a view on certain signals and normalizing offset. -/
structure Capture (c : LocalScene p N) (L V : Type) where
  K : Kit c.s p N L
  x : V → Signal p L
  offset : ℝ

namespace Capture

variable {c : LocalScene p N} (z : Capture c L V)

def pull (f : L' → L) : Capture c L' V :=
  ⟨z.K.pull f,fun j => z.x j ∘ f,z.offset⟩

def shift (t : ℝ) : Capture c L V :=
  ⟨z.K.shift t,z.x,z.offset⟩

def rename (e : Equiv.Perm Var) : Capture c L V :=
  ⟨z.K.rename e,fun j l => MvPolynomial.rename e (z.x j l),z.offset⟩

/-- Transport to another time and relabel; permit fresh oscillator names. -/
def place (t : ℝ) (f : L' → L) (e : Equiv.Perm Var) : Capture c L' V :=
  ((z.shift t).pull f).rename e

/-- Validity at sample scale. The witness captures the record's bill
exactly up to tolerance, in the robust sense. -/
structure Valid [Finite L] (t : ℝ) (f : L → M) (n : ℕ) : Prop where
  bounded : Bounded c 1 (ledger c t f) z.K z.offset (z.offset + 1 / (n+1 : ℝ))
  live : ∀ j, z.K.Live t (z.x j)

end Capture

section
variable [RawLaw] [Assembly.Theorem]

/-- An atlas of prefixes to capture projections, across all local scenes. -/
structure Atlas [Nontrivial N] [Finite M] (p : ℕ) [Fact p.Prime]
    (a : Apt N) (bit : V → Set M) (cut : V → Cell Plane) where
  page (c : LocalScene p N) (n : ℕ) : Capture c M V
  valid (c n) : (page c n).Valid 0 id n
  printed (c n) : Printed c (page c n).K
  accurate {L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
      [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ} {w : World D}
      (t : ℝ) (f : L → M) (e : Perms Ω) {m : Ω → ℕ} (hm : Tendsto m D.U atTop) :
    let z := fun n => (page (D.c n) (m n)).place t (f ∘ κ n) (e n)
    (∀ᶠ n in D.U, (z n).K.Sub (w.k n)) →
    ∀ j, w.Means t (fun n => (z n).x j)
      ((D.model.cuts w t a).proj (cut j) (D.model.bit w t (f ⁻¹' bit j)))
end

class CaptureAPI [RawLaw] [Assembly.Theorem] : Prop where
  capture {N M V : Type} [Nontrivial N] [Finite M] [Finite V] (p : ℕ) [Fact p.Prime]
    (a : Apt N) (bit : V → Set M) {cut}
    (hc : ∀ j, Cell.CompactVert (cut j)) : Nonempty (Atlas p a bit cut)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
