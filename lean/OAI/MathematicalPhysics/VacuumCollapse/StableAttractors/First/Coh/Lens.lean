module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Frozen plane assertions

Our local comparison using a smooth off-shell response z. It models
the short-range piece of the quadratic correction Z for purposes of
the coherence estimate ([V] D6). We must choose the mass M first,
then for any field meeting the plane test find a good z.
We also record a parity test for use in the cap.

These are pointwise estimates; we will apply them to waves with a
small error in spatial L².

Also formulate `Freeze.Focused`, a condition to check at symbol level;
the frozen plane calculus transfers to field level as needed above.
Symbolic formulas use wavelength frequencies (physical covector
multiplied by `len x / freq`); mass symbol uses ordinary scaled
frequencies (physical covector multiplied by `len x`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Stat
attribute [local instance] Run.curr

@[expose] public section

variable [Run]
variable {J : ℋ Type} [∀ [Cur], Fintype J]

/-! ## Field assertions -/

abbrev One (lo hi : ℝ) (m : Mode) (e : ℝ) (f : ℋ (J → Met)) :=
  Price lo hi m e (fun (_ : Unit) j (_ : Unit) => f j)

abbrev Two (lo hi : ℝ) (m : Mode) (e : ℝ) (f : ℋ (J → J → Met)) :=
  Price lo hi m e (fun (_ : Unit) => f)

/-- First-chaos cubic formula including both ways of contracting with
the quadratic response (in application to second-chaos coefficients). -/
def cubicSource {I : Type} [Fintype I] (c : Cell) (M : MOp) (a : I → Met)
    (z : I → I → Met) (j : I) : Met :=
  (∑ i, ((3 : ℝ) • Tay.Top c.g (a i) (a i) (a j) +
      (4 : ℝ) • Tay.Qop c.g (a i) (z i j))) - M (a j)

def hiI [Trial] : MOp := LinearMap.id - DSS.loPass (freq ^ Iexp)

/-- Off-shell estimates. In particular the cubic is coherent to better than -1. -/
structure Coherent (c : ℋ Cell) (M : ℋ MOp) (a : ℋ (J → Met)) (m : Mode)
    (z : ℋ (J → J → Met)) : Prop where
  size : Two Iexp 1 m (-1.99) z
  eqn : Two Iexp 1 m (-2e-9) (fun i j =>
    Tay.Lop c.g c.g (z i j) + hiI (Tay.Qop c.g (a i) (a j)))
  contract : One 0 1 m (-1 - 1e-9) (cubicSource c M a z)

/-- Either identity or a regular even mass. -/
def Simple (C : ℋ MOp) : Prop :=
  Ev (C = LinearMap.id) ∨ ∃ b : ℋ Mass.Box, Mass.Good b ∧ Mass.Represents b C

/-- Derivative paired against a wave transformed by an even multiplier. -/
def Parity (a : ℋ (J → Met)) : Prop :=
  ∀ (C : ℋ MOp), Simple C → ∀ (i u v w t : Fin 4) (x : ℋ (X 4)),
    N.Bd (-1 - 1e-9)
      (∑ j, Tay.jetop x (a j) (.one i, u, v) * C (a j) x w t)

/-- Wave array meeting the plane test. -/
structure Clear (c : ℋ Cell) {I : ℋ Type} [∀ [Cur], Fintype I]
    (a : ℋ (I × Bool → Met)) : Prop where
  size : One 1 1 .sup (-1) a
  test (x : ℋ (X 4)) : Ev (x ≠ 0) →
    ∃ U qs, PlaneList.Test N (spectrum c) x (fun j => freq • a j) U qs

/-- Criterion on the mass. -/
def Lens (c : ℋ Cell) (M : ℋ MOp) : Prop :=
  ∀ {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I],
    Few N (I × Bool) → ∀ a : ℋ (I × Bool → Met), Clear c a →
      Parity a ∧ ∃ z, Coherent c M a .sup z

end

namespace Freeze
open scoped Dominance

@[expose] public section

open Mass

/-! ## Symbolic interface between angular integrals and plane computations -/

section
variable {I : Type} (s : Spectrum) (x : X 4) (q : PlaneList I)

def sign {α : Type} [Neg α] (b : Bool) (k : α) : α := if b then -k else k

/-- Signed frequency from a plane list. -/
def wave (j : I × Bool) : X 4 := sign j.2 (s.k x (q.xi j.1))

/-- Real matrix amplitude from a plane list (both signs). -/
def pol (j : I × Bool) : Mat 4 := q.amp j.1 • s.pol x (q.xi j.1) (q.pol j.1)

/-- Multiply a matrix-valued symbol by a matrix polarization. -/
def apply (a : Box) (x k : X 4) (p : Mat 4) : Mat 4 :=
  fun i j => ∑ r : Index, a (i, j) r (x, k) * p r.1 r.2

variable [Trial]

/-- Low-pass symbol in `hiI`, in wavelength frequencies. -/
def low (k : X 4) : ℝ := DSS.bump (len (freq • k) / freq ^ Iexp)

variable (g : Mat 4)

/-- Leading drive after the high-pass filter. -/
def drive (l : X 4) (r : Mat 4) (k : X 4) (p : Mat 4) : Mat 4 :=
  (1 - low (l+k)) • Tay.qsym g l r k p

end

section
variable [Trial] (g : Mat 4) (b : Box) (x l : X 4) (r : Mat 4) (k : X 4) (p : Mat 4)

/-- Approximate off-shell response, with auxiliary symbol b (scaled frequency). -/
def response : Mat 4 := apply b x (l+k) (drive g l r k p)

def defect : Mat 4 :=
  Tay.lsym g (l+k) (response g b x l r k p) + drive g l r k p

/-- Cubic source before mass subtraction; contracted leg l. -/
def loop : Mat 4 :=
  (3 : ℝ) • Tay.tsym g (-l) r l r k p +
  (4 : ℝ) • Tay.qsym g (-l) r (l+k) (response g b x l r k p)

end

variable [Run]

/-- Symbol in wavelength frequencies. Compact; very mild derivative costs. -/
structure Tame (σ : ℝ) (a : ℋ (PDO.Symb 4 ℝ)) : Prop where
  sym (z : ℋ (X 4 × X 4)) (hz : Ev (z.1 ≠ 0)) :
    N.g.Sym ⊤ a z
      (Sum.elim (fun _ => freq ^ σ / len z.1) (fun _ => freq ^ σ)) (freq ^ σ)
  upper (z : ℋ (X 4 × X 4)) (hz : Ev (z.1 ≠ 0)) (ha : Ev (a z ≠ 0)) : N.Bd σ z.2
  even : Ev (∀ x, x ≠ 0 → ∀ k, a (x, -k) = a (x, k))

abbrev small : ℝ := 1e-6

/-- A mass and auxiliary symbol suitable for the D6 cancellation.
The two estimates concern the leading off-shell equation and cubic
contraction, on arbitrary good quadrature lists. -/
structure Focused (c : ℋ Cell) (m b : ℋ Box) : Prop where
  tame (p r : Index) : Tame small (b p r)
  lower (p r : Index) (z : ℋ (X 4 × X 4)) (hz : Ev (z.1 ≠ 0))
    (hn : Ev (b p r z ≠ 0)) : N.Lo (-small) z.2
  echo (p r : Index) : Ev (DSS.echoSym per (entry b p r))
  balance {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    {x : ℋ (X 4)} {q : ℋ (PlaneList I)}
    {U : ℋ (I × Bool → I × Bool → ℂ)} {a : ℋ (I × Bool → Met)}
    (hx : Ev (x ≠ 0)) (ht : PlaneList.Test N (spectrum c) x a U q) :
    let k : ℋ _ := wave (spectrum c) x q
    let p : ℋ _ := pol (spectrum c) x q
    N.Bd 0 (rss p) →
    N.Bd (-2e-9) (rss fun ij : (I × Bool) × (I × Bool) =>
      defect (c.g x) b x (k ij.1) (p ij.1) (k ij.2) (p ij.2)) ∧
    N.Bd (-1e-9) (rss fun j =>
      (∑ i, loop (c.g x) b x (k i) (p i) (k j) (p j)) -
      apply m x (freq • k j) (p j))

end

/-! ### Dominance facts shared by frozen plane calculations -/

variable [Run]

public lemma power_info : N.Mag 1 freq ∧ Ev (0 < freq) ∧ Ev (1 ≤ freq) :=
  ⟨N.val_mag, Ev.all N.pos, Ev.all one_lt_freq.le⟩

public lemma sizes {d : ℕ} (ξ : ℋ (X d)) :
    N.g.Dom (len ξ) ‖ξ‖ ∧ N.g.Dom ξ (len ξ) ∧ Ev (0 ≤ len ξ) := by
  refine ⟨?_, ?_, Ev.all (len_nonneg _)⟩ <;>
    dominance! [Ev.all (norm_le_len ξ), Ev.all (len_le ξ)]

end Freeze

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh
