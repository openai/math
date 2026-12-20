module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Base

/-!
# Input for specialization of tower modules

`Germ` gives row recipes: for each level, one has unary and
pair actions on ordinary lines. `Germ.Good` requires:

* Algebraic properties at each row (everywhere).
* Numerical properties (degrees and slope bounds) for
  selected lines at growing level n. For a vertical equation
  the translation may change with row; here an abstract
  sampling function `r` takes a global translation to a row
  translation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open scoped Quaternion

variable {Z Z' : Type*}

/-- Change parameters and row translation. -/
def Setting.remap (ρ : Setting Z') (ψ : ℍˣ → ℍˣ) (r : Z' → Z) : Setting Z :=
  match ρ with
  | .hor q => .hor (ψ q)
  | .vert q t => .vert (ψ q) (r t)

namespace CalBase

open Coh Filter Topology

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {c : CalBase D a I Z}

/-- Row data. -/
structure Germ (c : CalBase D a I Z) (κ : Type*) where
  v : I → QCol (Fin a)
  n : κ → ℕ
  unary : κ → Setting Z → D.LineAction c.X
  pair : κ → Setting Z → Setting Z → D.LineAction c.P

namespace Germ

variable {κ : Type*} (p : c.Germ κ) (r : κ → Z' → Z)

def reading (s : Z' → ℍ) (ρ : Setting Z') (i : I) : QCol (Fin a) :=
  p.v i * QMat.scalar (ρ.val s)

open Classical in
def basisTest (k : κ) (i : I) : I → ℤ := Pi.single i (p.n k)

def unaryRow (ρ : Setting Z') (k : κ) : D.LineAction c.X :=
  p.unary k (ρ.remap id (r k))

def pairRow (ρ τ : Setting Z') (k : κ) : D.LineAction c.P :=
  p.pair k (ρ.remap id (r k)) (τ.remap id (r k))

structure Good [D.C.Linear KB] (H : Ultrafilter κ) (s : Z' → ℍ) : Prop where
  basis : Function.Bijective fun x : I → ℝ => ∑ i, x i • p.v i
  pos (k) : 0 < p.n k
  level (m : ℕ) : 0 < m → ∀ᶠ k in H, m ∣ p.n k
  ex (k ρ) : (p.unary k ρ).Ex
  lin (k ρ) : (p.unary k ρ).Linear
  neutral (k ρ) : D.Neutral ((p.unary k ρ).obj 0)
  rank (k ρ l) : D.r ((p.unary k ρ).obj l) = 1
  ex_pair (k ρ τ) : (p.pair k ρ τ).Ex
  lin_pair (k ρ τ) : (p.pair k ρ τ).Linear
  rank_pair (k ρ τ l) : D.r ((p.pair k ρ τ).obj l) = 1
  product (k ρ τ) : ∃ γ,
    (p.pair k ρ τ).Product c.left c.right (p.unary k ρ) (p.unary k τ) γ
  unary (ρ i) : Tendsto
    (fun k => D.d ((p.unaryRow r ρ k).obj (c.unaryLine (p.basisTest k i))))
    H (𝓝 (‖p.reading s ρ i‖ ^ 2))
  pair (ρ τ i j) : Tendsto
    (fun k => D.d ((p.pairRow r ρ τ k).obj (c.pairLine (p.basisTest k i) (p.basisTest k j))))
    H (𝓝 (‖p.reading s ρ i + p.reading s τ j‖ ^ 2))
  slopes (ρ i) (m : ℕ) : ∃ b, ∀ᶠ k in H,
    (D.slope ((p.unaryRow r ρ k).obj (c.unaryLine (m • p.basisTest k i)))).call b = 0 ∧
    (D.slope ((p.unaryRow r ρ k).obj (-c.unaryLine (m • p.basisTest k i)))).put (-b) = 0

end Germ
end CalBase
end OAI.NumberTheory.BSD.RADCOM.C12
