module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Tube coordinates and size constants

Tube points `x : X 4` are ordered **label, transverse pair, ray parameter**,
also referred to as (u,x₁,x₂,t). Waist t=0.

`Span` describes all scales and extents that are held fixed throughout a
tube solve and in comparisons/restrictions/variations. In particular, it has
no final time, nor does it fix the derivative cap `R` used in an estimate.

One important distinction: the central ray of the *wire* goes across
the tube along a curve parametrized by u. The rays parametrized by
t here are the *rulings*.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

/-- Index of transverse coordinate. -/
def tx (i : Fin 2) : Fin 4 := i.castSucc.succ

/-- Transverse coordinates in the tube chart. -/
def xx (x : X 4) : X 2 := fun i => x (tx i)

/-- Assemble a covector or point in tube coordinate order. -/
def ixt {α : Type*} (u : α) (x : Fin 2 → α) (t : α) : Fin 4 → α :=
  Fin.cons u (Fin.snoc x t)

/-- Bookkeeping shared by tube geometry and the inner lemma. `ℓ` waist
width, `B` diffraction, `R0` base cap, `r` shutter width, `lo` starting time,
`κ`, `m`, `α` from station rates. -/
structure Span where
  lo : ℝ
  ℓ : ℝ
  B : ℝ
  R0 : ℝ
  r : ℝ
  κ : ℝ
  m : ℝ
  α : X 2

namespace Span

variable (s : Span)

/-- Wavelength scale. -/
def lam : ℝ := s.B * s.ℓ ^ 2

/-- Width of a tube. Much broader than the radiation concentrated at its core. -/
def width : ℝ := s.R0 ^ (-0.1 : ℝ)

def d (t : ℝ) : ℝ := Real.exp (s.κ * t)

/-- Parabolic transverse scale in direction `i`. -/
def ti (t : ℝ) (i : Fin 2) : ℝ := s.d t ^ (0.5 - s.α i)

def Cross (x : X 4) : Prop := |x 0| ≤ 8 * s.r ∧ ‖xx x‖ ≤ s.width

def Box (hi : ℝ) : Set (X 4) :=
  {x | s.Cross x ∧ s.lo ≤ x 3 ∧ x 3 ≤ hi}

end Span

/-- Time through a narrower final level (the standard `n` can be arbitrarily large).
In particular leaves smaller margins to spare. -/
def InTime (s : ℋ Span) (hi t : ℋ ℝ) : Prop :=
  ∃ n : ℕ, Ev (s.lo ≤ t ∧ t ≤ hi - s.width / (↑n + 1))

def InTube (s : ℋ Span) (hi : ℋ ℝ) (x : ℋ (X 4)) : Prop :=
  Ev (s.Cross x) ∧ InTime s hi (x 3)

/-- Hierarchy margins for the inner lemma, with working derivative cap `R`. -/
structure GoodSpan (K : Scale) (s : ℋ Span) (R : ℋ ℝ) : Prop where
  lo_small : K.Bd 0 s.lo
  lo_deep : K.Negl (s.d s.lo)
  m_bound : ordinary.Dom s.m 1
  m_large : Ev (10 ^ 10 ≤ s.m)
  κ_bound : ordinary.Dom s.κ 1
  κ_lower : ∃ c : ℝ, 0 < c ∧ Ev (c ≤ s.κ)
  α_mem : Ev (∀ i, s.α i ∈ Set.Icc 0 0.1)
  pos : Ev (0 < s.r ∧ 1 < s.B ∧ 1 < s.R0 ∧ 1 < R ∧ 0 < s.ℓ)
  r_small : ¬ K.Lo 0 s.r
  ℓ_inv : K.Modt s.ℓ⁻¹
  sep1 : Ev (s.r⁻¹ ^ (10 ^ 50 : ℝ) ≤ s.B)
  sep2 : Ev (s.B ^ (10 ^ 50 : ℝ) ≤ s.R0)
  sep3 : Ev (s.R0 ^ (10 ^ 50 : ℝ) ≤ R)
  sep4 : Ev (R ^ (10 ^ 50 : ℝ) ≤ s.ℓ⁻¹)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
