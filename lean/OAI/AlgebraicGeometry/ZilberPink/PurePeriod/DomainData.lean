module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs

/-!
# Inputs to pure descent: domain

Intermediate interface for pure descent (Zilber–Pink, §P in our setting). Analytic stage data. Properties brought in from
domains work.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

/-- Domain data for pure descent. -/
structure PureDomain where
  /-- Indexing the ambient representation. -/
  n : Type
  [dec : DecidableEq n]
  [fin : Fintype n]
  [nonempty : Nonempty n]

  D : Type
  [topD : TopologicalSpace D]
  [plots : Plots D]
  [t2 : T2Space D]
  [simply : SimplyConnectedSpace D]
  o : D
  cm : Set D

  /-- Acting group (over ℝ). -/
  G : Type
  [grp : Group G]
  [topG : TopologicalSpace G]
  [topgrp : IsTopologicalGroup G]
  [act : MulAction G D]
  /-- Rational acting group. -/
  H : Subgroup G
  r : G →* Matrix n n ℂ
  B : Spec.Pairing n
  F : D → Spec.Filtration n

  cont (x : D) : Continuous (fun g : G => g • x)
  hol (g : G) (x : D) : HolAt (fun y => g • y) x
  trans (x y : D) : ∃ g ∈ connectedComponent (1 : G), g • x = y
  dense : connectedComponent (1 : G) ⊆ closure (H : Set G)
  continuous : Continuous r
  compact (C : ℝ) : IsCompact {g : G | ‖r g‖ ≤ C ∧ ‖r (g⁻¹)‖ ≤ C}
  r_rat (g) : g ∈ H → Groups.IsRationalPoint ℚ (r g)

  -- Elliptic rigidity inputs.
  powers (g) : g ∈ H → ∃ k : ℕ, 0 < k ∧ g ^ k ∈ connectedComponent (1 : G)
  span : Submodule.span ℂ (r '' connectedComponent (1 : G)) = ⊤
  elliptic : ∃ h : H, ∀ᶠ g : H in 𝓝 h, ∃ x : D, g.val • x = x

  isom (g) : B.Isom (r g)
  B_rat : B.IsRat
  pure_F (x) : B.Pure (F x)
  eqvt (g : G) (x) : F (g • x) = Spec.push (r g) (F x)
  horiz {I : Type} [Fintype I] (f : (I → ℂ) → D) (z) :
    HolAt f z → OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (F ∘ f) z
  fibers (w) : (F ⁻¹' {w}).Finite

  cm_ne : cm.Nonempty
  cm_stable (g) : g ∈ H → MapsTo (fun x => g • x) cm cm
  /-- The centralizer of the rational stabilizer preserves the filtration. -/
  cm_centralizer (x) (hx : x ∈ cm) (b : Matrix n n ℂ) :
    (∀ g ∈ H, g • x = x → Commute (r g) b) → ∀ p v, v ∈ F x p → b *ᵥ v ∈ F x p

attribute [instance] PureDomain.dec PureDomain.fin PureDomain.nonempty PureDomain.topD PureDomain.plots
  PureDomain.t2 PureDomain.simply PureDomain.grp PureDomain.topG PureDomain.topgrp PureDomain.act

namespace PureDomain

variable (s : PureDomain)

def size (g : s.G) : ℝ := 2 + ‖s.r g‖ + ‖s.r (g⁻¹)‖

/-- Moderate growth. -/
def Mod {V : Type} [Norm V] (f : s.D → V) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ g : s.G, ‖f (g • s.o)‖ ≤ C * s.size g ^ N

end PureDomain

/-- A Plücker-type line giving the flag. -/
structure FlagLine (s : PureDomain) where
  m : Type
  [dec : DecidableEq m]
  [fin : Fintype m]
  R : Matrix s.n s.n ℂ →* Matrix m m ℂ
  regular : Groups.Regular R
  rational : Groups.EquivariantOver qbar R
  homogeneous : ∃ d : ℕ, ∀ (c : ℂ) (A), R (c • A) = c ^ d • R A

  flagSpace : Spec.Filtration s.n → Submodule ℂ (m → ℂ)
  rank : Module.finrank ℂ (flagSpace (s.F s.o)) = 1
  push (A) : IsUnit A → flagSpace (Spec.push A (s.F s.o)) =
    (flagSpace (s.F s.o)).map (R A).mulVecLin

  /-- Recover filtration by contractions. -/
  code (p) : ∃ K : Set (Matrix s.n m ℂ), (∀ k ∈ K, Groups.IsRationalPoint qbar k) ∧
    ∀ A, IsUnit A →
      let F := Spec.push A (s.F s.o)
      ∀ v ∈ flagSpace F, v ≠ 0 → Submodule.span ℂ ((fun k => k *ᵥ v) '' K) = F p

  cm (x) : x ∈ s.cm → Groups.DefinedOver qbar (flagSpace (s.F x) : Set (m → ℂ))

attribute [instance] FlagLine.dec FlagLine.fin

variable {s : PureDomain}

namespace FlagLine

variable (L : FlagLine s)

abbrev line (x : s.D) := L.flagSpace (s.F x)

/-- Moderate holomorphic automorphic sections. -/
structure Form (Γ : Subgroup s.G) (f : s.D → (L.m → ℂ)) : Prop where
  mem (x) : f x ∈ L.line x
  eqvt (g) : g ∈ Γ → ∀ x, f (g • x) = L.R (s.r g) *ᵥ f x
  hol (x) : HolAt f x
  moderate : s.Mod f

/-- Vector valued version. -/
structure VForm (Γ : Subgroup s.G) (f : s.D → Matrix s.n L.m ℂ) : Prop where
  row (x i) : f x i ∈ L.line x
  eqvt (g) : g ∈ Γ → ∀ x, f (g • x) = s.r g * f x * (L.R (s.r g))ᵀ
  hol (x i j) : HolAt (fun y => f y i j) x
  moderate : s.Mod f

/-- Nonvanishing locus of section space. -/
def Has (Γ : Subgroup s.G) (x : s.D) : Prop :=
  ∃ f, L.Form Γ f ∧ f x ≠ 0

/-- OAI.NumberTheory.Transcendence.MumfordTate-sided separation. -/
def Sep (Γ : Subgroup s.G) (x y : s.D) : Prop :=
  ∃ f, L.Form Γ f ∧ f x ≠ 0 ∧ f y = 0

end FlagLine

/-- Point-separation and generation input for Γ. The last condition is to
ensure we can pass to a single lamp for all pairs by Noetherianity (e.g.,
by taking successive squares). -/
def SeparatingForms (s : PureDomain) (Γ : Subgroup s.G) : Prop :=
  (∃ (L : FlagLine s), ∃ f, L.VForm Γ f ∧ ∃ x, f x ≠ 0) ∧
  ∃ L : ℕ → FlagLine s,
    (∀ x, ∃ n, (L n).Has Γ x) ∧
    (∀ x y, (∀ g ∈ Γ, g • x ≠ y) → ∃ n, (L n).Sep Γ x y) ∧
    (∀ n x, (L n).Has Γ x → (L (n+1)).Has Γ x) ∧
    (∀ n x y, (L n).Sep Γ x y → (L (n+1)).Sep Γ x y)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
