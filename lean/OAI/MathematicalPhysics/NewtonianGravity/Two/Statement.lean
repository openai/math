module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Symp Triple
open scoped ContDiff

namespace SA

variable {d : ℕ}

/-- Ordinary regular point on a prescribed joint level. -/
structure Regular (m : M) (h : ℝ) (j : Biv d) (x : Pt d) : Prop where
  dom : x ∈ Split.A.dom m
  energy : Split.A.H m x = h
  mom : J x = j
  rank : Function.Surjective (fderiv ℝ (fun z => (Split.A.H m z, J z)) x)

/-- Section conditions on the indicated domain. -/
structure Transversal (m : M) (h j : ℝ) (cut : Set (PC d)) (Ψ : PC d → Pt d) : Prop where
  regular : ∀ z ∈ cut, Regular m h (j • north d) (Ψ z)
  analytic : ∀ z ∈ cut, ContDiffAt ℝ ω Ψ z
  pull : ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ cut, Preserves (c • std d) (form d) (fderiv ℝ Ψ z)
  freeInj : ∀ x ∈ cut, ∀ y ∈ cut, ∀ g : V d →L[ℝ] V d,
    IsRot g → mapPt g (Ψ x) = Ψ y → x = y ∧ g = 1

/-- Realization of steps by forward physical passages. -/
def Travels (m : M) (src : Set (PC d)) (Ψ : PC d → Pt d) (R : PC d → PC d) : Prop :=
  ∃ δ : PC d → ℝ × ℝ, ∀ z ∈ src,
    ContDiffAt ℝ ω δ z ∧ 0 < (δ z).1 ∧
    Split.A.Pass m (δ z).1 (Ψ z) (mapPt (azimuth d (δ z).2) (Ψ (R z)))

/-- A return branch on a section in chart coordinates. -/
structure ReturnBranch (m : M) (h j : ℝ) (cut src : Set (PC d)) (Ψ : PC d → Pt d)
    (R : PC d → PC d) : Prop where
  cut_open : IsOpen cut
  cut_conn : IsConnected cut
  cut_precompact : IsCompact (closure cut)
  trans : Transversal m h j (closure cut) Ψ
  src_open : IsOpen src
  src_conn : IsConnected src
  sub : src ⊆ cut
  maps : MapsTo R src cut
  injOn : InjOn R src
  analytic : ∀ z ∈ src, ContDiffAt ℝ ω R z
  symplectic : ∀ z ∈ src, Preserves (std d) (std d) (fderiv ℝ R z)
  travels : Travels m src Ψ R

/-- The conclusion on iterates. The relevant steps stay within the true
domain, and there is a C^k estimate on each patch. -/
def Approximates {ι : Type} (B : ι → Set (PC d)) (g : ι → PC d → PC d) (k : ℕ) (ε : ℝ)
    (src : Set (PC d)) (R : PC d → PC d) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ a,
    (∀ z ∈ B a, ∀ i < n, R^[i] z ∈ src) ∧ Small k (B a) ε (R^[n] - g a)

end SA

open SA

/-- **Symplectic approximation**, Theorem `thm:finite`.

Given arbitrary positive masses (labeled in nondecreasing order), negative
energy and finite patches prescription, approximate all prescribed maps in
one chart with a common positive iterate of a forward return map. This
works at some arbitrarily small positive spin. The chart can cover any
prescribed compact set K (e.g. a large ball including all patches and targets). -/
def SymplecticApproximation : Prop :=
  ∀ {d : ℕ}, d = 2 ∨ d = 3 →
    ∀ {m : M} {h : ℝ}, m.Pos → Monotone m → h < 0 →
      ∀ {ι : Type} [Finite ι] (B : ι → Set (PC d)) (g : ι → PC d → PC d),
        (Pairwise fun a b => Disjoint (B a) (B b)) → Patches (std d) B g →
        ∀ (k : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
          ∀ K : Set (PC d), IsCompact K →
            ∃ j ∈ Ioo 0 δ, ∃ cut src Ψ R,
              ReturnBranch m h j cut src Ψ R ∧ K ⊆ cut ∧ Approximates B g k ε src R

end OAI.MathematicalPhysics.NewtonianGravity.Two
