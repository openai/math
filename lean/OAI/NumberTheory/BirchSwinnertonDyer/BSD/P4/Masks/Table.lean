module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Analysis.SpecialFunctions.Exp


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open BSD.P2
open Filter

/-- Table of interpolation points with depths. -/
structure Table (P : Pencil) (a : ℚ) (I : Type) where
  pt : I → P.Point
  dep : I → ℝ

/-- Single pencil section coordinates at scale k. -/
abbrev Col (P : Pencil) (a : ℚ) (k : ℕ) := P.HMon (P.power a k)

/-- `JetZero` means vanishing of the single jet in ordinary sections. -/
def JetZero (P : Pencil) (a : ℚ) {K : Type} [Field K] (e : AlgebraicClosure ℚ →+* K)
    (k : ℕ) (p : P.Point) (s : ℝ) (z : Col P a k → K) : Prop :=
  ((P.taylor p (P.power a k) ⌊k * s⌋₊).map e).mulVec z = 0

/-- Lower bound q on dimension as a fraction of total dimension. -/
def DimGE {K I : Type} [Field K] [Fintype I] (U : Submodule K (I → K)) (q : ℝ) : Prop :=
  q * Fintype.card I ≤ Module.finrank K U

namespace Table

variable {P : Pencil} {a : ℚ} {I I' : Type}
variable (T : Table P a I) (T' : Table P a I')

/-- Redistributed splitting input. Through `t ∈ (-1,1)`, vary depths
in opposite senses on two sides `S` and `Sᶜ`. At each point match
the prescribed jet (of the input on S, zero elsewhere). -/
def SelectorOver {K : Type} [NormedField K] (e : AlgebraicClosure ℚ →+* K)
    (S : Set I) (c : ℝ) : Prop :=
  ∀ t : ℝ, |t| < 1 → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop,
    let k := Nat.factorial n
    ∃ U : Submodule K (Col P a k → K),
    DimGE U (1-ε) ∧
    ∀ z ∈ U, ‖z‖ ≤ 1 →
      ∃ y, ‖y‖ ≤ Real.exp (k * (c + ε)) ∧
        (∀ i ∈ S, JetZero P a e k (T.pt i) (T.dep i * (1+t)) (z-y)) ∧
        (∀ i ∉ S, JetZero P a e k (T.pt i) (T.dep i * (1-t)) y)

/-- Local masks derivable from selectors and the Boolean algebra rules,
at nonnegative allowance. Useful also for improved costs on coarse masks. -/
inductive Affordable (x : AbsoluteValue (AlgebraicClosure ℚ) ℝ) : Set I → ℝ → Prop
  | selector {K : Type} [NormedField K] [CompleteSpace K]
      (e : AlgebraicClosure ℚ →+* K) (hx : ∀ z, ‖e z‖ = x z)
      {S : Set I} {c : ℝ} (hc : 0 ≤ c) (hs : T.SelectorOver e S c) :
      Affordable x S c
  | empty : Affordable x ∅ 0
  | mono {S c d} : Affordable x S c → c ≤ d → Affordable x S d
  | compl {S c} : Affordable x S c → Affordable x Sᶜ c
  | inter {S R c d} :
      Affordable x S c → Affordable x R d → Affordable x (S ∩ R) (c+d)
  | union {S R c} :
      Affordable x S c → Affordable x R c → Disjoint S R → Affordable x (S ∪ R) c

/-- `z` admits correction, small to depth D (up to ε slack),
to match exact vanishing. -/
def SmallJet {K : Type} [NormedField K] (e : AlgebraicClosure ℚ →+* K)
    (k : ℕ) (D ε : ℝ) (i : I) (s : ℝ) (z : Col P a k → K) : Prop :=
  ∃ y, ‖y‖ ≤ Real.exp (k * (-D + ε)) ∧ JetZero P a e k (T.pt i) s (z-y)

/-- Transfer input for collision at point `i`: the kernel of a terminal jet
(moment `q`, depth `r`) has suppressed reading at `i` to enlarged depth s. -/
def CollisionOver {K : Type} [NormedField K] (e : AlgebraicClosure ℚ →+* K)
    (i : I) (q : P.Point) (r d : ℝ) : Prop :=
  0 ≤ r ∧
  ∃ D > 0, ∃ s > 0,
    T.dep i / s + d / D < 1 ∧
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop,
      let k := Nat.factorial n
      ∃ U : Submodule K (Col P a k → K),
        DimGE U (1 - r / a - ε) ∧
        ∀ z ∈ U, ‖z‖ ≤ 1 →
          JetZero P a e k q r z ∧ T.SmallJet e k D ε i s z

def Collides (x : AbsoluteValue (AlgebraicClosure ℚ) ℝ)
    (i : I) (q : P.Point) (r d : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedField K), CompleteSpace K ∧
    ∃ e : AlgebraicClosure ℚ →+* K, (∀ z, ‖e z‖ = x z) ∧ T.CollisionOver e i q r d

/-- Suppression subspace for one side of both masks. -/
def Suppressed {K : Type} [NormedField K] (e : AlgebraicClosure ℚ →+* K)
    (D f : ℝ) (S : Set I) (S' : Set I') (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop,
    let k := Nat.factorial n
    ∃ U : Submodule K (Col P a k → K),
      DimGE U (1-r-ε) ∧
      ∀ z ∈ U, ‖z‖ ≤ 1 →
        (∀ i ∈ S, T.SmallJet e k D ε i (T.dep i * f) z) ∧
        (∀ i ∈ S', T'.SmallJet e k D ε i (T'.dep i * f) z)

/-- Transfer input for normalized rank-error ≤ weight*η*(d+c).
Assumes c covers the full local allowance of both tables. -/
def CoupledOver {K : Type} [NormedField K] (e : AlgebraicClosure ℚ →+* K)
    (S : Set I) (S' : Set I') (d c η : ℝ) : Prop :=
  ∃ D > 0, ∃ f > 0, 1 / f + (d + 2*c) / D < 1 ∧
    ∃ r r' : ℝ, r + r' ≤ 1 + η ∧
      T.Suppressed T' e D f S S' r ∧ T.Suppressed T' e D f Sᶜ S'ᶜ r'

def Coupled (x : AbsoluteValue (AlgebraicClosure ℚ) ℝ)
    (S : Set I) (S' : Set I') (d c η : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedField K), CompleteSpace K ∧
    ∃ e : AlgebraicClosure ℚ →+* K, (∀ z, ‖e z‖ = x z) ∧ T.CoupledOver T' e S S' d c η

variable {T} {x : AbsoluteValue (AlgebraicClosure ℚ) ℝ} {S : Set I} {c : ℝ}

/-- All-mask portion of eventual admissibility. -/
def FullLocal (T : Table P a I) (x : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ i, T.Affordable x {i} c

lemma Affordable.nonneg (h : T.Affordable x S c) : 0 ≤ c := by
  induction h with
  | selector _ _ hc => exact hc
  | empty => exact le_rfl
  | mono _ h ih => exact le_trans ih h
  | compl _ ih => exact ih
  | inter _ _ h h' => exact add_nonneg h h'
  | union _ _ _ h => exact h

lemma Affordable.iUnion {J : Type*} [Finite J] (hc : 0 ≤ c)
    (s : J → Set I) (h : ∀ j, T.Affordable x (s j) c)
    (hd : Pairwise fun j j' => Disjoint (s j) (s j')) :
    T.Affordable x (⋃ j, s j) c := by
  suffices ∀ t : Finset J, T.Affordable x (⋃ j ∈ t, s j) c by
    let ft := Fintype.ofFinite J
    simpa using this Finset.univ
  classical
  intro t
  induction t using Finset.induction with
  | empty => simp; exact Affordable.empty.mono hc
  | @insert j t hj ih =>
      rw [Finset.set_biUnion_insert]
      refine (h j).union ih ?_
      rw [Set.disjoint_iUnion_right]
      intro j'
      rw [Set.disjoint_iUnion_right]
      intro hj'
      exact hd (fun e => hj (e ▸ hj'))

lemma Affordable.preimage {J : Type*} [Finite J] (hc : 0 ≤ c)
    (f : I → J) (h : ∀ j, T.Affordable x (f ⁻¹' {j}) c) (R : Set J) :
    T.Affordable x (f ⁻¹' R) c := by
  have : f ⁻¹' R = ⋃ j : R, f ⁻¹' ({j.1} : Set J) := by ext; simp
  rw [this]
  refine Affordable.iUnion hc _ (fun j => h j.1) ?_
  intro j j' hj
  exact Set.disjoint_left.mpr fun _ h1 h2 =>
    hj (Subtype.ext ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)))

lemma FullLocal.affordable [Finite I] (h : T.FullLocal x c) (S : Set I) :
    T.Affordable x S c :=
  Affordable.preimage h.1 id h.2 S

lemma FullLocal.mono (h : T.FullLocal x c) {d : ℝ} (hd : c ≤ d) :
    T.FullLocal x d := ⟨h.1.trans hd, fun i => (h.2 i).mono hd⟩

end Table
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
