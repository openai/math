module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Orchard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.LocalApproval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView

/-!
# Conditions for pinching in unary harmonic recovery

`Equipped` lists the geometric and physical interfaces needed to apply
`Global.Recovery`, aside from twist gauges, ambient Hilbert space and
dense approximations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Shadow CategoryTheory Filter Topology

variable {k : Type} [Field k] (X : Desk k)

/-- Audit for primitive polynomials; witness by Scores.HasDebit. -/
def Audit : Prop :=
  ∃ (J : Type) (δ : J → X.D.R → ℝ),
    (X.d.unitBills → Countable J) ∧
    (∀ p x, X.s.rat x → 0 ≤ δ p x) ∧
    (∀ x, X.s.rat x → (∀ p, δ p x = 0) → X.s.Strict x) ∧
    (∀ p u x, X.s.rat x → δ p (X.D.move u x) = δ p x) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (p) (x : ι → X.D.R)
      (a : ι → Fin m → X.D.R) (b : Fin m → ι → X.D.R),
      (∀ i, X.s.rat (x i)) → (∀ i j, X.s.rat (a i j)) → (∀ i j, X.s.rat (b i j)) →
      (∀ i j, X.s.Strict ((if i = j then x i else 0) - ∑ h, a i h * b h j)) →
      ∑ i, δ p (x i) ≤ m

abbrev strict (x : X.R) := X.s.Strict (X.act x)

/-- Background hypotheses. -/
structure Background : Prop where
  inj {I x y} : x ∈ X.B.bg I → y ∈ X.B.bg I → x X.a = y X.a → x = y
  rat {I x} : x ∈ X.B.bg I → X.s.rat (x X.a)
  fromStrict {I} {x : X.D.R} : x ∈ X.D.onWord I → X.s.Strict x →
    ∃ y ∈ X.B.bg I, y X.a = x
  clear : ∃ g : ℕ → X.R, (∀ n, IsUnit (g n) ∧ X.strict (g n)) ∧
    ∀ x, ∃ n, X.strict (g n * x)
  closed {I} {x : X.D.R} (y : ℕ → X.R) :
    x ∈ X.D.onWord I → X.s.rat x →
    (∀ n, y n ∈ X.B.word I ∧ X.strict (y n)) →
    Tendsto (fun n => X.s.rank (X.act (y n) - x)) atTop (𝓝 0) →
    ∃ z, X.act z = x ∧ X.strict z
  lsc {I} {x : X.D.R} (y : ℕ → X.D.R) {r : ℝ} :
    x ∈ X.D.onWord I → X.s.rat x →
    (∀ n, y n ∈ X.D.onWord I ∧ X.s.rat (y n) ∧ X.s.height (y n) ≤ r) →
    Tendsto (fun n => X.s.rank (y n - x)) atTop (𝓝 0) →
    X.s.height x ≤ r

/-- Decoration hypotheses for recovery. -/
structure Marked : Prop where
  backward (p) : X.d.push (X.row p) = X.d
  clocks : ∃ C : Set (Component X.R),
    X.d.RootApproval C ∧
    ∀ c ∈ C, ∀ i, ∃ (g : X.R) (p : X.G.Pt),
      c.locus i ≤ PrimeSpectrum.basicOpen g ∧
      0 < X.s.depth (X.A.inc p) (X.act g) ∧
      ∀ I x, x ∈ X.B.bg I → X.s.StrictAt (X.A.inc p) (x X.a)
  pack (I) : ∃ m : Mask X.R, X.d.Trusted m ∧
    ∀ (a : ℕ → X.R) (w : ℕ → ℝ) (C : ℝ),
      (∀ n, a n ∈ X.B.word I) → (∀ n, X.strict (a n)) →
      (∀ n, 1 ≤ w n) → (∀ n, X.s.height (X.act (a n)) ≤ C * w n) →
      m.Packs a w
  denom : ∀ x ∈ X.d.denom, IsUnit (X.act x)

/-- All hypotheses along with Valid for recovery. -/
structure Equipped : Prop where
  background : X.Background
  audit : X.Audit
  marked : X.Marked
  pencils : X.D.Pencils
  diffuse : ¬ X.d.unitBills → X.B.HasDiffuse X.a X.s
  sylvester : X.s.Sylvester
  longView : X.s.LongView
  merges : X.B.Merges (fun f => X.s.Pres X.s 1 (f.atModel X.a))
  close : X.B.CanClose
  planted : X.Planted
