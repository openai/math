module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan

/-!
# Hypotheses from H4 for Slots

`Native` and `Savings` concern the entire tape eval kernel. To
work with coefficient matrices and color splitting we use two
more local ingredients from Model. These are transfer principles,
formulated polymorphically in the cell module ring. They let us
work with actual ideals instead of exposing an entire
local module/categorical API downstream. H's valuations/norms
of course still enter upstream in verifying these by assigning
valuation lengths to the modules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P2.Count P2.Primary Model


open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Real NumberField
open scoped Classical

variable {σ : Scale} {F : Level} {A : Plan σ F}

/-- At any width greater than h log 2, we have a kernel
of the indicated codimension, reducing into the eval kernel,
and satisfying the cost bound. -/
def Native (L : Lens A) (t : Tariff) : Prop :=
  ∀ (c) (B : FreqBox) (s : Shade F) (H : ℝ) (_ : Generators s.K H)
    (u : ℝ) (_ : B.h * log 2 < u),
    ∃ X : A.gen.Cut (wire F c u), codim X = s.units c * B.μ ∧
      A.ht X ≤ ENNReal.ofReal (t.price s H B (s.units c) u) ∧
      ∀ v D, 0 ≤ D → A.red v D X ≤ L.eval v D c u B s

/-- Integer exponent for p-radix of log-width shift a. -/
def expo (σ : Scale) (p : Nat.Primes) (a : ℝ) (n : ℕ) : ℕ :=
  ⌈σ.k n * (a / logPeriod p)⌉₊

def radMap (c : Coords σ) (p : Nat.Primes) (a : ℝ) : Mat c c :=
  fun n => ((p.val : Qbar) ^ expo σ p a n) • (1 : Matrix (c n) (c n) Qbar)

def radix (F : Level) (c : Coords σ) (p : Nat.Primes) (u w : ℝ) :
    wire F c u ⟶ wire F c w :=
  feed F u w (radMap c p (w-u))

def Savings (L : Lens A) : Prop :=
  ∀ (v : FPlace F) (c : Coords σ) (B : FreqBox) (s : Shade F) (u w : ℝ),
    0 ≤ u → u < w → ∃ D : ℝ, 0 ≤ D ∧
      codim ((A.loc v D).pull (radix F c v.p u w) (L.eval v D c w B s)) ≤
        D * (s.units c * B.μ) - s.units c * B.ν * (w-u)

/-- Auxiliary condition for the S2 input, **not** needed as a hypothesis
from H4. Will follow immediately by Horn. -/
def Reflects (L : Lens A) : Prop :=
  ∀ (v : FPlace F) (D) (_ : 0 ≤ D) (c : Coords σ) (B : FreqBox) (s : Shade F) (u w : ℝ),
    0 ≤ u → u ≤ w → ∀ q, q ≠ v.p →
      (A.loc v D).pull (radix F c q u w) (L.eval v D c w B s) = L.eval v D c u B s

/-! ## Cell transfer principles -/

/-- At one place: cells in the indicated set (e.g. r∈(1,p]),
an `𝓞 F`-algebra (just encoded as ring hom), ideals testing
the desired shade-box condition on each cell
(parameters D, B, s, n, r). -/
structure Prism (F : Level) where
  R : Type*
  [ring : CommRing R]
  coeff : 𝓞 F →+* R
  cells : Set ℝ
  ideal : ℝ → FreqBox → Shade F → ℕ → ℝ → Ideal R

attribute [instance] Prism.ring

/-- An evaluation problem, in dual Qbar integral presentations. -/
structure Beam (F : Level) (c : Coords σ) where
  B : FreqBox
  s : Shade F
  d : Coords σ
  w : ℝ
  M : Mat c d
  f : Mat c d (𝓞 F)

def Beam.ok {c : Coords σ} (r : Beam F c) (u : ℝ) : Prop :=
  u ≤ r.w ∧ Allowed σ F (r.w-u) r.M ∧
    ∀ᶠ n in σ.f, ∀ i j, (r.f n i j : Qbar) = r.M n i j

def Beam.pull {c : Coords σ} (r : Beam F c) (L : Lens A)
    (v : FPlace F) (D u : ℝ) : (A.loc v D).Cut (wire F c u) :=
  (A.loc v D).pull (feed F u r.w r.M) (L.eval v D r.d r.w r.B r.s)

def Beam.mem {c : Coords σ} (r : Beam F c) (P : Prism F)
    (D : ℝ) (n : ℕ) (a : ℝ) (x : c n → P.R) : Prop :=
  ∀ i, ((r.f n).map P.coeff).mulVec x i ∈ P.ideal D r.B r.s n a

/-- Transfer kernel meet implications. -/
def Horn (L : Lens A) (v : FPlace F) (P : Prism F) : Prop :=
  ∀ (D) (_ : 0 ≤ D) (c : Coords σ) (u) (_ : 0 ≤ u)
    (ι : Type) [Fintype ι] (r : ι → Beam F c) (y : Beam F c),
    (∀ i, (r i).ok u) → y.ok u →
    (∀ᶠ n in σ.f, ∀ a ∈ P.cells, ∀ x, (∀ i, (r i).mem P D n a x) → y.mem P D n a x) →
      (⨅ i, (r i).pull L v D u) ≤ y.pull L v D u

/-- Active joint ranks. -/
def Chinese (L : Lens A) (v : FPlace F) (P : Prism F) : Prop :=
  ∀ (D) (_ : 0 ≤ D) (c : Coords σ) (u) (_ : 0 ≤ u)
    (ι : Type) [Fintype ι] (B : ι → FreqBox) (s : ι → Shade F),
    (∀ i, (B i).Active v.p u) →
    (∀ n, ∀ a ∈ P.cells, Pairwise (fun i j =>
      P.ideal D (B i) (s i) n a ⊔ P.ideal D (B j) (s j) n a = ⊤)) →
      codim (⨅ i, L.eval v D c u (B i) (s i)) = D * ∑ i, (s i).units c * (B i).μ

/-- Input from H4, used with a **specific** `prism`. -/
structure Ready (L : Lens A) (t : Tariff) (prism : FPlace F → Prism F) : Prop where
  lenPres : A.gen.inc.LenPres
  native : Native L t
  savings : Savings L
  horn (v) : Horn L v (prism v)
  chinese (v) : Chinese L v (prism v)

/-- S2 input. -/
structure Harbor (A : Plan σ F) (t : Tariff) extends Pane A where
  lenPres : A.gen.inc.LenPres
  native : Native toLens t
  savings : Savings toLens
  reflects : Reflects toLens

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
