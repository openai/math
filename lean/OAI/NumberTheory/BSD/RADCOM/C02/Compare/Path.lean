module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Camp
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Foil
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drops
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Request
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Branch
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Density
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Recode

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT

open OAI.NumberTheory.RankCircuits Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

open Dusk Fan

/-- Family of paths of (row-valued) Flights. -/
abbrev Path (F : NF) (A : Finset Nat.Primes) (X : Rows ℕ) :=
  ℕ → ∀ v : Tape.Local F A, ℝ → ∀ y : Y, Flight Plane (X y.n → Cp v.val.1)

variable {F : NF} {A : Finset Nat.Primes} {X : Rows ℕ}

abbrev Path.route (M : Tape.WeightPlan) (x : Path F A X) :
    Route (world F M A) (rackReg X) :=
  fun i v t c => (x i v t c.toY).gene c.k

abbrev Path.ledger (M : Tape.WeightPlan) (x : Path F A X) (D : TPM.Deck E)
    (i : ℕ) (v : Tape.Local F A) (t : ℝ) (n : ℕ)
    (ι : Tilt) (a : Base) : Ledger D.S v.val.1 (X n) :=
  Flight.drops D (roomUnit M i n) ι a (fun u => x i v t ⟨n,u⟩)

abbrev postC (D : TPM.Deck E) (p : Nat.Primes) {α β : Type} (f : α → β)
    (T : ℝ) (ι : Tilt) (a : Base) : Ledger D.S p α :=
  stamp D.S p (D.a.site a) f + stamp D.S p (D.a.site (a + T • r ι)) f

/-- Full-record captions. `k=0` is allowed here too. -/
def Path.Static (M : Tape.WeightPlan) (x : Path F A X) (D : TPM.Deck E) (k : ℝ) : Prop :=
  ∀ i v (t : ℝ), 0 < t → ∀ᶠ n in Tape.limFilter, ∀ ι a, ∃ b,
    x.ledger M D i v t n ι a =
      postC D _ id (Tape.n n * (t * k / rate i)) ι a + cash b

/-- Radial approximation to the identity on a band. -/
structure Profile (I : OAI.NumberTheory.BSD.RADCOM.Band) where
  val : ℝ → ℝ
  measurable : Measurable val
  nonneg (s) : 0 ≤ val s
  le {s} : s ∈ Set.Ioo I.nuHi⁻¹ I.nuLo⁻¹ → val s ≤ s
  zero {s} : s ∉ Set.Ioo I.nuHi⁻¹ I.nuLo⁻¹ → val s = 0

instance {I : OAI.NumberTheory.BSD.RADCOM.Band} : CoeFun (Profile I) (fun _ => ℝ → ℝ) := ⟨Profile.val⟩

def Profile.error {I : OAI.NumberTheory.BSD.RADCOM.Band} (ψ : Profile I) : ℝ :=
  ∫ s in Set.Ioo I.nuHi⁻¹ I.nuLo⁻¹, s - ψ s ∂dR

variable {M : Tape.WeightPlan}

/-- Number of branch layers (`Witt.layers`). -/
abbrev layers (B : OAI.NumberTheory.BSD.RADCOM.Box) (n : ℕ) := ⌈(Tape.n n : ℝ) * B.h⌉₊

/-- Box-caption ledger. One request and one coordinate per call.
Symbols are box elements; observations are through integral representatives. -/
abbrev postX (D : TPM.Deck E) (v : FinPlace F) (R : Tape.Request F M)
    (n : ℕ) (ψ : Profile R.B.band)
    {w : ℕ} {α : Type} (f : α → OAI.NumberTheory.HeckeWeil.Tile.Box R.K w)
    (T : ℝ) (ι : Tilt) (a : Base) : Ledger D.S v.1 α :=
  branch D.frm (v.2.comp R.σ) a (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) (layers R.B n) (fun q => T * ψ ⟪r ι, q⟫)

abbrev captionRows (R : Tape.Request F M) (W : Tape.Modulus) : Rows ℕ :=
  copies N (labels (R.reg W))

def Path.Play (R : Tape.Request F M) (W : Tape.Modulus)
    (x : Path F A (captionRows R W)) (D : TPM.Deck E) (ψ : ℕ → Profile R.B.band) : Prop :=
  ∀ i v (t : ℝ), 0 < t → ∀ᶠ n in Tape.limFilter, ∀ ι a, ∃ b,
    x.ledger M D i v t n ι a =
      (∑ j : Fin (N n), ∑ k : R.d.idx n,
        postX D v.val R n (ψ n)
          (fun z : captionRows R W n => z j k)
          (Tape.n n * (t / rate i)) ι a) + cash b

structure Grammar.Reads (G : Grammar (world F M A)) (D : TPM.Deck E) (C : ℝ) : Prop where
  static {X : Rows ℕ} (x : Path F A X) {k : ℝ} :
    0 ≤ k → x.Static M D k → G.OK (rackReg X) 0 (x.route M)
  caption (R : Tape.Request F M) (w : ℝ) :
    ∃ W : Tape.Modulus, w ≤ W.width ∧
      (∀ p ∈ A, ∀ n, p.val ^ layers R.B n ∣ W.val n) ∧
      ∀ (x : Path F A (captionRows R W)) (ψ : ℕ → Profile R.B.band),
      Tendsto (fun n => (ψ n).error) Tape.limFilter (𝓝 0) →
      x.Play R W D ψ →
      G.OK (rackReg (captionRows R W)) (R.budget C W.width) (x.route M)

/-- Arithmetic comparison task: world pricing, venue, grammar with the
caption and matrix inclusions, mixed comparison for use in marking. -/
class ArithmeticAPI : Prop where
  arithmetic :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : NF), Tape.FieldOK F →
    ∀ (M : Tape.WeightPlan) (A : Finset Nat.Primes), A.Nonempty →
    ∀ [Fintype (Tape.Local F A)],
      ∃ (c : Camp F M A) (G : Grammar (world F M A)),
        G.TakesPaid ∧ G.Reads c.deck C ∧
        ∀ {τ : Type} (D : Stamp.Decor τ), D.dir = zen → Grammar.Wins (c.venue D) G

end OAI.NumberTheory.BSD.RADCOM.CT
