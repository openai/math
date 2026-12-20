module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Digit

/-! # Profile demand laws -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Depth profiles need only have integrable positive part. -/
def Licit (h : E → ℝ) : Prop := Integrable (fun q => (h q)⁺) (Λ E)

lemma Licit.of_int {h : E → ℝ} (i : Integrable h (Λ E)) : Licit h :=
  i.pos_part

lemma Licit.pos {h : E → ℝ} (i : Licit h) : Licit (fun q => (h q)⁺) :=
  .of_int i

@[simp] lemma Licit.zero : Licit (0 : E → ℝ) := .of_int (integrable_zero _ _ _)

lemma Licit.max {h g : E → ℝ} (i : Licit h) (j : Licit g) :
    Licit (fun q => max (h q) (g q)) := by
  unfold Licit at *
  simp only [posPart_max]
  exact i.sup j

end


variable {S : Scene}

abbrev Requests (p : Nat.Primes) (F : Frame S) (X : Type) :=
  {α : Type} → F.M → (α → X) → ℕ → (F.M → ℝ) → Ledger S p α

structure DemandLaws {F : Frame S} {p : Nat.Primes} {X : Type} [AddCommGroup X]
    (α : Type) [Finite α] [Nonempty α] (d : Requests p F X) : Prop where

  pre {β : Type} [Finite β] [Nonempty β] (j : β → α)
      (x : F.M) (f) (k) {h} (i : Licit h) :
    pre j (d x f k h) = d x (f ∘ j) k h
  const (x : F.M) (a) (k) {h} (i : Licit h) :
    d x (fun _ : α => a) k h = 0
  zero (x : F.M) (f : α → X) (k) :
    d x f k 0 = stamp S p (F.site x) f
  none (x : F.M) (f : α → X) {h} (i : Licit h) :
    d x f 0 h = stamp S p (F.site x) f
  stamp (x : F.M) (f : α → X) (k) {h} (i : Licit h) :
    stamp S p (F.site x) f ≤ d x f k h

  step (x : F.M) (f : α → X) {k l : ℕ} (hle : k ≤ l) {h} (i : Licit h) :
    d x f k h ≤ d x f l h
  mono (x : F.M) (f : α → X) (k) {h g} (i : Licit h) (j : Licit g)
      (a : ∀ᵐ q ∂Λ F.M, h q ≤ (g q)⁺) :
    d x f k h ≤ d x f k g
  join (x : F.M) (f : α → X) (k) {h g} (i : Licit h) (j : Licit g) :
    d x f k h + d x f k g = d x f k (fun q => max (h q) (g q))
  pay (x : F.M) (f : α → X) (k) {h g} (i : Licit h) (j : Licit g) :
    d x f k h + d x f k g ≤ d x f k h +
      cash (k * ∫ q, ((g q)⁺ - (h q)⁺)⁺ ∂Λ _)

  add (x : F.M) (f g : α → X) (k) {h} (i : Licit h) :
    d x (f+g) k h ≤ d x f k h + d x g k h
  neg (x : F.M) (f : α → X) (k) {h} (i : Licit h) :
    d x (-f) k h = d x f k h

  move (x y : F.M) (f : α → X) (k) {h g} (i : Licit h) (j : Licit g)
      (a : ∀ᵐ q ∂Λ F.M, g q ≤ ((h q)⁺ - ⟪y-x,q⟫)⁺) :
    d y f k g ≤ d x f k h + Dusk.stamp S p (F.site y) f


def swing {E : Type*} [SMul ℝ E] (p : Nat.Primes) (j : ℤ) (h : E → ℝ) (q : E) :=
  scale p j * h (scale p (-j) • q)

structure DigitLaws (F : Frame S) (p : Nat.Primes)
    (α : Type) [Finite α] [Nonempty α] : Prop
    extends DemandLaws α (fun x f k h => digit (p:=p) F x f k h) where

  frob (x : F.M) (f : α → Ainf p) (k) {h} (i : Licit h) (j : ℤ) :
    digit F x (fun a => W.phi j (f a)) k (swing p j h) = digit F x f k h

  congr (x : F.M) (f g : α → Ainf p) (k) {h} (i : Licit h)
      (he : ∀ a, (p.val : Ainf p) ^ k ∣ g a - f a) :
    digit F x g k h ≤ digit F x f k h + Dusk.stamp S p (F.site x) g

class DigitAPI : Prop where
  digitLaw {S : Scene} (F : Frame S) {p α} [Finite α] [Nonempty α] :
    DigitLaws F p α

export DigitAPI (digitLaw)
