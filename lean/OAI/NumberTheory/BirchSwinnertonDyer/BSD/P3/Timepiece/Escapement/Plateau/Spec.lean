module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Terms

/-! Predicates for the plates cost statement. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory CategoryTheory.Limits
open scoped Cut ENNReal

variable {p : Nat.Primes} {n : ℕ} {k a b t : ℝ} {X Y Z : Fob p} {f g h : Prof p}

/-- Multiplicative one-sided error. -/
def Around (k : ℝ) (target val : ℝ≥0∞) : Prop :=
  target ≤ val ∧ val ≤ ENNReal.ofReal k * target

/-- Price prescriptions: in the single case set both profiles to f. -/
def PricedAt (f g : Prof p) (a b t : ℝ) : Prop :=
  (g = f ∧ a + wd f < b ∧ t = a * wd f) ∨
  (g = f ∧ b + wd f < a ∧ t = b * wd f) ∨
  (∃ M ≥ 1, Purse f g M ∧ M * (wd f + wd g) < min a b ∧ t = tip f g)

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]
variable [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {S : Sh I (T I p) C} {c : ℝ}

/-- Normalization of a price for a box on a phase sector. -/
def quoteFor (X Y : Fob p) (U V : Set (Phase p)) (P : Box I p) (x y : I) (c t : ℝ) :
    ℝ≥0∞ :=
  Toll.factor c P x y *
    ENNReal.ofReal
      (mass (Duration.cut U X.rate) * mass (Duration.cut V Y.rate) * t)

/-- Cost statement, uniform over pairs of bins, measurable sub-bins U,V,
slots as indicated and arbitrary twists, at a fixed resolution. -/
def OnQuote (S : Sh I (T I p) C) (x y : I) (X Y : Fob p)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (a b c t k : ℝ) (n : ℕ) : Prop :=
  ∀ (i : Bin X n) (j : Bin Y n) (U V : Set (Phase p)), U ⊆ bin i → V ⊆ bin j →
    MeasurableSet U → MeasurableSet V →
  ∀ (P : Box I p), P.active = Set.univ →
    (P.d x).val = a • Duration.cut U X.rate →
    (P.d y).val = b • Duration.cut V Y.rate →
  ∀ (D : T I p),
    Around k (quoteFor X Y U V P x y c t)
      (edefect ⊤
        ((book S).ideal P D (seamCut x y ⟨plate i j f, plate_nonneg i j hf⟩) ⊔
         (book S).ideal P D (seamCut x y ⟨plate i j g, plate_nonneg i j hg⟩)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau
