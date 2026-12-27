module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau.Proof


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory CategoryTheory.Limits
open scoped Cut ENNReal

variable {p : Nat.Primes} {n : ℕ} {k a b t : ℝ} {X Y Z : Fob p} {f g h : Prof p}

theorem incident (X Y : Fob p) (hf : 0 ≤ f) (hk : 1 < k) :
    ∀ᶠ n in atTop, ∀ (i : Bin X n) (j : Bin Y n),
      ∀ φ ∈ bin i, ∀ ψ ∈ bin j, ∀ w,
        outProf f w ≤ strength X Y (plate i j f) φ ψ w ∧
        strength X Y (plate i j f) φ ψ w ≤ k * outProf f w := by
  exact Impl.incident X Y hf hk

theorem triple (X Y Z : Fob p) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (tri : ∀ σ τ, 0 < f σ → 0 < g τ → f σ + g τ ≤ h (σ * τ)) (hk : 1 < k) :
    ∀ᶠ n in atTop, ∀ (i : Bin X n) (j : Bin Y n) (m : Bin Z n),
      ∃ G : Seam, 0 ≤ G ∧ G.Compact ∧
        Profile.Triangle (plate i j f).transpose (plate j m g) G ∧
        ∀ φ ∈ bin i, ∀ ψ ∈ bin m, ∀ w, strength X Z G φ ψ w ≤ k * outProf h w := by
  exact Impl.triple X Y Z hf hg hh tri hk

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]
variable [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {S : Sh I (T I p) C} {c : ℝ}

theorem price_cells (eco : Eco S c) {x y : I} (hxy : x ≠ y) (X Y : Fob p)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (price : PricedAt f g a b t) (hk : 1 < k) :
    ∀ᶠ n in atTop, OnQuote S x y X Y hf hg a b c t k n := by
  exact Impl.price_cells eco hxy X Y hf hg ha hb price hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau
