module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Choir
public import OAI.NumberTheory.Langlands.Probe.Show
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import OAI.NumberTheory.Langlands.Probe.Slippage
import OAI.NumberTheory.Langlands.DG.DiagZero

/-!
# Probed prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
  {F F' : Enh A B} {G : Enh B C} {k l : ℝ}

open Probe

variable {σ : Type} [Fintype σ] [PricingAPI]
variable (d : σ → ℕ)

lemma aired [Price.Brody] (p : P.Complete) {J : Type}
    (z : J → σ → ℂ) (h : ∀ i, z i ∈ upper) :
    Choir (fun i => price d ⟨_,p⟩ (z i)) where
  complete _ := complete ..
  close i j := ⟨_, (model ..).toView.close (h i) (h j)⟩

lemma Pace.air [ComparisonAPI] (f : Pace P Q k F) (p : P.Complete) (q : Q.Complete)
    {z} (pos : z ∈ upper) :
    Pace (price d ⟨_,p⟩ z) (price d ⟨_,q⟩ z) k (F.post (shape ℚ d)) := by
  rcases f.nonneg.eq_or_lt with e|kpos
  · subst k
    exact .zero (fun X => Diag.isZero_of_ob fun i => f.zeroObj (X.ob i))
  · apply Pace.of_shows
    rw [← DMap.diag_mk]
    exact shows_diag d p q (f.shows kpos) pos

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
