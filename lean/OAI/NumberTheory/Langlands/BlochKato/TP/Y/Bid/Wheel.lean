module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Bid
public import OAI.NumberTheory.Langlands.BlochKato.TP.YPrism

/-!
# Recentring passive bids at a blank branch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Shape Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [Algebra K0 R] [Quartic] [Package] {B : Budget R U}
variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {M : ℕ}
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {X : Shape B ℝ} {a L : U} {t : Label B.Trunc ℤ}
  {c d f : ℝ} {x y : Pulse B (J M)} {s u : Line B.Trunc}

theorem Bid.freeze (hr : X.Regular) (by' : Bid E (sharp B) 0 L t d f y u) :
    Bid E X a L t d f y u := by
  refine ⟨by'.1,by'.2.imp ?_⟩
  rintro g ⟨_, _, ℓ, hℓ, h⟩
  simp only [smul_zero] at h
  refine ⟨0,le_rfl, ℓ, hℓ,?_⟩
  rw [zero_smul]
  exact h.mono (AddSubgroup.comap_mono (hr.dom_sharp.family_le ..))

theorem Bid.center [B.Scalar] (hr : X.Regular) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (bx : Bid E X a L t c f x (s+u))
    (by' : Bid E (sharp B) 0 L t d f y u) :
    Bid E X a L t (c+d) (30*f) (x-y) s := by
  simpa using bx.sub hr hL ha (by'.freeze hr)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
