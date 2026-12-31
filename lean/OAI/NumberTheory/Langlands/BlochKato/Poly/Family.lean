module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.View
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.GeoTate

/-!
# Coefficient-field descent: input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Filter

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

variable (E F H) in
structure Family where
  M : ∀ v : FinPlace E, FRep v.Comp (H × AbsGal F)

namespace Family

variable (Y : Family E F H)

def split (x : View E) := (Y.M x.v).map x.τ.val
def S (x : View E) := (Y.split x).comp (MonoidHom.inr ..)

structure Healthy [PeriodRings] : Prop where
  geometric : ∀ x : View E, (Y.S x).Geometric
  weight : ∀ x : View E, (Y.S x).HasWeight x.ι (-1)
  compat : ∀ x y : View E, x.foot = y.foot →
    ∀ᶠ w : FinPlace F in cofinite, ∀ (h : H) (r : ℕ), 0 < r →
      x.cast ((Y.M x.v).char (h, w.gFrob ^ r)) =
      y.cast ((Y.M y.v).char (h, w.gFrob ^ r))
  real : (E →+* ℝ) → ∀ v : FinPlace E,
    HasAlt (Y.M v) ((cycloPowOver F v.p.val v.Comp 1).comp (MonoidHom.snd ..))

end Family
end OAI.NumberTheory.Langlands.BlochKato.Poly
