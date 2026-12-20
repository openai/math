module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Engine

open Filter Real

variable {V : Type*} {Color : Type} [Fintype Color]

/-- Place parameters: a shift `P` (log prime), crossing price (`weight * P/p`) and action
on colors on shifting a frequency band to the left by `P`. -/
structure Places (V : Type*) (Color : Type) where
  P : V → ℝ
  price : V → ℝ
  step : V → Color → Color

variable (pl : Places V Color)

/-- Lower Chebotarev window condition. -/
def Windows : Prop :=
  ∀ (a b : Color) (L U r : ℝ), L < U → r < (U - L) / Fintype.card Color →
    ∀ᶠ X : ℝ in atTop, ∃ s : Finset V,
      (∀ v ∈ s, pl.step v a = b ∧ pl.P v ∈ Set.Icc (X + L) (X + U)) ∧
      r ≤ ∑ v ∈ s, pl.price v

/-- At `v`, the old packet (right) lies across the test packet. -/
def Match (v : V) (T : Box) (a : Color) (B : Box) (b : Color) : Prop :=
  T.band.translate (-pl.P v) ≤ B.band ∧ T.h < B.h ∧ pl.step v a = b

variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (ρ w : ℝ) (len : L → ℝ) (packet : Box → Color → L)

/-- Pay the crossings of a test packet with these old packets.
`R` is the rank gained by adjoining the test packet. -/
def Pays {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C K : ℝ,
    ∀ (T : Box) (a : Color), T.h < h₀ →
      ∀ (s : Finset V) (H : V → ℝ),
        (∀ v ∈ s, ∃ i, Match pl v T a (B i) (b i) ∧ H v = (B i).h) →
        let X := Finset.univ.sup fun i => packet (B i) (b i)
        let R := len (packet T a ⊔ X) - len X
        R * T.nuLo * (∑ v ∈ s, (H v - T.h) * pl.price v) ≤
          K + T.nuLo * (w * R + C * T.mass * (T.ell + T.h * log (2 / T.ell)))

/-- At this period, the packets over any partition at thickness `w/P` span. -/
def Period (P : ℝ) : Prop :=
  ∀ (x : ℝ) {ι : Type} [Fintype ι] (f : ι → Band), Band.Partition x (x + P) f →
    len (Finset.univ.sup fun p : ι × Color => packet ((f p.1).box (w / P)) p.2) =
      ρ * (Fintype.card Color * w)

/-- Hypotheses for maximal rank. -/
structure Paid : Prop where
  rho_nonneg : 0 ≤ ρ
  width_pos : 0 < w
  bot : len ⊥ = 0
  mono : Monotone len
  diminishing (x y z : L) (h : x ≤ y) :
    len (z ⊔ y) - len y ≤ len (z ⊔ x) - len x
  bound (x : L) : len x ≤ ρ * (Fintype.card Color * w)
  packet_le (T a) : len (packet T a) ≤ ρ * T.mass
  periods : ∀ r : ℝ, ∃ P ≥ r, Period ρ w len packet P
  pays {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color) : Pays pl w len packet B b

/-- Conclusion of maximal rank. -/
def Full : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color),
    Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band) →
      len (Finset.univ.sup fun i => packet (B i) (b i)) =
        ρ * min (Fintype.card Color * w) (∑ i, (B i).mass)

/- Engine theorem API (to prove):
theorem full [Nonempty Color] (hw : Windows pl) (hp : Paid pl ρ w len packet) :
    Full ρ w len packet
-/

end OAI.NumberTheory.BSD.RADCOM.C04.Engine
