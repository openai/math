module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Market
public import OAI.NumberTheory.Langlands.BlochKato.Stencil

/-!
# Stock for a hall

Shared input specification for both sides of the energy argument.

Besides seats nice in the tape:
* age profiles and billing facts (moments and spectral sensors);
* enough depth somewhere to see a hidden digit with a uniform integrated
  age bound compared to longitude price;
* choice of catalyst height to cover thickness (given arithmetic radius),
  yet not make the catalyst capacity too expensive for prefix coercivity.

The Lower law requests some insolvent hall with such stock.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands ArithmeticGeometry.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Filter
open scoped Classical Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type}

structure Drum (T : Type) where
  mom : T → Bool → ℝ
  q : T → ℝ

/-- Billing facts: wire costs and spectral sensor inputs. -/
structure Drum.Fits (d : Drum T) (H : Hall B T) (r : Roll K)
    (f : ∀ k : ℕ, T → Age (B.C.G k)) : Prop where
  rel (k s) (z) : (f k s) z = (H.seat s).depth .rel z
  mom (k : ℕ) (s j) :
    H.total (fun a (z : a.X B.C k) => a.fee j (a.y z) * (H.seat s).depth a z) = d.mom s j
  q (k s) : (B.C.score r k).Q (f k s) = d.q s
  test (k s) : (B.C.score r k).Test (f k s)
  tax (k s z) : z ∈ (H.seat s).life .rel →
    |Age.rt z * (B.C.score r k).K (f k s) z| ≤ H.tax * (1 + Age.u z)
  bound (s) : ∃ C, ∀ k z, |(B.C.score r k).K (f k s) z| ≤ C

/-- Digit coverage. Mirrors exactly `Hidden.Recovers`. -/
def Recovers (B : Movie K n 1) (δ : ℝ) : Prop :=
  ∀ (k : ℕ) (h : 1 ≤ k),
    Reel.Hidden.Span fun R : Reel.Read B.D n 1 1 => δ ≤ (haarProb (B.C.G k)).real
      {l | B.C.paint (B.C.tr k l) = 1 ∧
        (B.Y.O k (B.C.label k l)⁻¹).map (Word.reduce h) = R}

namespace Hall

variable (H : Hall B T)

def Seeded : Prop :=
  ∃ δ > 0, Recovers B δ ∧
    ∃ s : T, (H.seat s).patch = .rel ∧ (H.seat s).low = true ∧
      ∃ g : ℝ → ℝ, Integrable g ∧ 0 ≤ g ∧ H.t⁻¹ ≤ (∫ y, g y) * δ ∧
        ∀ k (z : Patch.rel.X B.C k), Patch.rel.Mask z →
          g (Patch.rel.y z) ≤ (H.seat s).depth .rel z

end Hall

def outside (B : Movie K n 1) :=
  ∑ᶠ p : {p // p ∉ B.C.good}, logPrime p.val

structure Stock (H : Hall B T) (r : Roll K) (radius : ℝ)
    (d : Drum T) (f : ∀ k : ℕ, T → Age (B.C.G k)) (L : ℝ) : Prop where
  sound : H.Sound
  fits : d.Fits H r f
  aligned (k s s') : Stencil.Aligned (f k s) (f k s')
  seeded : H.Seeded
  positive : 0 < L
  thick : 2 ≤ radius * L
  cost : 3 * outside B * L ≤ H.t⁻¹
  cap : L * bulk n ≤ block n * H.cap

/-- Insolvency theorem to be proved. -/
def LowerLaw : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n : ℕ} {B : Movie K n 1} [NeZero n],
    B.SW → ∀ (r : Roll K) (radius : ℝ), 0 < radius →
      ∃ (T : Type) (_ : Fintype T) (H : Hall B T),
        ∃ d f L, Stock H r radius d f L ∧ H.Insolvent

end OAI.NumberTheory.Langlands.BlochKato.SW
