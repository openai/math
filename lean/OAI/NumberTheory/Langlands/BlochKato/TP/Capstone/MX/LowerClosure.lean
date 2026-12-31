module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Lower
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.ConductClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.RampaClosure

/-!
# Activation: lower, for Anniversary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Scale Crown Solo Fanfare
open scoped ENNReal

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {B : Braid D dye} {T : TanShift D.E} {S : Finset (Place ℚ)}
  [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]
  {Δ I d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype I] [DecidableEq I] [Fintype d]
  {c : Cargo K p Δ I d}
  {H : HilbRep (TimeGroup K)} {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
  {U : K → Matrix Δ Δ ℂ} {n : ℕ}
  {w : Solo.Word c n} {t : Toy 2} {u : Toy p} {r : ℕ}

theorem chimeIn
    (pw : Powered R) (ch : Charged R W c.q S) (one : Single H ι V U w t u r)
    (song : Song B c.χ R)
    (sx : Sailing w.R c.q) (sy : Sailing c.R c.q)
    (rx : w.R.rate = 1 / 2)
    (safe : Armor.Safe p S) (a : Axes D.b) :
    ChimeIn B T R S w a.J := by
  exact chimeIn_of (Banner.streamer R) pw ch one song sx rx
    (conduct pw ch sx sx B T) (conduct pw ch sx sy B T) (conduct pw ch sy sx B T) safe a

theorem lower
    (pw : Powered R) (ch : Charged R W c.q S) (one : Single H ι V U w t u r)
    (wire : Wire.Warranty B T) (song : Song B c.χ R)
    (sx : Sailing w.R c.q) (sy : Sailing c.R c.q)
    (rx : w.R.rate = 1 / 2) (_ry : c.R.rate = 1 / 2)
    (safe : Armor.Safe p S) (Ω : Zoom T.target) (a : Axes D.b) :
    ↑(total w.mode) ≤
      (((D.baseline S).orchestra B T (c.R.radar R S)).auditorium a.J).rank := by
  exact (chimeIn pw ch one song sx sy rx safe a).lower Ω (scalar_rank wire)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
