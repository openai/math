module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Cascade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Tower

/-!
# Rank hypothesis for Kummer arguments, window with coefficients mod p
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open scoped ENNReal
open _root_.NumberField

def step (i : ℤ) (L : ℕ) := ticks L + 2 * L + (-i).toNat

def Offered (c : TiltO p) (i : ℤ) (L : ℕ) (F : GField) : Prop :=
  GField.cyclo (p^L - 1) ≤ F ∧
    ∃ z : 𝓞 F, F.localCp (base p) z = c.val.val (step i L)

def coin (I J : Gap p) (F : GField) (r : F.G × F.G) : Duet p :=
  Duet.gap I J * Duet.tag p F r.1 r.2

def cents (c c' : TiltO p) (i : ℤ) (L : ℕ) : Duet p :=
  low (Duet.x p) (ticks L) c' - low (Duet.y p i) (ticks L) c

structure Small (he : Fray e) (d) (ht : 0 ≤ t) (I J : Gap p)
    (c : TiltO p) (i : ℤ) (L : ℕ) (F : GField) (err : ℝ≥0∞) : Prop where
  pay (r : F.G × F.G) (v : Gp p)
    (hue : e.MonoHue F (label p F r.1 r.2 v)) :
    ∃ c' : TiltO p, c'.val.sharp = v • c.val.sharp ∧
      B.mass a he 1 d ht (cents c c' i L * coin I J F r) ≤
        err * B.mass a he 1 d ht (coin I J F r)

variable {B}

def Effective (P : B.Firing) : Prop :=
  ∀ (a : Angle) (l h b), 0 < b →
    ∀ (I J : Gap p) (i), Aligned l h I J i →
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 2 ≤ L →
      ∀ {e : Seam K} (he : e.Sash l h b) {d}, P.high a d →
      ∀ {t} (ht : 0 ≤ t), C*(1+t) < (p:ℝ)^L →
      ∀ {c F}, Offered c i L F →
        B.Small a he.fray d ht I J c i L F (.ofReal (C/(p:ℝ)^L))

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
