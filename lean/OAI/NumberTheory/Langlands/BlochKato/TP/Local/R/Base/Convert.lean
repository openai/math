module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Coins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank

/-!
# Transporting real-rank estimates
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



lemma mass_real (he : Fray e) (n d) (ht : 0 ≤ t) (u) :
    B.mass a he n d ht u = .ofReal (B.E.rk ((B.act a he n d ht u).cycles 0)) := by
  change _ = ENNReal.ofReal (B.E.rk (B.op a he n d ht u))
  exact (ENNReal.ofReal_toReal (B.E.rk_fin _ (by exact B.finite a he n d ht))).symm

private lemma back_map (g : TiltO p →+* TiltO p) (n : ℕ) (c) :
    wind p (-n) (g c) = g (wind p (-n) c) := by
  apply (wind p n).injective
  rw [wind_nat,wind_nat,wind_back,← map_pow,wind_back]

lemma cents_root (g : TiltO p →+* TiltO p) (c i L) :
    cents c (g c) i L =
      Duet.L (Light.teich (g (wind p (-step i L) c))) ^ (p^L*p^L*p^(-i).toNat) -
      Duet.R (Light.teich (wind p (-step i L) c)) ^ (p^L*p^L*p^i.toNat) := by
  rw [← back_map]
  simp only [← map_pow Duet.L,← map_pow Duet.R,← map_pow Light.teich,← pow_add,
    ← wind_nat,← wind_add]
  have h : ((L+L+(-i).toNat : ℕ):ℤ) + -step i L = -ticks L := by
    unfold step; omega
  have k : ((L+L+i.toNat : ℕ):ℤ) + -step i L = i + -ticks L := by
    unfold step; omega
  rw [h,k]
  unfold cents low
  congr 1
  change Duet.R (Light.const (BKF.phi p i _)) = _
  rw [phi_teich,← wind_add]
  rfl

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
