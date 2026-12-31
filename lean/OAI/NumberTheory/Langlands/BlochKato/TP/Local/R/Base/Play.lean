module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Shuttle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Raise
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Cascade
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Quiet

/-!
# Shuttle assertions on windows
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


variable {B} {P : B.Firing}
    (hf : Filmed P) (hr : Raises P)
    {l h b : ℝ} (he : e.Sash l h b) (hb : 0 < b)
    {I J : Gap p} {i : ℤ} (al : Aligned l h I J i)

include hf he hb al

private lemma spot (hd : P.high a d) (ht : 0 ≤ t) (n) :
    Fleck (B.op a he.fray n d ht) (Duet.x p) (Duet.y p i)
      (Tilt.pFlat p) (Tilt.pFlat p) (b/I.slow) (Duet.gap I J) := by
  simpa only [mul_one] using cascade a P hf he hb al (Tunnel.pf p e) hd ht n

include hr

lemma shuttle : (B.rhythm a he.fray).Shuttle I J i (b/I.slow) where
  zY c hc m n d _ ht :=
    hr a he.fray n ht _ _ (fun d hd =>
      (spot a hf he hb al hd ht n).zY (B.stone a he.fray n d ht) hc m) d
  yZ c m hc n d _ ht :=
    hr a he.fray n ht _ _ (fun d hd =>
      (spot a hf he hb al hd ht n).yZ (B.stone a he.fray n d ht) m c hc) d
  xLeg j hj n d _ ht :=
    hr a he.fray n ht _ _ (fun d hd =>
      (spot a hf he hb al hd ht n).xLeg (B.stone a he.fray n d ht) hj) d
  yLeg j hj n d _ ht :=
    hr a he.fray n ht _ _ (fun d hd =>
      (spot a hf he hb al hd ht n).yLeg (B.stone a he.fray n d ht) hj (B.x_nil a he.fray n d ht)) d
  leg c c' v hc hv j hj := by
    obtain ⟨F,hF⟩ := Tunnel.mono hc v hv e
    refine ⟨F, ?_⟩
    intro r s n d t ht
    have hp := he.piece F (label p F r s v)
    unfold Venue.Rhythm.Fits
    rw [← mul_assoc]
    exact hr a hp.fray n ht _ _ (fun d hd =>
      (cascade a P hf hp hb al (hF r s) hd ht n).leg (B.stone a hp.fray n d ht) hj) d

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
