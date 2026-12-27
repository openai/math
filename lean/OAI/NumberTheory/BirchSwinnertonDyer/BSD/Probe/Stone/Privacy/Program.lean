module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Panel

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.Stone.Privacy

open Real RAb
open scoped ENNReal

variable {P : Probe.{0}} {B : P.Stone}

structure Program (q S T : B.Privacy) where
  op (m : ℕ) [NeZero m] : S.panel q m ⟶ T.panel q m
  natural {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    op n ≫ T.pCast q h = S.pCast q h ≫ op m

variable {q S T : B.Privacy}

def Program.Price (p : Program q S T) (c d L : ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m], 1 < m → ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, 0 < r →
    h (S.pBox q m r) ((T.pBox q m (exp (c+d*t)*r)).preimage (p.op m))
      ≤ ENNReal.ofReal (L * exp (-t))

/-- Compatibility of panel maps. -/
def Scans {m : ℕ} [NeZero m] (f : S.panel q m ⟶ T.panel q m)
    (g : S.up.panel q.up m ⟶ T.up.panel q.up m) : Prop :=
  (S.pStar q m).hom ≫ P.diagStar.map f = g ≫ (T.pStar q m).hom

variable {m : ℕ} [NeZero m]
variable {f : S.panel q m ⟶ T.panel q m}
variable {g : S.up.panel q.up m ⟶ T.up.panel q.up m}

lemma Scans.unique {g'} (h : Scans f g) (k : Scans f g') : g = g' := by
  rw [← cancel_mono (T.pStar q m).hom]
  exact h.symm.trans k

lemma Scans.cost (k : Scans f g) (r s : ℝ) :
    h (S.pBox q m r) ((T.pBox q m s).preimage f) =
      h (S.up.pBox q.up m r) ((T.up.pBox q.up m s).preimage g) := by
  rw [← h_diagStar,P3.Zoom.transfer,P3.Zoom.transfer,Part.star_preimage]
  change h (P3.Zoom.transfer _) ((P3.Zoom.transfer _).preimage (P.diagStar.map f)) = _
  rw [← pStar_image,← pStar_image,h_image,← Part.preimage_comp,k, Part.preimage_comp,
    Part.preimage_image_of_mono]

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
