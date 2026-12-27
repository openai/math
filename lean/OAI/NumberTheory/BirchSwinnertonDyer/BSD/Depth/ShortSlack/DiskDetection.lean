module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.LowerPowers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.ShortSlack.DiskDetectionImpl

/-! # Projection detection — specialization to disk, square-root union

See OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Detection for local propagators and DiskDetectionImpl for the
corresponding result after substitution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3 Vol Germ Precision

namespace BSD.Depth.ShortSlack

variable {R : Probe} [R.Saturated] {S : ShortComplex (EntCat (Ban ℂ R))}
  {P : S ⟶ S} {s t u : Speed}
  (h : ShortSlack S s t u) (b : EndSlack P s t u)
  (i : Index) (D : Disk)

theorem detected
    (hq : IdempotentOnH ((growth (O i D)).mapShortComplex.map P)) :
    Lv.Detected (h.compare (O i D) b) := by
  exact h.detected_disk b i D hq

open ShortComplex

/-- Comparison as an isomorphism if the projector comes with an
idempotence homotopy with slack. -/
def diskImageIso {l : S.X₂ ⟶ S.X₁} {r : S.X₃ ⟶ S.X₂}
    (hl : SpeedSlack l t s) (hr : SpeedSlack r u t)
    (e : P.τ₂ ≫ P.τ₂ - P.τ₂ = l ≫ S.f + S.g ≫ r) :
    image (homologyMap ((O i D).mapShortComplex.map (h.stageP b))) ≅
      image (homologyMap ((growth (O i D)).mapShortComplex.map P)) :=
  letI := (h.detected b i D (idempotentOnH_map _ l r e)).iso (h.stage_idempotent _ b hl hr e)
  asIso (h.compare (O i D) b)

end BSD.Depth.ShortSlack

end OAI.NumberTheory.BirchSwinnertonDyer
