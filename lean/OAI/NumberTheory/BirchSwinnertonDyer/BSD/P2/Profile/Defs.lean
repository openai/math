module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open Common P1

variable (p q : Profile) (F : Level)

/-- Balanced Signal at level `F`. Intended when `p.AtLevel F`. -/
@[expose] def signalDown (g : F.G) (t : ℝ) : ℝ :=
  Real.exp (t / 2) * p.down F ⟨t, g⟩

/-- Fourier matrix at the ordinate `y`. Intended when `p.AtLevel F`. -/
@[expose] def fourier (r : Irr F.G) (y : ℝ) : r.Mat :=
  P1.fourier r (p.signalDown F) (center y)

def IsNull : Prop :=
  let F := p.level.choose
  ∀ (r : Irr F.G) (y : ℝ), mult r y ≠ 0 → p.fourier F r y = 0

def energy : ℝ :=
  let F := p.level.choose
  spectralEnergy F (p.signalDown F)

/-- Twice the real polarization. For BV profiles. -/
@[expose] def cross : ℝ := (p + q).energy - p.energy - q.energy

lemma isNull_def : p.IsNull ↔
    let F := p.level.choose
    ∀ (r : Irr F.G) (y : ℝ), mult r y ≠ 0 → p.fourier F r y = 0 := by
  rfl

lemma energy_def : p.energy = spectralEnergy p.level.choose (p.signalDown p.level.choose) := by
  rfl

lemma energy_nonneg : 0 ≤ p.energy :=
  spectralEnergy_nonneg _ _

lemma energy_add : (p + q).energy = p.energy + q.energy + p.cross q := by
  unfold cross
  ring

lemma cross_comm : p.cross q = q.cross p := by
  unfold cross
  rw [add_comm p]
  ring

@[simp] lemma signalDown_zero : signalDown 0 F = 0 := by
  ext
  simp [signalDown, down]

@[simp] lemma signalDown_add : (p + q).signalDown F = p.signalDown F + q.signalDown F := by
  ext; exact mul_add ..

@[simp] lemma signalDown_sub : (p - q).signalDown F = p.signalDown F - q.signalDown F := by
  ext; exact mul_sub ..

@[simp] lemma signalDown_neg : (-p).signalDown F = -p.signalDown F := by
  ext; exact mul_neg ..

@[simp] lemma signalDown_smul (a : ℝ) : (a • p).signalDown F = a • p.signalDown F := by
  ext; exact mul_left_comm ..

lemma AtLevel.signalDown_res {p F} (hp : AtLevel p F) (g : GQ) (t : ℝ) :
    p.signalDown F (F.res g) t = p.bal ⟨t,g⟩ :=
  congrArg _ (hp.down_resTime ⟨t,g⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
