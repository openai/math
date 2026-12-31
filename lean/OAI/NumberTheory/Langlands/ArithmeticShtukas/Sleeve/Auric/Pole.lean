module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Spokes
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Sampled

/-!
One rigid ruler gives literally the same packet data for the
sonic reading at any width. This exploits the button-announcement
format; no width comparison of arbitrary tuner packets is attempted.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT Mountain Sweep Probe ArithmeticGeometry.Langlands.Slot

namespace Auric

variable (x : Auric K S A U)

abbrev gear := (x.x.boat x.m).M

structure Pole (d : ℕ) where
  ruler : Ruler x.gear Idle (Line ℚ (one d))
  calibrated (w) : ruler.Calibrated (x.bill w).edict x.b.stencil
  sampled (v w t) : (x.x.pair v w).Sampled U x.F x.m (ruler.sheet t)

variable {x} {d : ℕ}

abbrev Pole.sheet (f : x.Pole d) (u : ℚ) := f.ruler.sheet (bundle (one d) (pt u))

abbrev Pole.rods [MintLaw] (f : x.Pole d) : x.Rods d :=
  fun w => (f.calibrated w).pencil

abbrev Pole.wave (f : x.Pole d) (w : Width) (u : ℚ) : (x.bill w).edict.Packet :=
  ⟨f.sheet u, (f.calibrated w).accepts _⟩

def Days (x : Auric K S A U) (d : ℕ) : Prop :=
  ∃ p : x.x.Helms, ∃ s, x.F.light s = d ∧
    ∀ w, ∃ i, (x.x.years w).Age U p s i x.F x.m

theorem Days.pole [Forge.DialLaw] (days : x.Days d)
    (pos : x.b.Positive) : Nonempty (x.Pole d) := by
  obtain ⟨p, s, light, age⟩ := days
  let b : Width := ⟨1, one_pos⟩
  have ok := pos.lot light
  have both (v w) : (x.x.pair v w).Both U p s x.F x.m := ⟨age v, age w⟩
  obtain ⟨z, r, _⟩ := (age b).choose_spec.freshWheel ok Usage.empty
  let z' w : (x.x.years w).Floatwheel p x.m (x.b.lot d) := z
  have ready (w) : (z' w).Ready U x.F :=
    ((both b w).ready ok z).mp r
  have full (i : x.F) : 0 < x.F.extend x.b.ray i := by simpa using pos i
  exact ⟨⟨z.ruler,
    fun w => (ready w).calibrated (age w).choose_spec,
    fun v w t => (both v w).sampled ok (fun i => ⟨(), full i⟩) (ready v) t⟩⟩
