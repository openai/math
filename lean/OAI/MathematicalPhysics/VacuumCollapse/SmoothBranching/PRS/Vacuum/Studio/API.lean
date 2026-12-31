module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.StudioTape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Cross.Interfaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MusicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Fair

/-!
# Using the explicit tapes

External hypotheses on stations where the tape is run. A station
has chart, frequency, background and period. With suitable
regularity, tube and size hypotheses, the tape recovers all
statistical estimates of the V.D master.

For the path argument:

* `Play`: also a polynomial arc of such masters joining any desired
  station to that with doubled period.
* `Align`: agreement (modulo an injection of the noise slots) for
  two nearby frequencies. Enough to cross a jump in frequency.

These are pointwise tools: no hypothesis that, e.g., *one*
regularity budget works for all stations in the path.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

/-- Regularity and durability hypotheses.
The extra room and tube assumptions will allow uniform estimates,
even a *universal* choice of the small exponents of the master.
-/
structure ClearDay [Freq] (c : Hy Chart) (d : Hy Core) : Prop where
  bg : Background d
  weather : Weather d
  valid : Chart.Valid c
  room : Ev (∀ x, x ≠ 0 → Chart.Roomy c.B (d.g x))
  mild : ∃ (m : Hy ℕ) (δ C : Hy ℝ), Std 2 δ ∧ Std 2 C ∧
    Ev (0 < δ ∧ c.m ≤ m ∧ Chart.Mild m δ C d.g)

/-- Good set of stations with common frequency, chart and period. -/
structure Guard [Freq] (K : Hy (Set Core)) (c : Hy Chart) (P : Hy ℕ) : Prop where
  reg : Regime K P
  valid : Chart.Valid c
  clear ⦃d : Hy Core⦄ : Ev (d ∈ K) → ClearDay c d

section
variable [Tape]

/-- Interface for an admissible master: the statistical estimates
plus confirmation that the engine really is obtained by the
algorithm with the requisite estimates on its pieces. -/
structure Ad [Freq] (K : Hy (Set Core)) (P : Hy ℕ)
    (e : Family (Err.Engine NoiseSlot)) : Prop where
  quiet : Quiet K P Tape.ag Tape.δ (fun d => (e.troupe d).wave) (e.master N)
  spectral ⦃d : Hy Core⦄ : Ev (d ∈ K) → Spectral ((e.troupe d).wave 0)
  loops ⦃d : Hy Core⦄ : Ev (d ∈ K) → Ev (∀ s, Loops P ((e.troupe d).wave 0 s))
  plan : ∃ divider solve steps degree,
    Err.Setup ⟨K,P,Tape.ag,divider,solve,steps,degree⟩ Tape.δ e

theorem Ad.stationed [Freq] {K : Hy (Set Core)} {P : Hy ℕ}
    {e : Family (Err.Engine NoiseSlot)} (h : Ad K P e)
    {d : Hy Core} (hd : Ev (d ∈ K)) :
    Cross.Stationed Tape.ag Tape.δ d P e := by
  obtain ⟨_,_,_,_,h⟩ := h.plan
  exact ⟨_, rfl, rfl, h, hd⟩

/-- Run the recipe at good stations. Can also join P to 2P:
an arc of masters (parameter in the unit circle), extending
polynomially to the parameter plane in all the observables needed.
Quality even at nonstandard circle parameters. -/
class Play : Prop where
  ad [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ} :
    Guard K c P → Ad K P (Tape.engine N c P)
  double [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ} :
    Guard K c P → Regime K (2*P) →
      ∃ e : Family (ℝ × ℝ → Err.Engine NoiseSlot),
        Ev (e (1,0) = Tape.engine N c P ∧ e (0,1) = Tape.engine N c (2*P)) ∧
        Ev (∀ d ∈ K, ∀ g,
          LinePoly 5 (fun θ u => ((e θ).master N d u).X N g) ∧
          LinePoly 5 (fun θ => ((e θ).master N d 0).readA g)) ∧
        (∀ θ : Hy (ℝ × ℝ), Ev (θ.1^2 + θ.2^2 = 1) → Ad K (2*P) (e θ))

/-- For the joint realization at a deck: bring the quiet leg along
with local scene information. -/
class DeckAPI [Wave.Data] : Prop where
  live [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ} :
    Guard K c P →
      ∃ (crew : Family (Core → Backstage NoiseSlot)) (op : Hy Divider),
        Quiet K P Tape.ag Tape.δ (fun d => ((crew d).toTroupe N c).wave)
          (Tape.master N c P) ∧
        ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Mass.Day c d ∧
          Scene c d (Mass.budget c d (op.face d)) P Tape.δ (crew d)

end

/-- Regularity witnesses and chart calibration. -/
class RoomAPI : Prop where
  day [Freq] [Later] {c : Hy Chart} {d : Hy Core} : ClearDay c d → Mass.Day c d
  clear [Freq] [Later] {C : Hy Calendar} {c : Hy Chart} {d : Hy Core} :
    Calendar.Classic C → Ev (d ∈ C.K) → Chart.Valid c →
      Ev (c.m ≤ C.l) → Ev (∀ x, x ≠ 0 → Chart.Roomy c.B (d.g x)) → ClearDay c d
  room {C : Hy Calendar} :
    Calendar.Classic C →
      ∃ B : Hy ℝ, Std 1 B ∧ Ev (10^6 ≤ B) ∧
        Ev (∀ d ∈ C.K, ∀ x, x ≠ 0 → Chart.Roomy B (d.g x))

/-- Leading-wave agreement. For crossing between neighboring
frequencies and apertures (Tiny-close). -/
class Align [Tape] : Prop where
  pair (f g : Freq) {K : Hy (Set Core)} {c c' : Hy Chart} {P : Hy ℕ} {d : Hy Core} :
    @Later f → @Later g →
    @Guard f K c P → @Guard g K c' P → Ev (d ∈ K) →
    @Tiny f (g.N - f.N) → Ev (f.N ≤ g.N) →
    @Tiny f (c'.B - c.B) → Ev (c.m = c'.m) →
      ∃ ρ : Family (Slot f.N → Slot g.N), Ev (Function.Injective ρ) ∧
        Cross.Accord f g Tape.δ d P (Tape.engine f.N c P) (Tape.engine g.N c' P) ρ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio
