module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Climate
public import OAI.Analysis.Fourier.RectangularTorus.Definition
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Fourier.RectangularTorus.Lattice

/-!
# Raw poses and weather in the secant experiment

A horizon covers a complete life, including all displayed ages.
Even if there is no matching to neighbors, a (full or low) slot
challenge gets secant bounds up through the posed frame data.

`current` and `arm` refer to item (3) in Lemma 11.1 of Paper V;
`main` to placement only (boost slot there set to zero).
Here we also record the velocity controls in slot coordinates.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon
open Analysis.AsymptoticField Set StableCascade.PhysicalCascade StableCascade.Mesh StableCascade.FrameRegistration.Raw
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

variable [Scale] [Params] [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command] [PoseLine]
variable {i : ℕ}

set_option synthInstance.maxSize 2000 in
structure Stage (c : Challenge i) : Prop where
  bundle : c.P.Bill (high 880 i) (fun b => PoseLine.bundle (c.s b))
  scale : c.P.Bill (high 880 i) (fun b => FrameRegistration.Raw.m (PoseLine.bundle (c.s b)))
  α (t) : c.P.Bill (high 880 i) (fun b => α (PoseLine.bundle (c.s b)) t)
  warp (t) : c.P.Bill (high 880 i) (fun b => warp (PoseLine.bundle (c.s b)) t)
  regular (t) : c.P.Bill (high 880 i) (fun b => regular (PoseLine.bundle (c.s b)) t)
  portJ (t) : c.P.Bill (high 880 i) (fun b => portJ (PoseLine.bundle (c.s b)) t)
  snapshot (t) : c.P.Load (high 880 i) (high 880 i)
    (fun b => look (PoseLine.bundle (c.s b)) t)
  current {t} : t ∈ Age.R.life i → c.P.Frames (high 880 i) (high 880 i)
    (fun b => FrameRegistration.Raw.F (PoseLine.bundle (c.s b)) t)
  main {t} : t ∈ Age.R.life i → c.P.Frames (high 880 i) (high 880 i)
    (fun b => FrameRegistration.Raw.P (PoseLine.bundle (c.s b)) t)
  arm {t} : t ∈ Age.R.life i → c.P.Frames (high 880 i) (high 880 i)
    (fun b => arm i (PoseLine.bundle (c.s b)) t)
  gust (t) : c.P.Jets (PhysicalCascade.m+2) (PhysicalCascade.m+1) PhysicalCascade.m (high 956 i)⁻¹ (high 955 i)⁻¹
    (fun b => Command.gust (c.s b) t) univ
  gust_support (b t) {x} : Mesh.gust (c.s b) t x ≠ 0 → ‖x‖ ≤ acr 1068 i

class StageReady : Prop where
  good : Ev i, ∀ c : Challenge i, Stage c

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

/-!
## Weather entering the chambers

Pose introduces a loss of derivatives here: at base furnish
`m+2`, then lose one spatial derivative per secant order for
the imposed errors. The estimates on actual deployments get
this to fit *despite* the loss, using recovery by parabolic
smoothing (report estimates and velocity estimates).

No loss of regularity here on the port jets or incoming wall,
nor on the Main environment proper.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon
open Analysis.AsymptoticField Set StableCascade.PhysicalCascade
  StableCascade.Mesh ClimateLine StableCascade.AmbientField.Climate
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

variable [Scale] [Params] [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command]
  [Valve] [ClimateLine] [AmbientField.Climate]
variable {i : ℕ}

/-- Price on posed assignment edits. -/
def tariff (i : ℕ) := Real.exp (-(xFund i ^ (0.982 : ℝ)))

structure Front (c : Challenge i) : Prop where
  fog (t) : c.P.Jets (m+2) (m+1) m 1 (high 890 i)
    (fun b => (fog (c.s b)).1 t) univ
  sky (t) : c.P'.Jets (m+2) (m+1) m 1 (high 890 i)
    (fun b => (sky (c.s b)).1 t) univ
  scale : c.P'.Bill (high 890 i) (fun b => (ClimateLine.sky (c.s b)).2)
  env : c.P'.Bill (high 890 i) (fun b => env (c.s b))
  charge : c.P'.Jets (m+2) (m+1) m (tariff i) (tariff i)
    (fun b => Valve.charge (c.s b)) univ
  eJets (t) : c.P'.Jets (m+2) (m+1) m (high 954.9 i)⁻¹ (high 954.9 i)⁻¹
    (fun b => e (c.s b) t) univ
  eCore (t x) : 0.18 ≤ t → ‖x‖ ≤ AmbientField.P i / 4 → 0.77 ≤ Almanac.D i t x →
    c.P'.Bill (chilly 0.0024 i) (fun b => curl (e (c.s b) t) x)

class FrontReady : Prop where
  good : Ev i, ∀ c : Challenge i, Front c

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

/-! ## Packet periodization (also for chamber edits) -/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec

open Set
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

lemma Jets.periodize {P : Sec} {k₀ k₁ k₂ : ℕ} {A₀ A : ℝ} {f : Fork → R3 → R3} {L R : ℝ}
    (h : P.Jets k₀ k₁ k₂ A₀ A f univ) (l : 0 < L) (r : R < L / 2)
    (supp : ∀ b, Function.support (f b) ⊆ Metric.closedBall 0 R) :
    P.Jets k₀ k₁ k₂ A₀ A (fun b => periodize L (f b)) univ := by
  refine .of_read (fun g x _ => ?_)
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox l x
  apply ((h.read g _ trivial).shift (a := perShift L k)).congr
  filter_upwards [eventually_periodize_shift (E := R3) l r hk] with y hy
  rw [g.read_apply, g.read_apply, add_comm _ y]
  simp_rw [hy _ (supp _)]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec
