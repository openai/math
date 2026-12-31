module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Troupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Radiance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DPalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearMean

/-!
# Interface for launching the waves on the cylinder

This part of V.D constructs the linear waves used in generating statistical
metrics. Represents V.D2–3: deterministic field construction, covariance
and stress estimates; also includes open prices on the constructed waves
and insertions.

* `Troupe.Good` is the main output: global estimates on the fields,
  insertion/cost bounds, rough and smooth mean stress approximation.
* `Scene` records more detailed **local** properties: the analytic
  representation of fields per launch, wave packets constituting the state,
  the horizontal covariance. Useful both for the plane-wave rules in the
  cubic estimate and for analysis of the fields on a spacelike graph.
* `LaunchAPI` joins these. The fields in the global and local estimates are
  directly related: they are all built from `crew`, with no relabeling of
  coordinates or change of parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set Troupe EAlg

section
variable {Ω I : Type}

abbrev Tracks (Ω I : Type) := Ω → V 4 → I → ℂ

/-- At each time stack the spatial Fourier transforms of the fields
into an operator from noise space. -/
def stack (z : Tracks Ω I) (t : ℝ) : Op Ω (Λ 3 × I) :=
  liftK fun k s => vanalyze (fun x => z s (tx t x)) k

theorem stack_unit (z : Tracks Ω I) (t : ℝ) (s : Ω) :
    stack z t (unit s) = vanalyze (fun x => z s (tx t x)) :=
  funext fun k => mat_liftK (fun k s => vanalyze (fun x => z s (tx t x)) k) k s

attribute [irreducible] stack

/-- Stack the time derivatives. -/
def stack' [Fintype I] (z : Tracks Ω I) (t : ℝ) : Op Ω (Λ 3 × I) :=
  stack (fun s => pd 0 (z s)) t

end

abbrev Prompt (Ω : Type) := Tracks Ω SymIx

/-- The covariance error:
horizontal covariance minus quantized scalar spectrum (left).
The spectrum is deliberately taken at base. -/
def shadowError {Ω : Type} (c : Chart) (d : Core) (k p : ℝ) (j : ℤ)
    (z : Prompt Ω) (t : ℝ) : FOp 3 SymIx SymIx :=
  stack z t ∘ₗ adj (stack z t) -
    op k 0 (fun v => song c p d.g d.launch j t v • 1)

local notation "N" => Freq.N

section
variable [Freq]

/-- Some additional regularity on the gradient gives improved covariance
estimates (in operator norm). -/
def Boost (δ : ℝ) (w : Hy Tensor) : Prop :=
  ∀ i : Fin 4, CNice subpow (knee N) (radius N δ * knee N ^ (0.995 : ℝ)) (Cyl.rpd i w)

/-- Estimates on a state. Includes spatial spectral control on the
time cap with an age budget. -/
structure Resonant (c : Hy Chart) (F : Hy Wave.Gen)
    (z : Family (Prompt NoiseSlot)) : Prop where
  carried (s : Family NoiseSlot) : Wave.Carried c N F (z s)
  deriv : Ev (OpDerivOn univ (stack z) (stack' z))
  support : Ev (∀ t, OutSupp (Wave.box c N) (stack z t) ∧
    OutSupp (Wave.box c N) (stack' z t))
  bound (t : Hy ℝ) : OBd subpow 1 1 (stack z t) 1
  packed {t : Hy ℝ} : Ev (t ∈ propCap) → ∀ s : Family NoiseSlot,
    Packed (Chart.age c t) N (fun x => z s (tx t x))
  defect {t : Hy ℝ} : Ev (t ∈ propCap) →
    OBd subpow 1 1 (stack' z t - op capFreq 0 (F t) ∘ₗ stack z t)
      (N ^ (-500 : ℝ))

/-- Estimates on the horizontal covariance error. -/
structure Shadow (c : Hy Chart) (d : Hy Core) (j : Hy ℤ) (δ : ℝ)
    (u : Hy Seed) (z : Family (Prompt NoiseSlot)) : Prop where
  soft {t : Hy ℝ} : Ev (t ∈ propCap) →
    OBd subpow 1 1 (shadowError c d capFreq N j z t) (N ^ (-δ))
  boost : Boost δ u.1 → ∀ {t : Hy ℝ}, Ev (t ∈ propCap) →
    OBd subpow 1 1 (shadowError c d capFreq N j z t) (N ^ (-0.005 : ℝ))
  hs : Strong δ u → ∀ {t : Hy ℝ}, Ev (t ∈ propCap) →
    OBall (Chart.age c t) 1 (vecOp (shadowError c d capFreq N j z t))
      (N⁻¹ * (noiseWeight N)⁻¹)

/-- The estimates at a single launch and insertion. -/
structure Audition (c : Hy Chart) (d : Hy Core) (j : Hy ℤ) (m : Hy Wave.MassSym)
    (f : Hy Wave.Frame) (δ : ℝ) (u : Hy Seed) (bs : Family (Backstage NoiseSlot)) : Prop where
  fine : Wave.Fine N (knee N) (radius N δ) (Wave.enter c j u.1)
  resonant : Resonant c (f.F (Wave.enter c j u.1)) (bs.state u j)
  shadow : Shadow c d j δ u (bs.state u j)
  wave : Ev (∀ s, bs.emit .wave u j s =
    Wave.send capFreq (f.H (Wave.enter c j u.1)) (bs.state u j s))
  mass : Ev (∀ s, bs.emit .mass u j s =
    Wave.send capFreq (Wave.fee c N m) (bs.state u j s))
  slot (x : Hy (V 4)) (s : Family NoiseSlot) :
    ‖bs.slot N c u j x s -
      Wave.see c j (Wave.send capFreq (f.J (Wave.enter c j u.1)) (bs.state u j s)) x‖
      ≲ₛ N ^ (-500 : ℝ)
  continuous : Ev (∀ s, ContinuousOn (fun x => bs.slot N c u j x s) {x | x ≠ 0})

/-- The local estimates at a single macro background. -/
structure Scene [Wave.Data] (c : Hy Chart) (d : Hy Core)
    (m : Hy (ℤ → Wave.MassSym)) (P : Hy ℕ) (δ : ℝ)
    (bs : Family (Backstage NoiseSlot)) : Prop where
  exact : ∃ n : ℕ, Ev (bs.Exact P n)
  reserve : Ev (∀ u (s : NoiseSlot), s.1 = true → (bs.toTroupe N c).wave u s = 0)
  singer : Singer c N d.g d.launch
  ready (j : Hy ℤ) : Wave.Ready c N d (m j)
  audition {u : Hy Seed} (hu : Small δ u) (j : Hy ℤ) :
    Audition c d j (m j) (Wave.make c N d j (m j)) δ u bs
  wave {u : Hy Seed} (hu : Small δ u) :
    Ev (∀ s x, x ≠ 0 → ContDiffAt ℝ 2 ((bs.toTroupe N c).wave u s) x)

end

/-- Seam joining the launching construction to the rest of the
cylinder-statistics construction.

First a small exponent threshold is obtained (depending on the whole
admissible set of backgrounds). The actual launch algorithm is available
for smaller thresholds and sufficiently small remaining exponent.
It is a *single internal function* for the entire set of backgrounds.
-/
class LaunchAPI [Wave.Data] : Prop where
  perform [Freq] [Later] {K : Hy (Set Core)} {P : Hy ℕ}
      {op : Hy Divider} {c : Hy Chart} :
    Regime K P → Chart.Valid c → (∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Mass.Day c d) →
    Divider.Good op →
    ∃ a : ℝ, 0 < a ∧ ∀ ag δ : ℝ, GoodAg ag → ag ≤ a → GoodDelta ag δ →
      ∃ crew : Family (Core → Backstage NoiseSlot),
        Troupe.Good K P ag δ (fun d => (crew d).toTroupe N c) ∧
        ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) →
          Scene c d (Mass.budget c d (op.face d)) P δ (crew d)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
