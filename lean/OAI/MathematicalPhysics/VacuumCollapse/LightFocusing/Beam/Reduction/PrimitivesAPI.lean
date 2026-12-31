module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Primitives
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Turns

/-!
# Pointwise symbol API
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Stat.Rf
open SmoothBranching.Micro (eucl)
open SmoothBranching.Stat.Rf.F (size normal)
local notation "ii" => Complex.I

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G] [Turns G]

/-- Good order-zero real gauge symbol on an adapted background. -/
structure WellGauged (g : Mat 4 4 → V 3 → MatC E G) : Prop where
  cd {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry g) (m, ξ)
  scale {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0) {s : ℝ} (hs : 0 < s) :
    g m (s • ξ) = g m ξ
  neg {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0) :
    g m (-ξ) = (g m ξ).map (starRingEnd ℂ)
  turn {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0) {R : Mat 3 3} (hR : IsTurn R) :
    mtx (rotate R) * g m ξ = g (rotate R m) (rotate R ξ) * mtx (rotate R)

end

section

variable (m : Mat 4 4) (ξ : V 3)

/-- Symbol identities at a valid coframe-frequency pair. -/
structure GaugeIdentities : Prop where
  /-- Damping torsion. Combine the evolution row (curl of the mixed
  component) with `plug` times the spatial equation (div constraint).
  Here the probe `c` tests the symbol *without* the Fourier factor i. -/
  damps_tors (b : CV LegSp) (c : ℂ) :
    cross3 ξ (probe c (twist m ξ *ᵥ b))
      + probe c (plug m ξ *ᵥ (mtx (contract3 ξ) *ᵥ b)) =
    (2 * eucl ξ) • probe (c * ii) b

  /-- Damping the H charge. Same probe convention. -/
  damps_charge (p : CV HP) (c : ℂ) :
    -contract3 ξ (tail (EAinv m (probe c (addition m ξ *ᵥ p)) (probe c p))) =
    eucl ξ • probe (c * ii) p

  /-- Combining listen with V₀ is particularly simple. -/
  listen_V₀ (σ c v) :
    probe c (listen m σ ξ *ᵥ (topV₀ m ξ *ᵥ v)) =
    readTT m σ ξ (probe (c * ii) v).1

  topSpin_song (σ v) :
    topSpin m ξ *ᵥ song m σ ξ v = ii • enc (pwSpin m σ ξ v)

  song_tt (σ v) :
    song m σ ξ (tt (normal m σ ξ) v) = song m σ ξ v

  song_reverse (σ v) :
    song m (!σ) (-ξ) v = star (song m σ ξ v)

  song_scale (σ) {s : ℝ} (hs : 0 < s) (v) :
    song m σ (s • ξ) v = s • song m σ ξ v

  song_turn {R} (hR : IsTurn R) (σ v) :
    mtx (rotate R) *ᵥ song m σ ξ v =
    song (rotate R m) σ (rotate R ξ) (rotate R v)

  listen_song (σ v) :
    listen m σ ξ *ᵥ song m σ ξ v = enc (tt (normal m σ ξ) v)

  cd_song (σ v) :
    ContDiffAt ℝ ∞ (fun z : Mat 4 4 × V 3 => song z.1 σ z.2 v) (m, ξ)

  cd_listen (σ) :
    ContDiffAt ℝ ∞ (fun z : Mat 4 4 × V 3 => listen z.1 σ z.2) (m, ξ)

end

class PrimitivesAPI : Prop where
  well_timeLeg : WellGauged timeLeg
  well_timeSpin : WellGauged timeSpin
  well_twist : WellGauged twist
  well_plug : WellGauged plug
  well_addition : WellGauged addition

  lin_song (m σ ξ) : IsLinearMap ℝ (song m σ ξ)

  gauge {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0) : GaugeIdentities m ξ

lemma sing_enc [PrimitivesAPI] (m σ ξ v) : sing m σ ξ *ᵥ enc v = song m σ ξ v :=
  cols_enc (PrimitivesAPI.lin_song ..) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
