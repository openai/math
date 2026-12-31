module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Horn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Model-AF upgrade: linear radiation profile

Cf. CLK W5b–c.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## Domains -/

/-- Far chart domain including scri (`pier`); interior (`channel`). -/
def pier : Set (V 4) := {x | sp x ≠ 0 ∧ x 0 ∈ Ico 0 (9/4)}
def channel : Set (V 4) := {x | sp x ≠ 0 ∧ x 0 ∈ Ioo 0 (9/4)}

lemma isOpen_channel : IsOpen channel :=
  (isOpen_ne_fun continuous_sp continuous_const).inter
    (isOpen_Ioo.preimage (continuous_apply 0))

lemma channel_pier : channel ⊆ pier := fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩

lemma zone_pier {x} (h : x ∈ pier) : Static.Zone 0 x :=
  ⟨Static.outer_zero.mpr h.1, lt_of_lt_of_le (by norm_num) h.2.1, h.2.2⟩

lemma dil_channel {R : ℝ} (hr : 0 < R) : MapsTo (Static.dil R) channel channel := by
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [Static.sp_dil]
  exact smul_ne_zero hr.ne' hx.1

lemma tx_channel {x} (hx : x ≠ 0) : tx 2 x ∈ channel :=
  ⟨by simpa using hx, by norm_num⟩

lemma ramp_channel [Static.API] {G} (h : G ∈ Ioo 0 1) :
    MapsTo (ramp 0 G) (tube G) channel := by
  intro x hx
  have r := ramp_flat h.1 h.2.le hx
  exact ⟨Static.outer_zero.mp r.zone.1, r.zero_pos, r.zone.2.2⟩

/-! ## Comparing actual and proxy -/

/-- The actual homogeneous profile `γ` comes with a proxy `γ'` with
very many controlled derivatives in the interior. Each is a variation
of the *unphysical* metric. -/
structure WaveProfile (l k : ℕ) (γ γ' : Met) : Prop where
  cd {x} : x ∈ pier → ContDiffAt ℝ l γ x
  symm {x} : x ∈ channel → (γ x).IsSymm
  scale {x R} : x ∈ channel → 0 < R →
    Coord.pullback (Static.dil R) γ x = R⁻¹ • γ x
  cd' {x} : x ∈ channel → ContDiffAt ℝ k γ' x
  symm' {x} : x ∈ channel → (γ' x).IsSymm
  high {x} : x ∈ channel →
    Tracks k atTop w1 0 (fun R => Coord.pullback (Static.dil R) γ') x
  low {x} : x ∈ channel →
    Tracks l atTop w3 (fun R => R⁻¹ • γ) (fun R => Coord.pullback (Static.dil R) γ') x

/-- Linearized vacuum equations and data, inside a nonlinear family
of metric tensors. Property of a *physical* family. -/
structure Radiation (b : Bass) (g : ℝ → Met) : Prop where
  ricci {G : ℝ} {x} : G ∈ Ioo 0 1 → x ∈ tube G →
    HasDerivAt (fun s => Coord.ricci (Coord.pullback (ramp 0 G) (g s)) x) 0 0
  trace {G : ℝ} {z} : G ∈ Ioo 0 1 → z ≠ 0 →
    HasDerivAt (fun s => Coord.sliceData (Coord.pullback (ramp 0 G) (g s)) 0 z)
      ((Plane.data 0 b.B - Data.euclidean) z) 0

/-- Power supplies this profile before adjusting to DN gauge, including a
robust version of the linearized equations allowing the adjustment by
coordinate displacement in the far chart. -/
structure Ripple (b : Bass) (γ γ' : Met) : Prop extends WaveProfile 900 (b.j + 100) γ γ' where
  van : ∃ H : V 4 → ℝ, (∀ x ∈ pier, ContDiffAt ℝ 900 H x) ∧
    ∀ x ∈ channel, bil (γ x) x x = (x 0)^3 * H x
  propagate (φ : ℝ → Map4) (g : ℝ → Met) :
    (∀ x ∈ channel, φ 0 x = x) →
    (∀ z ≠ 0, ∀ᶠ p : ℝ × V 3 in 𝓝 (0,z), φ p.1 (tx 2 p.2) = tx 2 p.2) →
    (∀ x ∈ channel, ContDiffAt ℝ 4 (Function.uncurry φ) (0,x)) →
    (∀ x ∈ channel, ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x),
      g p.1 p.2 = Coord.pullback (φ p.1) (Far.phys (Static.h 0 + p.1 • γ)) p.2) →
    Radiation b g

class PowerAPI : Prop where
  ripple (b : Bass) : ∃ γ γ', Ripple b γ γ'

/-- Clock supplies the adjusted profile for use in Tide. -/
structure Pulse (b : Bass) (ν ν' : Met) (m : ℝ → Met) : Prop
    extends WaveProfile 800 (b.j + 50) ν ν' where
  outgoing {x} : x ∈ channel → ∀ v, Far.dt x ⬝ᵥ v = 0 →
    bil (ν x) (Pi.single 0 1) v = 0
  incoming {x} : x ∈ channel → bil (ν x) x x = 0
  trial_cd {x} : x ∈ channel → ContDiffAt ℝ 800 (Function.uncurry m) (0,x)
  trial_zero {x} : x ∈ channel → m 0 x = Static.h 0 x
  vel {x} : x ∈ channel → HasDerivAt (fun s => m s x) (ν x) 0
  laws : Radiation b (fun s => Far.phys (m s))

class ClockAPI : Prop where
  pulse (b : Bass) : ∃ ν ν' m, Pulse b ν ν' m

/-- Joint regularity in arbitrary parameters. -/
lemma ricci_cd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ∞ω} {f : P → Met} {q : P × V 4}
    (h : ContDiffAt ℝ (k+2) (Function.uncurry f) q) (hd : (f q.1 q.2).det ≠ 0) :
    ContDiffAt ℝ k (fun p : P × V 4 => Coord.ricci (f p.1) p.2) q := by
  have hs : ContDiffAt ℝ (k+2) (fun p : V 4 × P => f p.2 p.1) q.swap :=
    h.comp (f := Prod.swap) q.swap (contDiffAt_snd.prodMk contDiffAt_fst)
  have hr := (((hs.tendsCAt (l := pure ())).riemannUp_slice (k := k) le_rfl hd).contDiffAt).comp q
    (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
  simp only [contDiffAt_pi] at hr
  exact contDiffAt_matrix.mpr fun i j =>
    ContDiffAt.sum (s := Finset.univ) fun a _ => hr a i a j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model
