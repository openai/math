module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Core API of the gas renderer

The bundle `Sound k g` records well-posedness and qualitative properties
through order `k` in metric `g`. In particular:
* `sol`: `light` solves the transport equation.
* `unique`: uniqueness from the launch trace even on a region bounded
  by a future outflow latitude.
* `linearization`: `dLight` solves the formally linearized problem.
* First variation linear and equal to the directional derivative.
* Positive dilation covariance.
* Regularity in uniformly local C spaces.

`CoreAPI`: this all holds for a periodic metric satisfying the gentleness
condition for `k`, and throughout a neighborhood (metrics there needn't
be periodic). We impose `k ≥ 8`.

Most statements cover both conventions for the launch slot: `ℓ = 2`,
brightness itself (signed), or `ℓ = 1`, signed square root.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Inputs and outputs -/

def input (ℓ : ℕ) (F : Launch) : Launch :=
  if ℓ = 1 then F ^ 2 else F

def dInput (ℓ : ℕ) (F H : Launch) : Launch :=
  if ℓ = 1 then (2 : ℝ) • (F * H) else H

def output (ℓ : ℕ) (d : Seed) : Light × Tensor :=
  (light d.1 (input ℓ d.2), stressField d.1 (input ℓ d.2))

def dOutput (ℓ : ℕ) (d e : Seed) : Light × Tensor :=
  (dLight d.1 (input ℓ d.2) e.1 (dInput ℓ d.2 e.2),
   dStress d.1 (input ℓ d.2) e.1 (dInput ℓ d.2 e.2))

theorem output_one (d : Seed) :
    output 1 d = (light d.1 (d.2 ^ 2), stressSeed d) := rfl

theorem output_two (d : Seed) :
    output 2 d = (light d.1 d.2, stressField d.1 d.2) := rfl

theorem dOutput_one (d e : Seed) :
    dOutput 1 d e =
      (dLight d.1 (d.2 ^ 2) e.1 ((2 : ℝ) • (d.2 * e.2)), dStressSeed d e) := rfl

theorem dOutput_two (d e : Seed) :
    dOutput 2 d e = (dLight d.1 d.2 e.1 e.2, dStress d.1 d.2 e.1 e.2) := rfl

def srcG (ℓ k : ℕ) : Gauge Seed :=
  (cdGauge k).prod (phaseGauge ℓ k)

def outG (k : ℕ) : Gauge (Light × Tensor) :=
  (phaseGauge 2 k).prod (cdGauge k)

variable {k j ℓ : ℕ} {g : Tensor}

theorem srcG_valid : (srcG ℓ k).Valid :=
  (cdGauge_valid k).prod phaseGauge_valid

theorem outG_valid : (outG k).Valid :=
  phaseGauge_valid.prod (cdGauge_valid k)

theorem srcG_ball {d : Seed} {r} :
    srcG ℓ k d r ↔ cdGauge k d.1 r ∧ phaseGauge ℓ k d.2 r := Iff.rfl

theorem outG_ball {u : Light × Tensor} {r} :
    outG k u r ↔ phaseGauge 2 k u.1 r ∧ cdGauge k u.2 r := Iff.rfl

theorem srcG_mem {d : Seed} :
    (srcG ℓ k).mem d ↔ (cdGauge k).mem d.1 ∧ (phaseGauge ℓ k).mem d.2 :=
  ⟨fun ⟨r, h⟩ => ⟨⟨r, h.1⟩, ⟨r, h.2⟩⟩, fun ⟨⟨r, h⟩, ⟨s, h'⟩⟩ => ⟨max r s,
    (cdGauge_valid k).mono h (le_max_left ..),
    phaseGauge_valid.mono h' (le_max_right ..)⟩⟩

theorem outG_mem {u : Light × Tensor} :
    (outG k).mem u ↔ (phaseGauge 2 k).mem u.1 ∧ (cdGauge k).mem u.2 :=
  ⟨fun ⟨r, h⟩ => ⟨⟨r, h.1⟩, ⟨r, h.2⟩⟩, fun ⟨⟨r, h⟩, ⟨s, h'⟩⟩ => ⟨max r s,
    phaseGauge_valid.mono h (le_max_left ..),
    (cdGauge_valid k).mono h' (le_max_right ..)⟩⟩

theorem srcG_lower (hjk : j ≤ k) {d : Seed} {r} (h : srcG ℓ k d r) :
    srcG ℓ j d r :=
  ⟨CdBall.lower h.1 hjk, PhaseBall.of_le h.2 hjk⟩

theorem outG_lower (hjk : j ≤ k) {u : Light × Tensor} {r} (h : outG k u r) :
    outG j u r :=
  ⟨PhaseBall.of_le h.1 hjk, CdBall.lower h.2 hjk⟩

theorem phase_mem_lower {n : ℕ} {F : Phase n} (h : (phaseGauge ℓ k).mem F) (hjk : j ≤ k) :
    (phaseGauge ℓ j).mem F :=
  h.imp fun _ h => PhaseBall.of_le h hjk

/-! ## Uniqueness -/

/-- Domain for reading out a solution: all of `X`, or a region `lat < α`
with positive outflow. -/
def ReadZone (g : Tensor) (S : Set (V 4)) : Prop :=
  S = X ∨ ∃ α : ℝ, S = region α ∧ 0 < α ∧
    ∀ x : V 4, x ≠ 0 → lat x = α →
      ∀ p : V 3, rad p = 1 →
        0 < fderiv ℝ lat x (Bichar.tang (met g x) p)

theorem ReadZone.subset {S} (h : ReadZone g S) : S ⊆ X := by
  rcases h with rfl | ⟨α, rfl, _⟩
  · exact le_rfl
  · exact fun _ hu => hu.1

/-- We only ask for the equation on the unit shell. -/
structure SolOn (g : Tensor) (S : Set (V 4)) (B : Launch) (F U : Light) : Prop where
  diff (x) : x ∈ S → ∀ p, rad p = 1 →
    DifferentiableAt ℝ (Function.uncurry U) (x, p)
  bounded : ∃ C : ℝ, ∀ x ∈ S, ∀ p, rad p = 1 → |U x p| ≤ C
  trace (y p) : tx 0 y ∈ S → rad p = 1 → U (tx 0 y) p = B y p
  forced (x p) : x ∈ S → rad p = 1 → transport (met g) U x p = F x p

variable {B : Launch} {F U : Light}

theorem SolWith.solOn (h : SolWith g B F U) {S} (hS : S ⊆ X) : SolOn g S B F U where
  diff _ hx _ _ := (h.phase.contDiffAt (hS hx)).differentiableAt (by simp)
  bounded := by
    obtain ⟨c, hc⟩ := h.reg
    exact ⟨c, fun _ _ _ _ => PhaseBall.abs_le hc⟩
  trace y p _ _ := congrFun (h.trace y) p
  forced x p hx hp := h.forced x p (hS hx) (rad_pos_iff.mp (by rw [hp]; exact zero_lt_one))

/-! ## Qualitative properties -/

/-- Facts about the output for input `d` with convention `ℓ`. -/
structure OutputLaw (k ℓ : ℕ) (d : Seed) : Prop where
  reg ⦃j : ℕ⦄ : j ≤ k → (srcG ℓ (j+1)).mem d → (outG j).mem (output ℓ d)
  dilate_output ⦃a : ℝ⦄ : 0 < a → dilate a (output ℓ d) = output ℓ (dilate a d)
  linearization ⦃e : Seed⦄ : (srcG ℓ 8).mem e →
    SolWith d.1 (dInput ℓ d.2 e.2) (dForceLight d.1 (output ℓ d).1 e.1) (dOutput ℓ d e).1
  d_reg ⦃e : Seed⦄ : (srcG ℓ 8).mem e →
    ∀ ⦃j : ℕ⦄, j+1 ≤ k → (srcG ℓ (j+2)).mem d → (srcG ℓ (j+2)).mem e →
    (outG j).mem (dOutput ℓ d e)
  add ⦃e f : Seed⦄ : (srcG ℓ 8).mem e → (srcG ℓ 8).mem f →
    dOutput ℓ d (e + f) = dOutput ℓ d e + dOutput ℓ d f
  smul ⦃e : Seed⦄ : (srcG ℓ 8).mem e → ∀ c : ℝ, dOutput ℓ d (c • e) = c • dOutput ℓ d e
  dilate_dOutput ⦃a : ℝ⦄ : 0 < a → ∀ ⦃e : Seed⦄, (srcG ℓ 8).mem e →
    dilate a (dOutput ℓ d e) = dOutput ℓ (dilate a d) (dilate a e)
  deriv_fst ⦃e : Seed⦄ : (srcG ℓ 8).mem e → ∀ x p,
    HasDerivAt (fun t : ℝ => (output ℓ (d + t • e)).1 x p) ((dOutput ℓ d e).1 x p) 0
  deriv_snd ⦃e : Seed⦄ : (srcG ℓ 8).mem e → ∀ x,
    HasDerivAt (fun t : ℝ => (output ℓ (d + t • e)).2 x) ((dOutput ℓ d e).2 x) 0
  deriv_fderiv_snd ⦃e : Seed⦄ : (srcG ℓ 8).mem e → ∀ x, x ≠ 0 →
    HasDerivAt (fun t : ℝ => fderiv ℝ (output ℓ (d + t • e)).2 x)
      (fderiv ℝ (dOutput ℓ d e).2 x) 0

structure Results (k : ℕ) (g : Tensor) : Prop where
  order : 8 ≤ k
  base : Base g
  cd : (cdGauge 8).mem g
  solve ⦃B : Launch⦄ ⦃F : Light⦄ : (phaseGauge 2 1).mem B → (phaseGauge 2 1).mem F →
    SolWith g B F (solveWith g B F)
  unique ⦃S : Set (V 4)⦄ ⦃B : Launch⦄ ⦃F U V : Light⦄ :
    ReadZone g S → SolOn g S B F U → SolOn g S B F V →
    ∀ x ∈ S, ∀ p, rad p = 1 → U x p = V x p
  law ⦃ℓ : ℕ⦄ ⦃B : Launch⦄ : ℓ = 1 ∨ ℓ = 2 → (phaseGauge ℓ 8).mem B → OutputLaw k ℓ (g, B)

structure Sound (k : ℕ) (g : Tensor) : Prop extends Results k g where
  near_results : ∃ r : ℝ, 0 < r ∧ ∀ g', cdGauge 8 (g' - g) r → Results k g'

class CoreAPI : Prop where
  sound_of_echo {k : ℕ} (hk : 8 ≤ k) {p : ℕ} (hp : 0 < p) {g : Tensor} :
    Echo p g → IsCd 8 g → Gentle k g → Sound k g

export CoreAPI (sound_of_echo)

namespace Sound

variable (hg : Sound k g)
include hg

theorem sol (hB : (phaseGauge 2 1).mem B) : Sol g B (light g B) :=
  hg.solve hB (show (phaseGauge 2 1 (n := 4)).mem 0 from ⟨0, phaseGauge_valid.zero⟩)

theorem law₁ (hB : (phaseGauge 1 8).mem B) : OutputLaw k 1 (g, B) :=
  hg.law (.inl rfl) hB

theorem law₂ (hB : (phaseGauge 2 8).mem B) : OutputLaw k 2 (g, B) :=
  hg.law (.inr rfl) hB

theorem unique_zone {S} (hS : ReadZone g S) (hB : (phaseGauge 2 1).mem B)
    (h : SolOn g S B 0 U) :
    ∀ x ∈ S, ∀ p, rad p = 1 → light g B x p = U x p :=
  hg.unique hS ((hg.sol hB).solOn hS.subset) h

theorem unique_global (hB : (phaseGauge 2 1).mem B)
    (h : SolOn g X B 0 U) (hz : U 0 = 0) (hp : ∀ x, Profile 2 (U x)) :
    light g B = U := by
  funext x
  have hc := (hg.sol hB).phase
  by_cases hx : x = 0
  · subst x
    rw [hz, hc.at_zero]
  exact (hc.profile x).ext (hp x) (by decide) (hg.unique_zone (.inl rfl) hB h x hx)

theorem near : ∃ r : ℝ, 0 < r ∧ ∀ g', cdGauge 8 (g' - g) r → Sound k g' := by
  obtain ⟨r, hr, h⟩ := hg.near_results
  refine ⟨r/2, by positivity, fun g' hg' => ⟨h _ ((cdGauge_valid _).mono hg'
    (half_le_self hr.le)), r/2, by positivity, fun g'' hg'' => h _ ?_⟩⟩
  simpa using (cdGauge_valid _).add hg'' hg'

theorem eventually_add_smul {h : Tensor} (hh : (cdGauge 8).mem h) :
    ∀ᶠ t : ℝ in 𝓝 0, Sound k (g + t • h) := by
  obtain ⟨r, hr, hnear⟩ := hg.near
  obtain ⟨C, hC⟩ := hh
  have hc : ContinuousAt (fun t : ℝ => |t| * C) 0 := continuousAt_id.abs.mul continuousAt_const
  filter_upwards [hc.eventually (gt_mem_nhds (a := r) (by simpa using hr))] with t ht
  apply hnear
  rw [add_sub_cancel_left]
  exact (cdGauge_valid 8).mono ((cdGauge_valid 8).smul t hC) ht.le

theorem dLight_sol {e : Seed} (hB : (phaseGauge 2 8).mem B) (he : (srcG 2 8).mem e) :
    SolWith g e.2 (dForceLight g (light g B) e.1) (dLight g B e.1 e.2) :=
  (hg.law₂ hB).linearization he

variable {d : Seed}

omit hg in
theorem law_seed (hd : Sound k d.1) (hd' : (phaseGauge 1 8).mem d.2) :
    OutputLaw k 1 d := hd.law₁ hd'

omit hg in
theorem deriv_stressSeed (hd : Sound k d.1) (hd' : (phaseGauge 1 8).mem d.2)
    {e : Seed} (he : (srcG 1 8).mem e) (x) :
    HasDerivAt (fun t : ℝ => stressSeed (d + t • e) x) (dStressSeed d e x) 0 :=
  (hd.law_seed hd').deriv_snd he x

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
