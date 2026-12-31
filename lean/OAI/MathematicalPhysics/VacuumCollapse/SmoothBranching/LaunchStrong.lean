module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Strong topology with boosts

Alongside `Launch.Wide` we use the strong topology from §Launch:
`CK_{3/2}` with mass and boost parameters. We subtract **exact** Schwarzschild
data in the slice determined by a boost. The boost parameter here is
unconstrained, the spatial part of a future unit velocity (we use only small
boosts in the existence statements).

We fix **isotropic** rest coordinates throughout (including in this model
subtraction) rather than `r_areal - m`. These are the coordinates in which
we have the exact end. Both conventions have the same leading term and differ
at the faster, square-summable weight, smoothly in the parameters: on a
rescaled unit annulus with scale R one has
`(r_areal - m) / R = ρ + (m/R)^2 / (4ρ)`
for rescaled isotropic radius ρ. So through all fixed derivative orders, the
coordinate change and the change to the rescaled induced pair, including scale
R on the second form, are order R⁻² (all formulas after rescaling are smooth
on compact neighborhoods of flat spacelike embeddings). Inside a compact
set we cut off the model, so our convention at rest also absorbs the higher
order difference between the exact metric and its linearization. Our formal
results just use the isotropic exact convention and do not depend on any
topology comparison.

Along with the definitions we give the launch-sequence convergence interface
and lifting results (as a class): any center has a Strong neighborhood
featuring all sufficiently small boosts at the *same* mass, which can also
be taken to lie in a given Wide neighborhood of the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace Strong
open SmoothBranching.Extensions

def gamma (b : V 3) := √(1 + rad b ^ 2)

/-- Lorentz boost taking unit time to four-velocity `(gamma b,b)`. -/
def boost (b : V 3) (p : V 4) : V 4 :=
  let s := b ⬝ᵥ sp p
  tx (gamma b * p 0 + s)
    (sp p + (p 0 + s / (1 + gamma b)) • b)

def far (m : ℝ) (b : V 3) : Data :=
  Coord.sliceData (Coord.pullback (boost b) (Static.iso m)) 0

/-- Model, to be subtracted before taking weighted norms. -/
def model (m : ℝ) (b : V 3) : Data := fun x =>
  Data.euclidean x +
  Real.smoothTransition (rad x / m - 2) • (far m b x - Data.euclidean x)

theorem model_far {m : ℝ} (hm : 0 < m) (b : V 3) {x} (hx : 3 * m ≤ rad x) :
    model m b x = far m b x := by
  have h := (le_div_iff₀ hm).mpr hx
  rw [model, Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]

theorem gamma_pos (b : V 3) : 0 < gamma b := by unfold gamma; positivity

theorem contDiff_gamma : ContDiff ℝ ∞ gamma := by
  have h : ContDiff ℝ ∞ (fun b : V 3 => 1 + rad b ^ 2) := by
    simp_rw [rad_sq]
    exact contDiff_const.add (contDiff_id.dotProduct contDiff_id)
  exact h.sqrt (fun x => by positivity)

theorem boost_zero (p) : boost 0 p = p := by
  simp [boost, gamma]

theorem boost_smul (b) (c : ℝ) (p) : boost b (c • p) = c • boost b p := by
  simp only [boost, Pi.smul_apply, smul_eq_mul, sp_smul, dotProduct_smul]
  rw [← tx_smul, smul_add, ← mul_smul]
  congr 1
  · ring
  · congr 2
    ring

theorem contDiff_boost : ContDiff ℝ ∞ (Function.uncurry boost) := by
  have ht : ContDiff ℝ ∞ (fun p : V 3 × V 4 => p.2 0) :=
    (contDiff_apply ..).comp contDiff_snd
  have hs := (contDiff_fst (𝕜 := ℝ) (n := ∞) (E := V 3) (F := V 4)).dotProduct contDiff_snd.sp
  exact (((contDiff_gamma.comp contDiff_fst).mul ht).add hs).tx
    (contDiff_snd.sp.add ((ht.add (hs.div
      (contDiff_const.add (contDiff_gamma.comp contDiff_fst))
      (fun x => (add_pos zero_lt_one (gamma_pos _)).ne'))).smul contDiff_fst))

end Strong

/-- Squared norm with weights `3/2` and `5/2`. Notion of finiteness used as in
`Wide`: through order `j` for metric, `j-1` for second form. -/
def strongSq (j : ℕ) (d : Data) : ENNReal :=
  WideNorm.wtSq j 3 d.h + WideNorm.wtSq (j - 1) 5 d.k

structure Strong (j : ℕ) (m : ℝ) (b : V 3) (d : Data) : Prop extends d.SmoothVac where
  pos : 0 < m
  finite : strongSq j (d - Strong.model m b) < ⊤

structure StrongOpen (j : ℕ) (s : Set (ℝ × V 3 × Data)) : Prop where
  strong : ∀ m b d, (m, b, d) ∈ s → Strong j m b d
  isOpen : ∀ m b d, (m, b, d) ∈ s → ∃ ε > 0,
    ∀ m' b' d', Strong j m' b' d' → edist (m', b') (m, b) < ε →
      strongSq j ((d' - Strong.model m' b') - (d - Strong.model m b)) < ε →
      (m', b', d') ∈ s

/-! ## Convergence of launches -/

/-- Pre-launch reference mass. -/
class RestMass where
  μ : ℝ

class LaunchMode where
  strong : Bool
  m : ℕ → ℝ
  b : ℕ → V 3

open RestMass LaunchMode

/-- Used alongside `LaunchConvergence`. The Strong launch parameters converge
and the data relative to model converge in the higher weight. -/
class StrongConvergence [Run] [RestMass] [LaunchMode] [LaunchBase] : Prop where
  mass : strong = true → Tendsto m atTop (𝓝 μ)
  boost : strong = true → Tendsto b atTop (𝓝 0)
  tends : strong = true →
    Tendsto (fun n => strongSq (Launch.order Run.r)
      ((Run.d n - Strong.model (m n) (b n)) - (LaunchBase.ref - Strong.model μ 0)))
      atTop (𝓝 0)

namespace Launch

class StrongLift : Prop where
  eventually_strong_ok [Target] [LaunchBase] [RestMass] {P : Data → Prop} {c : ℕ → Data}
      (hc : Centers c) (hμ : 0 < μ) (hs : ∃ R, LaunchBase.ref.StaticEnd μ R)
      {ε : ℕ → ℝ} (he : ∀ᶠ n in atTop, 0 < ε n) (q : ℕ)
      (ok : ∀ (d : ℕ → Data) (L : LaunchMode), L.strong = true →
        @LaunchConvergence (Target.run d) _ →
        @StrongConvergence (Target.run d) _ L _ →
        (∀ᶠ n in atTop, ∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i (d n - c n) x‖ < ε n) →
        ∀ᶠ n in atTop, P (d n)) :
    ∃ j, ∀ᶠ n in atTop, ∃ v, StrongOpen j v ∧ (μ, 0, c n) ∈ v ∧
      ∀ m b d, (m, b, d) ∈ v → P d
  restrict {j k : ℕ} (h : j ≤ k) {m R : ℝ} {c : Data}
      (hs : c.StaticEnd m R)
      {u : Set Data} (hu : WideOpen k u) (hcu : c ∈ u)
      {v} (hv : StrongOpen j v) (hcv : (m, 0, c) ∈ v) :
    ∃ w, StrongOpen k w ∧ (m, 0, c) ∈ w ∧ w ⊆ v ∧
      (∀ m' b d, (m', b, d) ∈ w → d ∈ u) ∧
      (∀ᶠ b in 𝓝 0, ∃ d, (m, b, d) ∈ w)
  contDiff_model {m : ℝ} (hm : 0 < m) (b : V 3) : ContDiff ℝ ∞ (Strong.model m b)
  of_static {d : Data} {m R : ℝ} (h : d.SmoothVac) (hm : 0 < m) (hs : d.StaticEnd m R)
      (j : ℕ) : Strong j m 0 d
  zoom_open {d : Data} {m R : ℝ} (hs : d.StaticEnd m R) {j v}
      (hv : StrongOpen j v) (hd : (m, 0, d) ∈ v) :
    ∀ᶠ c : ℝ in 𝓝 1, ((m / c, 0, (fun x => (d.h (c • x), c • d.k (c • x)))) : ℝ × V 3 × Data) ∈ v
  of_decay {j v} (hv : StrongOpen j v) {m b d} (hd : (m, b, d) ∈ v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : Data, e.SmoothVac →
      (∀ i ≤ j, ∀ x, (1 + rad x) ^ (i + 2) * ‖iteratedFDeriv ℝ i (e - d).h x‖ ≤ δ) →
      (∀ i ≤ j, ∀ x, (1 + rad x) ^ (i + 3) * ‖iteratedFDeriv ℝ i (e - d).k x‖ ≤ δ) →
      (m, b, e) ∈ v

end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
