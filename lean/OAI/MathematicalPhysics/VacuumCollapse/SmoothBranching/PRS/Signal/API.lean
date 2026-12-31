module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Layout

/-!
# Short-link kernel theorem

This is our version of PRS III.D. In a good course geometry, two narrow packets
at nodes `a b` are linked by the operation

    * send from a → retarded wave → read along rear rays of b.

We work on configurations yielding smooth kernels near central labels (including
smooth extension at the causal boundary for one packet reading itself). We want
uniform high estimates on these kernels, except near contact, where the double
mixed sky test becomes singular with controllable amplitude. The singular case
is stated as an asymptotic; we needn't bound high derivatives *as* the contact is
approached.

For uniformity we state results in the ultrapower, near a fixed reference course,
with possibly unbounded echo delay. Actual configurations here are smooth, but the
order of compatibility needed with the reference course is finite.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Stab.Port Stab.Port.Control Flight Ultra
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

def DD (K : Desk × Desk → ℝ) : ℝ :=
  mixed (fun p ↦ mixed (fun q ↦ K ((0, p), (0, q))))

def asComplex (v : V 2) : ℂ := ⟨v 0, v 1⟩

/-- Data for planning kernels. -/
structure Kit where
  /-- Regularity required of the coefficients and background geometry. -/
  loss : ℕ → ℕ
  /-- Exponential rate needed in estimates, including volley. -/
  rate : ℕ → ℝ → ℝ
  /-- Singular detuning amplitude (unsigned). -/
  spark : Bichar.Met → Node → Node → ℝ → ℝ
  /-- Projection normal to contact. -/
  screen : Bichar.Met → Node → Node → ℝ → V 4 →L[ℝ] V 2
  /-- Fourth power of desired impact parameter (in the projected plane). -/
  aim : Bichar.Met → Node → Node → ℝ → ℂ
  /-- Double mixed reading coefficient: DD of the kernel.
  Zero for strictly negative center delay. -/
  tap : Bichar.Met → Forecast → Node → Node → (ℝ → ℝ) → ℝ

/-- Kernel on an aperture with the indicated DD value. -/
def Kit.Offer (k : Kit) (j : ℕ) (g : Bichar.Met) (P : Forecast) (a b : Node)
    (reflex : Bool) (χ : ℝ → ℝ) (r C : ℝ) : Prop :=
  ∃ K, Sends g P a b reflex χ r K ∧ DD K = k.tap g P a b χ ∧ ∀ x, jnorm j K x ≤ C

theorem Kit.Offer.mono {k : Kit} {j g P a b reflex χ r C r' C'}
    (h : k.Offer j g P a b reflex χ r C) (hr : r' ≤ r) (hC : C ≤ C') :
    k.Offer j g P a b reflex χ r' C' := by
  obtain ⟨K, hK, hD, hj⟩ := h
  exact ⟨K, hK.mono hr, hD, fun x ↦ (hj x).trans hC⟩

/-- Impact data continuous and periodic at exact contacts. -/
structure Impact (k : Kit) (p : ℕ) (d : Bool) (g : Fabric) (a b : Node) (t : ℝ) : Prop where
  spark_pos : 0 < k.spark (gout d g) a b t
  aim_ne : k.aim (gout d g) a b t ≠ 0
  frame : Layout.Frame g d a b t (k.screen (gout d g) a b t)
  near {g' : Hy Fabric} {a' b' : Hy Node} {t' : Hy ℝ} :
    Drift 5 p g' g → Near (𝓝 a) a' → Near (𝓝 b) b' → Near (𝓝 t) t' →
      Near (𝓝 (k.spark (gout d g) a b t)) (k.spark (gout d g') a' b' t') ∧
      Near (𝓝 (k.screen (gout d g) a b t)) (k.screen (gout d g') a' b' t') ∧
      Near (𝓝 (k.aim (gout d g) a b t)) (k.aim (gout d g') a' b' t')
  echo (n : ℤ) :
    let τ := Cyl.shift (n*p)
    let G := gout d g
    k.spark G (a.shift τ) (b.shift τ) (t+τ) = k.spark G a b t ∧
    k.screen G (a.shift τ) (b.shift τ) (t+τ) = k.screen G a b t ∧
    k.aim G (a.shift τ) (b.shift τ) (t+τ) = k.aim G a b t

/-- Kernels near the reference configuration, at actual nodes close to safe ones.
For straightforward separated-delay kernels (`clean`, `long`) and self kernels
we offer DD bounds and kernels with standard aperture and cost (times an exponential
for `long`). Approaching an exceptional configuration (`sibling`, `hit`) we study
just the DD value. -/
structure Hearing (k : Kit) (j p : ℕ) (speed : ℝ) (d : Bool) (g : Fabric) (g' : Hy Fabric)
    (P : Hy Forecast) (χ : Hy (ℝ → ℝ)) : Prop where
  clean {a b : Node} {a' b' : Hy Node} :
    SafeNode g d a → SafeNode g d b → Near (𝓝 a) a' → Near (𝓝 b) b' →
    ((Earlier g d a.event b.event ∧ (∀ t, ¬Hit g d (launch g d a) (launch g d b) t)) ∨
      b.time < a.time) →
      k.tap (gout d g') P a' b' χ ≲ 1 ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Ev (k.Offer j (gout d g') P a' b' false χ r C)
  long {a b : Node} {a' b' : Hy Node} :
    SafeNode g d a → SafeNode g d b → Near (𝓝 a) a' → Near (𝓝 b) b' →
    ∀ (τ : Hy ℝ), Ev (∃ m : ℤ, τ = Cyl.shift (m*p)) → Near Filter.atTop τ →
      k.tap (gout d g') P a' (b'.shift τ) χ ≲ Real.exp (speed*τ) ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
        Ev (k.Offer j (gout d g') P a' (b'.shift τ) false χ r (Real.exp (speed*τ)*C))
  same {a : Node} {a' : Hy Node} :
    SafeNode g d a → Near (𝓝 a) a' →
      k.tap (gout d g') P a' a' χ ≲ 1 ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Ev (k.Offer j (gout d g') P a' a' true χ r C)
  sibling {a : Node} {a' b' : Hy Node} :
    SafeNode g d a → Near (𝓝 a) a' → Near (𝓝 a) b' → Ev (a'.time < b'.time) →
    Near (𝓝 (tx 1 (0 : V 3))) ((b'.time - a'.time)⁻¹ • (b'.event - a'.event)) →
      k.tap (gout d g') P a' b' χ ≲ 1
  hit {a b : Node} {a' b' : Hy Node} :
    SafeNode g d a → SafeNode g d b → Near (𝓝 a) a' → Near (𝓝 b) b' →
    Earlier g d a.event b.event →
    ∀ {t : ℝ}, Hit g d (launch g d a) (launch g d b) t →
    ∀ {q : V 4}, asComplex (k.screen (gout d g) a b t q) ^ 4 = k.aim (gout d g) a b t →
    ∀ {t' ε : Hy ℝ}, Near (𝓝 t) t' → Near (𝓝[>] 0) ε → Near (𝓝 1) (χ t') →
    Near (𝓝 q) (ε⁻¹ • (Layout.here g' d b' t' - Layout.here g' d a' t')) →
      Near (𝓝 (-k.spark (gout d g) a b t)) (ε^4 * k.tap (gout d g') P a' b' χ)

/-- The kernel contract. -/
structure KitOK (k : Kit) : Prop where
  le_loss (j) : j ≤ k.loss j
  volley {j M speed g P} : Windy P → Sharp (k.loss j) M P → Reads g P → k.rate j M ≤ speed →
    Air j (k.loss j) M speed g P
  tap_late {a b : Node} (g P χ) : b.time < a.time → k.tap g P a b χ = 0
  impact {n p d g a b t} :
    Course n p g → SafeNode g d a → SafeNode g d b → Earlier g d a.event b.event →
    Hit g d (launch g d a) (launch g d b) t →
      Impact k p d g a b t
  hearing {j n p : ℕ} {M speed : ℝ} {d : Bool} {g : Fabric} {g' : Hy Fabric}
      {P : Hy Forecast} {χ : Hy (ℝ → ℝ)} :
    Course n p g → (cdGauge (k.loss j)).mem g → Drift (k.loss j) p g' g →
    Ev (IsCd ∞ g') → k.rate j M ≤ speed → Ev (Air j (k.loss j) M speed (gout d g') P) →
    Ev (ContDiff ℝ ∞ χ) → (∀ t : Hy ℝ, jnorm (k.loss j) χ t ≲ 1) →
      Hearing k j p speed d g g' P χ

/-- We fix the data for planning globally. -/
@[irreducible] def kit : Kit := by
  letI : Nonempty Kit := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  exact Classical.epsilon KitOK

abbrev loss := kit.loss
abbrev rate := kit.rate
abbrev spark := kit.spark
abbrev screen := kit.screen
abbrev aim := kit.aim
abbrev tap := kit.tap
abbrev Offer := kit.Offer

class API : Prop where
  laws : KitOK kit

export API (laws)

theorem API.of_kit {k : Kit} (h : KitOK k) : API := by
  refine ⟨?_⟩
  unfold kit
  exact Classical.epsilon_spec (show ∃ x, KitOK x from ⟨k, h⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
