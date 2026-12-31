module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs

/-!
# Persistence of frequency bounds (Ha1)

Contract: reversal, closed conformal transfer, and C¹-stability, used e.g.
to apply the cold estimate in the expanding chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

def reflection (z : V 4) : V 4 := tx (-z 0) (sp z)

def reflected (g : Met) : Met :=
  fun z => pull (g (reflection z)) (jacmat reflection z)

class ZephyrAPI : Prop where
  conformal {P ν : ℝ} {g : Met} {K : Set (V 3)} (h : Zephyr P ν g K)
    {g' : Met} (hp : Function.Periodic g' (tx P 0))
    (hr : ∀ z, sp z ∈ K → Regular g' z)
    (he : ∀ z, sp z ∈ K → ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Zephyr P ν g' K
  reverse {P ν : ℝ} {g : Met} {K : Set (V 3)} (h : Zephyr P ν g K) :
    Zephyr P ν (reflected g) K
  persists {P ν : ℝ} {g : Met} {K : Set (V 3)} (h : Zephyr P ν g K)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {U : Set (V 4)}
    (sub : sp ⁻¹' K ⊆ U) (hb : BaseLimit l gi g U) (ht : TendsCOn 1 l gi g U)
    (hp : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    {ν' : ℝ} (hn : 0 < ν') (hlt : ν < ν') :
    ∀ᶠ i in l, Zephyr P ν' (gi i) K
  persists_lite {P ν : ℝ} {g : Met} {K : Set (V 3)} (h : Zephyr P ν g K)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {U : Set (V 4)}
    (sub : sp ⁻¹' K ⊆ U) (hl : Lite l gi g U)
    (hp : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    {ν' : ℝ} (hn : 0 < ν') (hlt : ν < ν') :
    ∀ᶠ i in l, Zephyr P ν' (gi i) K
  radial {P a : ℝ} {g : Met} (h : Geometry.Radial g a) (ha : 0 < a) (hP : 0 < P)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {U : Set (V 4)}
    (sub : ∀ z, rad (sp z) = a → z ∈ U) (hb : BaseLimit l gi g U)
    (hp : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0)) :
    ∀ᶠ i in l, Geometry.Radial (gi i) a
  /-- Future-trapped rays do not meet a radial rear collar. -/
  inner {P a : ℝ} {g : Met} {K : Set (V 3)}
    (ha : 0 < a) (hP : 0 < P) (hp : Function.Periodic g (tx P 0)) (hK : IsCompact K)
    (hr : ∀ z, sp z ∈ K → Regular g z)
    (h : ∀ z, sp z ∈ K → a ≤ rad (sp z) → Geometry.RadialAt g z)
    {s : ℝ} {e : Phase} (he : ∀ t ≥ s, Through g (sp ⁻¹' K) s e t) :
    rad e.1 < a

namespace Zephyr

export ZephyrAPI (conformal reverse persists persists_lite)

lemma eqOn [ZephyrAPI] {P ν : ℝ} {g : Met} {K : Set (V 3)} (h : Zephyr P ν g K)
    {g' : Met} (hp : Function.Periodic g' (tx P 0))
    (hr : ∀ z, sp z ∈ K → Regular g' z) (he : ∀ z, sp z ∈ K → g' z = g z) :
    Zephyr P ν g' K :=
  h.conformal hp hr fun z hz => ⟨1, one_pos, by rw [one_smul, he z hz]⟩

end Zephyr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
