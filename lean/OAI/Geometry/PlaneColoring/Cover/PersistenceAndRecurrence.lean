module

public import OAI.Geometry.PlaneColoring.RegularCover
public import OAI.Geometry.PlaneColoring.ClosedCircularArc

/-!
# The Good cover interface

The persistence and topological recurrence properties of the chosen cover.
-/

public section

open Filter Set _root_.Topology Bornology

namespace OAI.Geometry.PlaneColoring.Cover

/-- Persistence for some local tests, and directional recurrence. -/
class Good (H : Cover) : Prop where
  persistence_multi (H) {x : ℂ} {U : Set ℂ} (hu : U ∈ 𝓝 x)
      {B : Set ℂ} (hB : IsBounded B) :
      ∀ᶠ K in 𝓝 H, AgreeOff B K H → ∃ x' ∈ U, ∀ a, x ∈ H a → x' ∈ K a
  persistence_pair (H) {x y : ℂ} (hxy : dist x y = 1)
      {U V : Set ℂ} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) {B : Set ℂ} (hB : IsBounded B) :
      ∀ᶠ K in 𝓝 H, AgreeOff B K H →
        ∃ x' ∈ U, ∃ y' ∈ V, dist x' y' = 1 ∧
          (∀ a, x ∈ H a → x' ∈ K a) ∧ ∀ a, y ∈ H a → y' ∈ K a
  persistence_ray (H) (q : ℚ) {x : ℂ} {U : Set ℂ} (hu : U ∈ 𝓝 x)
      {B : Set ℂ} (hB : IsBounded B) :
      ∀ᶠ K in 𝓝 H, AgreeOff B K H →
        ∃ x' ∈ U, (∀ a, x ∈ H a → x' ∈ K a) ∧
          ∀ a, x + ray q ∈ H a → x' + ray q ∈ K a
  persistence_arc (H) (n : ℕ) {x : ℂ} {t : ℝ} {U : Set ℂ}
      (hu : U ∈ 𝓝 (x + (n : ℝ) • ray t)) (p : Finset Color)
      (hp : ∀ᶠ s in 𝓝 t, ∀ a ∈ p, x + (n : ℝ) • ray s ∈ H a)
      {B : Set ℂ} (hB : IsBounded B) :
      ∀ᶠ K in 𝓝 H, AgreeOff B K H → ∃ z : ℂ, ∀ᶠ s in 𝓝 t,
        z + (n : ℝ) • ray s ∈ U ∧ ∀ a ∈ p, z + (n : ℝ) • ray s ∈ K a
  recurrence (H) : Dense {t : ℝ | ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
    Tendsto (fun i => H.shift ((n i : ℝ) • ray t)) atTop (𝓝 H)}

end OAI.Geometry.PlaneColoring.Cover
