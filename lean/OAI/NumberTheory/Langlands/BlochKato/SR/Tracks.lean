module

public import OAI.NumberTheory.Langlands.UltraRealization.Recovery

/-!
# Almost recovering degrees

Sketches are degree recoveries allowing an error in Moreau values.
No rescaling. If the error tends to zero they compose with exact
recoveries.

In SR this lets us use renderings in two situations:
* After taking the word limit in these sketches, we can still increase
  the number of duplicate meters, which for certain edits will drive
  the error to zero. We will get exact recovery for the double limit.
  Moreover we aim to have lifts recovering values simultaneously
  in different edits, for gap assays.
* We can also let the anchor and number of meters tend to infinity
  at the same time, to realize layers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {I : Type} {X : Type} {Y : I → Type}
    [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]

variable (U : UFrame I) (r : X → ∀ i, Y i)

/-- Convergence of distances. -/
def Tracks : Prop :=
  ∀ x y, Tendsto (fun i => dist (r x i) (r y i)) U.f (𝓝 (dist x y))

/-- Unscaled realization. -/
@[instance_reducible] def Tracks.ur {U : UFrame I} {r : X → ∀ i, Y i}
    (h : Tracks U r) : UltraRealization U X Y :=
  ⟨fun _ => 1, r, fun _ => one_pos, fun x y => by simp only [one_mul]; exact h x y⟩

/-- Lift, suppressing recovery of the point itself. -/
structure Hums (f : Concave X) (g : ∀ i, Concave (Y i)) (c : I → ℝ)
    (x : X) (u : ∀ i, Y i) : Prop where
  dom : ∀ᶠ i in U.f, u i ∈ (g i).dom
  tendsto : Tendsto (fun i => g i (u i) - c i) U.f (𝓝 (f x))

/-- A realization allowing an error `e` in Moreau values. -/
structure Sketch (f : Concave X) (g : ∀ i, Concave (Y i)) (c : I → ℝ) (e : ℝ) : Prop where
  approx {x} : x ∈ f.dom → ∃ u,
    Tendsto (fun i => dist (u i) (r x i)) U.f (𝓝 0) ∧ Hums U f g c x u
  upper (x) {t} (ht : 0 < t) (b : ℝ) (hb : f.M t x + t*e < b) :
    ∀ᶠ i in U.f, (g i).M t (r x i) - c i ≤ b

/-- Pure and mixed degrees sketched with the same centers. -/
structure SketchPair (D : DegreePair X) (E : ∀ i, DegreePair (Y i))
    (ch cv : I → ℝ) (e : ℝ → ℝ → ℝ) : Prop where
  h : Sketch U r D.h (fun i => (E i).h) ch (e 1 0)
  v : Sketch U r D.v (fun i => (E i).v) cv (e 0 1)
  mix {a b} (ha : 0 < a) (hb : 0 < b) :
    Sketch U r (D.mix a b) (fun i => (E i).mix a b)
      (fun i => a * ch i + b * cv i) (e a b)

end OAI.NumberTheory.Langlands.BlochKato.SR
