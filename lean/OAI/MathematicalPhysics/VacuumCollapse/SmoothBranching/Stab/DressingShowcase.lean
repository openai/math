module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingPrime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pure

/-!
# Workshopping after stabilization

For genericity via probes. An atelier with stable seam
on the whole chart and, on the tape axis, station readiness
and a square test for exactly the wires of this chart.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

open Cal

variable {n : ℕ} {B : Finset Meter}

lemma Atelier.Chart.preserves {θ : Turf} [Cusp.Engine]
    {a : Atelier θ n B} {s R U V} (h : a.Chart s R U V)
    {x} (hx : x ∈ U) :
    (a.play x).Preserves s := by
  obtain rfl := h.board
  have hc := h.cast _ hx
  refine ⟨hc.period, hc.rates, ?_, hc.east, hc.job, ?_⟩
  · have hs := (h.cast _ h.zero).scene
    rw [h.play_zero] at hs
    exact hc.scene.trans hs.symm
  · intro k hk
    rw [hc.knobs]
    change (a.recipe.blend _).2.2 k = _
    rw [h.routed.preset _ hk, h.seed]
    rfl

variable [Costumer] [Cusp.Engine] [Tracks] [Gear.Climate]

structure Attired (e : Env) (a : Atelier e.θ n B) (s : Console e.θ) (R : ℝ)
    (U V : Set (View B)) : Prop where
  chart : a.Chart s R U V
  tuned {x} : x ∈ U → (a.play x).Tuned (a.play x).cmd.rack
  stable {x} : x ∈ U → (a.play x).Stable
  primed {p} : (p, 0) ∈ U → Primed e (a.play (p, 0)).toConsole
  square {p} : (p, 0) ∈ U →
    Pure.Square (a.play (p, 0)).toTake (a.play (p, 0)).cmd.rack
      (fun i : Fin n => a.recipe.wires i) Fin.elim0

lemma Attired.restrict {e : Env} {a : Atelier e.θ n B} {s R U V} (h : Attired e a s R U V)
    {W : Set (View B)} (hw : W ⊆ U) (hop : IsOpen W) (hz : 0 ∈ W) :
    Attired e a s R W (V ∩ a.release ⁻¹' W) where
  chart := h.chart.restrict hw hop hz
  tuned hx := h.tuned (hw hx)
  stable hx := h.stable (hw hx)
  primed hx := h.primed (hw hx)
  square hx := h.square (hw hx)

class DressAPI : Prop where
  dress {e : Env} {s} {G : Gallery} :
    Primed e s → Grand e true s.site G →
    ∀ R > 0, ∃ (n : ℕ) (B : Finset Meter) (a : Atelier e.θ n B) (U V : Set (View B)),
      Attired e a s R U V ∧
      ∀ p, (p, 0) ∈ U → Grand e true (a.play (p, 0)).site G

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
