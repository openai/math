module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Sound.Readings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Linked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Sound.Stickers

/-!
# Matching sensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open PF PF.Wide PF.Skin

variable {N : Type} {B : Samples N} {G : Net B}
  [Nontrivial N] [VerticalSystem]

/-- As in `../PF/Skin/Closure`. -/
theorem echo [TestAPI] [Oscillator.Process] [Exposure.CommonTheorem] (h : G.Sound) :
    G.Echo where
  score b f v p i := (h p i).score b f v
  test p i a t _ _ hr hf := (h p i).test a t hr hf

variable {L : Type} [Finite L]

/-- Like `Echo.readAt`, for more general sensor expressions. -/
theorem linked_paint [TestAPI] (h : G.Echo) (r : Cluster N L) (c s u)
    {f : r.I → Plane → ℝ} (hf : ∀ i, IsDepth (f i)) :
    G.Linked (r.paint G.samples c s u f) (r.paint B c s u f) := by
  unfold Cluster.paint
  refine Net.Linked.pull (Net.Linked.vert (Net.Linked.mul ?_ (h.score _ _ _)) _) _
  intro p i
  unfold canvas sense
  rw [State.val_sup, State.val_sup]
  exact Web.Match.mul (Web.Match.states fun _ => h.score _ id 0 p i)
    (Web.Match.states fun j => h.test _ _ _ _ (Reading.valid_physical _) (hf j))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
