module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabDefs

/-!
# Short profiles and retarded primitives

For the soft retarded equation in tube continuation (`atube`, softmap).
One of the technical problems here is how to treat a nonlocal
operator applied to a conormal profile; here is our intermediate
claim. We use a scale split, localizing the rough terms to a short
scale L = w^α. This scale lies below the tangential scale w^q by
a power, allowing us to treat tangent derivatives as lower order.
At the end one takes α down to q.

* A `Puff` is a `Rod` profile supported within CL (transverse
  distance) of just one sheet, optionally also localized in time to
  the early region.
* We want our short wavelet kernel (`run L`) to map such profiles
  to profiles of one lower depth -- it has order −1. Since estimates
  are on the slab but field representatives are global (defined for
  all times), what we ask is agreement on the slab.
* And we want the long-scale contribution of the kernel (the
  difference from `send`) to be smooth with derivative rate 1/L.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

/-- A profile of depth j, size v, on sheet s; the flag e enables
an extra support condition at late times. -/
structure Puff [Setup] [Pick] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (e s : Bool) (j : ℕ) (v : ℝ) (f : HF E) : Prop extends Rod q s j v f where
  quiet : Ev (Quiet f)
  thin : ∃ C : ℝ, 0 < C ∧ Ev (∀ x ∈ slab, f x ≠ 0 → x ∈ tube s (C * w^α))
  early : e = true → ∃ C : ℝ, 0 < C ∧ Ev (∀ x ∈ slab, f x ≠ 0 → x 0 ≤ crossing + C * w^q)

/-- The profile mapping lemma for the spacetime kernels. -/
class KernelRodAPI : Prop where
  on_puff [Setup] [Ready] [Pick]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (W : Wavelet E F)
    {α : ℝ} (hα : q < α) (hα' : α ≤ q + q/4)
    {e s : Bool} {j : ℕ} (hj : j ≤ 1) {v : ℝ} {f : HF E} :
    Puff α e s (j+1) v f →
    ∃ g : HF F, Puff α e s j v g ∧
      Ev (slab.EqOn (W.run (w^α) f) g) ∧
      Spot slab α (v - 5*α) (W.send f - g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
