module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

-- internal

/-!
# Symbols and support

For symbol estimates it suffices to work on the closed support.
For example, standard cutoffs have good bounds everywhere.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞}

/-- Only need to check the estimate if on the support of `f`. -/
theorem Sym.of_tsupport {G : Gauge} {x : ℋ E} {f : ℋ (E → F)}
    {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι}
    (h : Ev (x ∈ tsupport f) → G.Sym k f x c s m) :
    G.Sym k f x c s m := /-impl-/ by
  by_cases hx : Ev (x ∈ tsupport f)
  · exact h hx
  · exact Sym.zero.congr ((Ev.not_iff.mpr hx).mono fun e =>
      notMem_tsupport_iff_eventuallyEq.mp e)

theorem sym_of_compactSupport (P : Gauge) {f : E → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ k f) (x : ℋ E) :
    P.Sym k f x (fun _ => 1) 1 := /-impl-/
  .of_tsupport fun hx => (Safe.of_compact hc hx).sym (fun _ _ => hf.contDiffAt)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
