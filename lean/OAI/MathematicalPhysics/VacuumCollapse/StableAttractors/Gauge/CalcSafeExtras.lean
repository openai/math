module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Safe point helpers

Ordinary safety (e.g., Euclidean bound) lifts to safety with respect to
any gauge. And projection helpers to restrict the safe set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

public section

theorem Safe.liftFromOrdinary {X : Type*} [TopologicalSpace X] {x : ℋ X}
    {S : Set X} (h : ordinary.Safe S x) {G : Gauge} : G.Safe S x := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, fun _ => (hn _).of_ordinary, h⟩

theorem Dom.safe_univ_ord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {x : ℋ F} (h : ordinary.Dom x 1) : ordinary.Safe Set.univ x := by
  obtain ⟨C, hC⟩ := h
  refine Safe.of_norm_le (Safe.const (Set.mem_univ C)) ?_
  simpa using hC

variable {G : Gauge} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : ℋ X}

/-- If already safe and a second safe quantity witnesses a closed relation,
can project that relation into the safe domain. -/
theorem Safe.project {y : ℋ Y} {S S' : Set X} {T : Set Y}
    (hx : G.Safe S x) (hy : G.Safe T y) {R : Set (X × Y)}
    (hc : IsClosed R) (hr : Ev ((x, y) ∈ R))
    (ht : ∀ a ∈ S, ∀ b ∈ T, (a, b) ∈ R → a ∈ S') :
    G.Safe S' x :=
  ((hx.prod hy).closed hc hr).map continuous_fst.continuousOn
    fun _ h => ht _ h.1.1 _ h.1.2 h.2

/-- Safety on the preimage of a safe domain, knowing safety in the ambient space. -/
theorem Safe.preimage [T2Space Y] {f : X → Y} {u : Set Y}
    (hx : G.Safe Set.univ x) (hf : Continuous f) (hu : G.Safe u (f x)) :
    G.Safe (f ⁻¹' u) x :=
  hx.project hu (isClosed_eq (hf.comp continuous_fst) continuous_snd) (Ev.all rfl)
    fun a _ b hb h => show f a ∈ u from (show f a = b from h) ▸ hb

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
