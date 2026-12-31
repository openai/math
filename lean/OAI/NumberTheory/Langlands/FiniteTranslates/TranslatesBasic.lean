module

public import OAI.NumberTheory.Langlands.TranslatesDefs
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vectors and covectors of the translation representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {k G : Type} [Field k] [Group G] {f : G → k} (h : FiniteTranslates f)

namespace FiniteTranslates

/-- Cyclic vector. -/
def vec : translateRep h := ⟨f, mem_translateSpan f⟩

theorem span_vec : Submodule.span k (Set.range fun g => (translateRep h).ρ g h.vec) = ⊤ := by
  change Submodule.span k (Set.range fun g => ((translateRep h).ρ g h.vec : translateSpan f))
    = (⊤ : Submodule k (translateSpan f))
  apply Submodule.map_injective_of_injective (translateSpan f).subtype_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
  rfl

/-- Evaluation covector. -/
def ev (x : G) : Module.Dual k (translateRep h) where
  toFun u := u.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_ρ (g x : G) (u : translateRep h) :
    h.ev x ((translateRep h).ρ g u) = h.ev (x * g) u := rfl

theorem ev_one_ρ_vec (g : G) : h.ev 1 ((translateRep h).ρ g h.vec) = f g := by
  rw [ev_ρ, one_mul]
  rfl

theorem span_ev : Submodule.span k (Set.range h.ev) = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k (Set.range h.ev))]
  have : (Submodule.span k (Set.range h.ev)).dualCoannihilator = ⊥ := by
    apply le_bot_iff.mp
    intro u hu
    rw [Submodule.mem_dualCoannihilator] at hu
    rw [Submodule.mem_bot]
    exact Subtype.ext (funext fun x =>
      hu (h.ev x) (Submodule.subset_span (Set.mem_range_self x)))
  rw [this, Submodule.dualAnnihilator_bot]

theorem isContinuous_iff [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace G] [ContinuousMul G] :
    (translateRep h).IsContinuous ↔ Continuous f := by
  refine ⟨fun hc => (hc h.vec (h.ev 1)).congr h.ev_one_ρ_vec, fun hc u L => ?_⟩
  have hu : Continuous u.val := by
    obtain ⟨u, hu⟩ := u
    change Continuous u
    induction hu using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, rfl⟩ := hg
      exact hc.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ a b => exact a.add b
    | smul _ _ _ a => exact continuous_const.mul a
  have hL : L ∈ Submodule.span k (Set.range h.ev) := h.span_ev.symm ▸ Submodule.mem_top
  induction hL using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨x, rfl⟩ := hL
    exact hu.comp (continuous_const.mul continuous_id)
  | zero => exact continuous_const
  | add _ _ _ _ a b => exact a.add b
  | smul _ _ _ a => exact continuous_const.mul a

theorem mem_ker_iff (hc : ∀ x y, f (x * y) = f (y * x)) (i : G) :
    i ∈ (translateRep h).ρ.ker ↔ ∀ g, f (g * i) = f g := by
  refine ⟨fun hi g => ?_, fun hi => ?_⟩
  · change (translateRep h).ρ i = 1 at hi
    exact congrArg (fun T : Module.End k (translateRep h) => h.ev g (T h.vec)) hi
  · change (translateRep h).ρ i = 1
    apply LinearMap.ext_on h.span_vec
    rintro _ ⟨g, rfl⟩
    refine Subtype.ext (funext fun x => ?_)
    change f (x * i * g) = f (x * g)
    rw [hc _ g, ← mul_assoc, hi, hc]

end FiniteTranslates

end OAI.NumberTheory.Langlands
