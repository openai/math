module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Grav
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Upper transfer algebra.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Filter Submodule
open scoped ENNReal


open scoped Topology

variable {I : Type} {l : Filter I}

def Ceiling (l : Filter I) (f : I → ℝ≥0∞) (x : ℝ≥0∞) : Prop :=
  ∀ b, x < b → ∀ᶠ i in l, f i < b

namespace Ceiling

variable {f g : I → ℝ≥0∞} {x y : ℝ≥0∞}

lemma const (l : Filter I) (x : ℝ≥0∞) : Ceiling l (fun _ => x) x :=
  fun _ h ↦ .of_forall (fun _ ↦ h)

lemma le [l.NeBot] (h : Ceiling l (fun _ ↦ y) x) : y ≤ x :=
  le_of_not_gt fun h' ↦ lt_irrefl y (h y h').exists.choose_spec

lemma pad (h : Ceiling l f x) : Tendsto (fun i => max (f i) x) l (𝓝 x) :=
  tendsto_order.2 ⟨fun _ hc ↦ .of_forall (fun _ ↦ hc.trans_le (le_max_right ..)),
    fun _ hc ↦ (h _ hc).mono fun _ hi ↦ max_lt hi hc⟩

lemma add (h : Ceiling l f x) (h' : Ceiling l g y) : Ceiling l (fun i => f i + g i) (x + y) :=
  fun _ hb ↦ ((h.pad.add h'.pad).eventually_lt_const hb).mono fun _ hi ↦
    lt_of_le_of_lt (add_le_add (le_max_left ..) (le_max_left ..)) hi

lemma tendsto (h : Ceiling l f x) (h' : Ceiling l g y) (hy : y ≠ ∞)
    (ht : ∀ i, x + y ≤ f i + g i) : Tendsto f l (𝓝 x) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, h⟩
  filter_upwards [((const l b).add h') (x + y) (ENNReal.add_lt_add_right hy hb)] with i hi
  exact lt_of_not_ge fun hle ↦ hi.not_ge ((ht i).trans (add_le_add_left hle _))
