module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Haze

/-!
Relating ghosts to the haze detector.

First observe that the peeled solution output at a ghost vertex
lies in the shadow: ambiguity from low lifts. Then specialize
to yards, where membership in each such shadow on a mask puts
the output in the detector kernel.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Palace Marquetry Scale CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

section
variable {E : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer (fun _ => E) u s κ}
    {J : Finset ℕ}

namespace Tube
variable (b : Tube T J)

def route (i) : b.Low i →ₗ[T.target.R] b.Leaf i :=
  b.peel i ∘ₗ b.out i ∘ₗ b.rise i

def shadow (i : ↥J) : Submodule T.target.R (b.Leaf i) :=
  (b.fall i).ker.map (b.route i)

def see (i : ↥J) : b.Line .wood →ₗ[T.target.R] b.Leaf i :=
  (T.lin fun _ => LinearMap.proj i) ∘ₗ
    (T.lin fun n => (b.seat n).shave)

lemma see_eq (i) :
    b.see i = b.peel i ∘ₗ b.proj .wood i := by
  refine LinearMap.ext fun y => ?_
  unfold see peel proj
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  apply T.ext
  let f := fun n => (b.seat n).shave
  let g := fun n => (b.seat n).peel i
  filter_upwards [T.rep_lin f y, T.rep_lin (fun _ => LinearMap.proj i) (T.lin f y),
    T.rep_lin (fun _ => LinearMap.proj i) y,
    T.rep_lin g (T.lin (fun _ => LinearMap.proj i) y)]
    with ω h₁ h₂ h₃ h₄
  rw [h₂,h₄,h₁,h₃]
  rfl

end Tube

private lemma hit_shadow {b : Tube T J}
    {L X Δ : Type} [AddCommGroup X] [Module T.target.R X]
    {m : Mooring T.target L X} {g : Link m b Δ} {i : ↥J}
    {z : Δ → X} (ghost : g.Ghost i z) {j k} {y}
    (eq : b.proj .wood i y = b.out i (g.project i (fun t => m.tag i (z t)) j k)) :
    b.see i y ∈ b.shadow i := by
  obtain ⟨w,fw,rw⟩ := ghost j k
  let v := g.via i (fun t => m.tag i (z t)) j k
  change b.fall i w = b.fall i v at fw
  change b.route i w = 0 at rw
  refine ⟨v - w, LinearMap.mem_ker.mpr ?_, ?_⟩
  · rw [map_sub,fw,sub_self]
  · rw [map_sub,rw,sub_zero,Tube.see_eq,LinearMap.comp_apply,eq]
    rfl

end

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {T : Zoom A.E} {Y : Yard A p I} {D : ℝ≥0}
    {Δ X : Type} [AddCommGroup X] [Module T.target.R X]
    {m : Mooring T.target (Seam K) X}

-- Cross between `Arc` and the Tube specialization. All defeq;
-- we adjust elaborator unification strategy here for speed.
set_option backward.isDefEq.lazyProjDelta false in
lemma Report.detect_zero {g : Link m (slots T Y D) Δ} {β} (r : Report g β)
    {M : Set ℕ} {z} (h : ∀ i : ↥Y.J, i.val ∈ M → g.Ghost i z) (j k) :
    Arc.detect T (Arc.deeper (Y.q 0) D) M (β z j k) = 0 := by
  funext i
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (hit_shadow (h i.val i.2) (r.equation z j k i.val))

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
