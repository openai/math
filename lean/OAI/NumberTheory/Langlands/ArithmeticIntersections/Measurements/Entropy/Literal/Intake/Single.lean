module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Warrant
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Intake.Balanced.Fan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Team

/-!
Admission at one resolution: ready as one actor or many on the same stack. The split-cover and
far-witness steps here follow parts of this project's earlier `../Operation`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk Filter Topology
open scoped Classical
set_option autoImplicit false

namespace Intake

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue}

lemma sharp {F : File V} {ρ} (w : Warrant F ρ) (edge : F.Edged) (hr : F.A.Realizes ρ)
    {k : ℝ} (hk : F.phi < k) : Badge w.stack w.r F.cap k := by
  refine {w.badge with paid := ?_}
  have h : F.cap - k < ∑' p, F.deficit p := by
    unfold File.phi at hk
    linarith
  filter_upwards [edge.summable.hasSum.eventually_const_lt h] with E hE
  refine Reaches.lower (Reaches.of_tendsto ?_) hE.le
  simp only [bill, Warrant.stack, w.cover.home]
  exact tendsto_finsetSum E fun p _ ↦ edge.deficit_tends p hr

variable {u : Bundle V} {rigid : Bool} {o : Pole} {e : ℝ}
  (b : u.Ready rigid o e) {ρ} (w : Warrant u.file ρ) (hr : u.file.A.Realizes ρ)

section
variable {I : Type} [Fintype I] (x : I → Code u.file.L) (f : I → ℝ)
  (join : u.port.code = ⨆ i, x i) (copy : ∀ i, u.CopyBound (x i) o (f i))
  (fee : e = ∑ i, f i)

include b hr join copy fee

lemma arms [SaveAPI] :
    Ready w.stack (roll fun i ↦ ⟨⟨Dial.clock ρ u.port.y, o⟩, x i, f i⟩) := by
  let W := u.file.q - {u.port}
  have eq : u.file.q = W + {u.port} :=
    (tsub_add_cancel_of_le (by simpa using u.mem)).symm
  obtain ⟨y, held, far⟩ := b.back.1 ρ hr
  have sep : W.Separates := by
    intro l m k
    apply w.sep
    rw [eq]
    intro r h
    rcases Multiset.mem_add.mp h with h|h
    · exact k r h
    · obtain rfl := Multiset.mem_singleton.mp h
      exact held l m fun r m _ _ ↦ k r m
  have core : Cover W ρ w.U := by
    refine ⟨w.cover.stable, w.cover.slots, fun s ↦ ?_⟩
    rw [w.cover.zero, eq]
    simp [Rod.half, u.port.bare_lid b.resp.free]
  have send (s) (z : Code u.file.L) (d) :
      Post.send (V := V) ⟨Dial.clock ρ u.port.y, o⟩ z s d =
        axis z (u.port.y (s ∘ ρ) + d * o.sign) := by rw [mul_comm]; rfl
  refine Balanced.ready ⟨core.sound sep, ?_, ?_, ?_, ?_⟩
  · intro s d
    rw [send, ← join]
    simp only [Warrant.stack, shell, zero_mul, add_zero]
    rw [eq]
    simp [Rod.half, u.port.axial u.axial, sup_right_comm]
  · refine ⟨_, far, fun s ↦ ?_⟩
    rw [send, ← join, core.home]
    convert held.axis_le (s ∘ ρ) using 2
    cases o <;> simp [Pole.sign]
  · intro d
    simp only [send, ← join, ← fee, core.home, Warrant.stack, w.cover.home]
    exact b.resp.tends ρ hr _
  · intro i d hd z hz
    simp only [increment, query, send, Warrant.stack, w.cover.home]
    exact copy i hr hd hz

lemma centered [SaveAPI] :
    Ready (liftBy (-Dial.clock ρ u.port.y) w.stack)
      (roll fun i ↦ ⟨⟨0, o⟩, x i, f i⟩) := by
  simpa [Cast.lift, map_roll, Actor.lift, Post.lift, add_neg_cancel (Dial.clock ρ u.port.y)] using
    (arms b w hr x f join copy fee).lift (-Dial.clock ρ u.port.y)

end

end Intake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
