module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State
public import Mathlib.Logic.Small.Basic

/-! Probes per scene are essentially small. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B A' B' : Ports C} {I J L M : Type}

namespace Scene

variable [Zero H] (p : Scene C H good) [Finite L]

instance : Small.{0} (Probe p.data L) := by
  apply small_of_injective (f := fun x : Probe p.data L =>
    fun (n : ℕ) A B (F : Format (H × ℝ) (Fin n)) s f => (x * p.token A B F s f).price)
  intro x y h
  refine p.probe_ext fun z => ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin z.I
  let G := z.F.pull e.symm.toEmbedding
  let t := fun j => z.s (e.symm j)
  let g := fun l j => z.f l (e.symm j)
  have he : p.token z.A z.B G t g = p.ofTrial z := by
    rw [p.ofTrial_eq z]
    exact p.token_reindex z.legal e (by simp [G]) (by simp [t]) (by simp [g])
  rw [← he]
  exact congrArg (fun u => u n z.A z.B G t g) h

instance : Small.{0} (State p.data L) :=
  small_of_injective (f := State.val) (fun _ _ => State.ext)

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
