module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Warrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Intake.Single
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Intake.Stitch

/-! Intake of packets at one or many resolutions, with optional splitting of balanced lanes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
open Thin Desk
open scoped Classical
set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue}

open Intake

theorem admits_bundles [SaveAPI] {P : File V → Prop} {rigid}
    (sl : StripLaw V P) (start : ∀ F, P F → Funded F) : AdmitsBundles P rigid := by
  intro u h o e b ρ r finite k hk
  have edge := sl.edged h
  let J := Set.range ρ
  have : Finite J := finite
  let g : ℕ → J := Set.rangeFactorization ρ
  have hr (j : J) : u.file.A.Realizes j.val := by
    obtain ⟨_, t, rfl⟩ := j
    exact r t
  let w (j : J) := Classical.choice (h.funded start _ (hr j))
  let A (j : J) := liftBy (-Dial.clock j.val u.port.y) (w j).stack
  have lanes {I : Type} [Fintype I] (x : I → Code u.file.L) (f : ℝ)
      (join : u.port.code = ⨆ i, x i) (copy : ∀ i, u.CopyBound (x i) o f)
      (fee : e = ∑ _i : I, f) :
      Ready (stitch g A) (roll fun i ↦ ⟨⟨0, o⟩, x i, f⟩) :=
    ready g fun j ↦ centered b (w j) (hr j) x (fun _ ↦ f) join copy fee
  refine ⟨stitch g A, ?_, ?_, ?_, ?_⟩
  · have eq (j : J) (s) : A j s 0 = u.page j.val s := by
      simp only [A, liftBy, Warrant.stack, (w j).cover.home]; rfl
    funext s
    simp only [plate, stitch, eq]; rfl
  · exact ⟨_, badge g (d := fun j ↦ (w j).r) (fun j ↦ (sharp (w j) edge (hr j) hk).lift _)⟩
  · have copy : u.CopyBound u.port.code o e := edge.sends b.resp b.back tsub_le_self
    simpa only [roll_single] using
      lanes (fun _ : Unit ↦ u.port.code) e (by simp) (fun _ ↦ copy) (by simp)
  · intro n x f join copy fee
    exact lanes x f join copy (by simpa using fee)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
