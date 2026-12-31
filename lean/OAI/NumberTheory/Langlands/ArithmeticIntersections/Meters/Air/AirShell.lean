module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirValid
public import OAI.NumberTheory.Langlands.Digit.RowAPI
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI

/-!
# The actual positive shell of wave readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}
variable (xs : List (Note p D Z r))

def lattice (z : Z) := (packet xs z).lattice

variable [Finite D] [PPower p D] [PeriodAPI]

lemma shell (z) : IsShell (lattice xs z) := by
  obtain ⟨B,_,k⟩ := ceiling xs
  refine (rows_shell (fun y hy => y.shell ?_ (fun u _ =>
    (abs_of_nonneg (k z y hy u).1).trans_le (k z y hy u).2))).periodize.delta _
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact (x.w.lip.choose_spec.continuous.comp (Real.continuous_exp.comp continuous_id.neg)).measurable.aemeasurable

lemma between : ∃ B, ∀ z, BetweenOn 0 B (lattice xs z) (-logP p) 0 := by
  obtain ⟨C,c,k⟩ := ceiling xs
  refine ⟨r.base + C * exp (r.start + logP p) + 1,fun z => ?_⟩
  have h : BDepth 0 C (rows (packet xs z).rows) r.start (r.start + logP p) :=
    fun _ _ => rows_between c (fun _ hy => (k z _ hy _).2)
  exact ((h.betweenOn le_rfl c).periodize ..).delta
    (t := r.base) (by simpa using r.heat) (lt_add_one _)

lemma window : ∃ B, ∀ z, (physical p D).Window 0 B (lattice xs z) :=
  ⟨_,fun z => ((between xs).choose_spec z).window (shell xs z)⟩

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
