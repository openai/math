module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirNote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.Wave.AirCut

/-!
# Wave packets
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

lemma Range.octave (hr : r.Octave p) : r.start + logP p = -log r.lo := by
  rw [Range.start,hr,log_mul (by exact_mod_cast (Fact.out : p.Prime).ne_zero) r.pos.ne', logP]
  ring

lemma depth (z : Z) (x : Note p D Z r) :
    (packet xs z).depth (x.atPoint z) = (fun q => x.w.full q.re) := by
  funext q
  rw [DigitPacket.depth,Wave.full]
  congr 1
  split
  · simp [Note.atPoint, exp_log ‹0 < q.re›]
  · exact (x.w.vanish q.re (fun h => by linarith [h.1,r.pos])).symm

lemma ceiling : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ∀ y ∈ (packet xs z).rows,
    ∀ u, 0 ≤ y.depth u ∧ y.depth u ≤ B := by
  induction xs with
  | nil => exact ⟨0,le_rfl,by simp [packet]⟩
  | cons x xs ih =>
    obtain ⟨B,hB,k⟩ := ih
    obtain ⟨C,hC⟩ := x.w.upper
    refine ⟨max C B,hB.trans (le_max_right ..), fun z y hy u => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x.w.nonneg _, le_max_of_le_left (hC _)⟩
    · exact ⟨(k z y hy u).1, le_max_of_le_right (k z y hy u).2⟩

lemma valid (hr : r.Octave p) (z : Z) : (packet xs z).Valid where
  base_nonneg := r.heat
  nonneg y hy u := ((ceiling xs).choose_spec.2 z y hy u).1
  bounded y hy := ⟨_,fun u => ((ceiling xs).choose_spec.2 z y hy u).2⟩
  support y hy u hu := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    apply x.w.vanish
    rintro ⟨a,b⟩
    rw [← log_lt_iff_lt_exp r.pos] at a
    rw [← lt_log_iff_exp_lt r.high] at b
    apply hu
    exact ⟨neg_lt.mp b,(Range.octave hr).symm ▸ (lt_neg.mp a).le⟩
  isDepth y hy := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    rw [depth]
    exact x.w.full_depth

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
