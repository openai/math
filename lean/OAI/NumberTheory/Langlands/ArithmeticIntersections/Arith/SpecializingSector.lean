module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast.Specializing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-! # Restricting designated specialization to a sector

In particular one may designate the measured sector places when starting
with designations only at rational places. No density hypothesis. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Place
open scoped Ac

variable {R : Arith} {u v : R.Place} (h : v.SectorOf u)

/-- Induced specialization at the sector. -/
def Specialization.sector (s : Specialization u) (v : R.Place) : Specialization v where
  sp a b A X := (u.partOut v a b A.obj).push (s.sp a b A X)

section
variable [GroupingKit R]
include h

private theorem slide_in (a b c d X) :
    v.slide a b c d X ≫ₐ u.partIn v c d X = u.partIn v a b X ≫ₐ u.slide a b c d X := by
  rw [← Mor.aid_seq (v.slide ..), ← h.api.in_out a b,
    Mor.seq_assoc (u.partIn ..), ← h.api.slide_out,
    Mor.seq_assoc, Mor.seq_assoc, h.api.out_in,
    ← h.partProj_natural (u.isLocal_reduce ..) (u.isLocal_reduce ..),
    ← h.api.out_in, ← Mor.seq_assoc, ← Mor.seq_assoc, h.api.in_out, Mor.aid_seq]

open Cast Specialization MeasureTheory

variable [EvalRank]

theorem Specialization.sector_good (s : Specialization u) [s.Good] :
    (s.sector v).Good where
  len_sp' a b A X := by
    let S := (s.sector v).sp a b A X
    rw [← v.integral_len ((v.isLocal_reduce a b _).of_monic S.incl_monic)]
    have e (d : v.Eval) :
        d.len S.obj = width a b * R.rank X.obj :=
      (h.len_expand_partOut d _).trans (Eval.len_sp _ ..)
    simp [e]
  push_sp_le' a b A B X Y f hf := by
    unfold sector
    dsimp
    rw [← Mor.seq_push, ← Cast.comm, Mor.seq_push]
    exact Mor.push_mono _ (Good.push_sp_le' a b A B f hf)
  pull_star' {a b c} hab hbc A X := by
    unfold Specialization.star
    rw [← Mor.seq_pull, ← v.proj_slide (le_refl a) hbc, Mor.seq_pull]
    simp only [sector, h.partOut_push]
    rw [← Mor.seq_pull (v.slide ..), slide_in h, Mor.seq_pull, s.slide_prefix_pull_sp hab hbc]
  star_sup_range' {a b c} hab hbc A X := by
    have eq : (v.proj b c _).push ((s.sector v).star a c A X) =
        (s.sector v).sp b c A X := by
      rw [← v.proj_slide_suffix hab, Mor.seq_push, pushStar]
      simp only [sector]
      rw [← Mor.seq_push, ← h.api.slide_out, Mor.seq_push, s.slide_suffix_push_sp hab hbc]
    rw [ExactA.iff_range.mp (v.proj_exact hbc A.obj), ← Mor.pull_push, eq]
    rfl
  star_tensor' b d r hr A B X Y j hj := by
    have cross : Crosses u v := by
      obtain ⟨_, _, g, i, rfl⟩ := h
      exact (aligned g).cross i
    obtain ⟨i,hi⟩ := Lat.shift_tensor_integral u b d A B
    obtain ⟨m,mv,mu⟩ := joint cross hi hj hr
    let t := s.sector v
    have sp (a A X) :
        t.sp (a-r) a A X = (Cast.cast u v r a _).push (s.star (a-r) a A X) := by
      rw [Cast.cast, Mor.seq_push, pushStar]; rfl
    change j.push (Sb.tensor _ _) ≤ (v.proj _ _ _).pull _
    rw [← Mor.push_le_iff, ← Mor.seq_push, ← mv, Mor.seq_push, Sb.push_tensor,
      pushStar, pushStar, sp, sp, ← Sb.push_tensor, ← Mor.seq_push, mu, Mor.seq_push, sp]
    exact Mor.push_mono _ (Good.star_tensor' b d hr A B X Y i hi)

end

/-! For designating sectors on extension, note the corresponding
places are still sectors. -/

variable {S : Arith} (m : Map R S)

theorem Map.groups {ι : Type} {p : ι → R.Place} (g : u.Groups p) :
    (m.place u).Groups (fun i => m.place (p i)) where
  finite := g.finite
  under i t ht := Form.reframe_mono (m.form_mono (g.under i t ht)) _
  coprime _ _ e := (m.coprime_iff rfl rfl).mpr (g.coprime e)
  sum_weight := g.sum_weight

include h in
theorem Map.sector_of : (m.place v).SectorOf (m.place u) := by
  obtain ⟨_, _, g, i, rfl⟩ := h
  exact (m.groups g).sector i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
