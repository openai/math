module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SeedDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Passing estimates to grade jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

theorem rank_split {A B D : R.G} {i : Mor A B} {p : Mor B D}
    (hi : i.Monic) (e : i.range = p.ker) (Y : Sb B) :
    rk (i.pull Y) = rk Y - rk (p.push Y) := by
  apply eq_sub_of_add_eq'
  have h := (len R.G).sb_push_add p Y
  have k := (len R.G).sb_push_monic hi (i.pull Y)
  rw [Mor.push_pull,e] at k
  rwa [k] at h

theorem deg_split {A B D : R.C} {i : Mor A B} {p : Mor B D}
    (hi : i.Monic) (e : i.range = p.ker) (Y : Sb B) :
    R.deg (i.pull Y).obj = R.deg Y.obj - R.deg (p.push Y).obj := by
  rw [← R.deg_push_of_monic hi, Mor.push_pull, e, R.deg_push p Y]
  ring

namespace SlotEstimates

open CategoryTheory.Langlands

variable {l s}
variable (h : SlotEstimates l s)
variable {p : Port L} {w : ℝ} {a b : Profile G} {C : R.Bundle} {Y Z : C.Cut}
include h

theorem grade_inf (ok : l.slots.GOK w a b)
    (hy : s.Core C Y) (hz : s.Core C Z) (hinf : s.Core C (Y ⊓ Z)) :
    l.gradeJet s w a b C (Y ⊓ Z) =
      l.gradeJet s w a b C Y ⊓ l.gradeJet s w a b C Z := by
  unfold Tape.Label.gradeJet
  rw [h.seed_inf ok.right hy hz hinf, Mor.pull_inf]

theorem grade_pull (ok : l.slots.GOK w a b) (hy : s.Core C Y)
    {A : R.Bundle} {u} (hu : A.Integral C u) (hz : s.Core A (u.pull Y)) :
    l.gradeJet s w a b A (u.pull Y) =
      (u ▷ₐ (l.slots.grade w a b).gen).pull (l.gradeJet s w a b C Y) := by
  unfold Tape.Label.gradeJet
  rw [h.seed_pull ok.right hy hu hz, ← Mor.seq_pull, ← Mor.seq_pull, wl_seq_wr, wr_seq_wl]

theorem grade_cyl (ok : l.slots.GOK w a b) (hy : s.Core C Y)
    {A : R.Bundle} (ha : A.Neutral)
    (hz : s.Core (A.tensor C) ((tLeft A.gen).sub Y)) :
    l.gradeJet s w a b (A.tensor C) ((tLeft A.gen).sub Y) =
      (tAssoc A.gen C.gen (l.slots.grade w a b).gen).hom.pull
        ((tLeft A.gen).sub (l.gradeJet s w a b C Y)) := by
  unfold Tape.Label.gradeJet
  erw [h.seed_cyl ok.right hy ha hz, ← Mor.seq_pull, tAssoc_nat₃ A.gen C.gen,
    Mor.seq_pull, (R.exact_leftG A.gen).sub_pull]
  rfl

theorem grade_rad (ok : l.slots.GOK w a b) (hy : s.Core C Y)
    {q} (hq : q ∈ t.uses) {u} (hu : w ≤ u) :
    (C.gen ◁ₐ (l.slots.grade w a b).map _ (l.slots.grad q w u a b)).pull
      (l.gradeJet s u a b C Y) = l.gradeJet s w a b C Y := by
  unfold Tape.Label.gradeJet
  rw [← h.seed_rad ok.right hy hq hu, ← Mor.seq_pull, ← Mor.seq_pull,
    ← wl_seq, ← wl_seq, Bundle.map_seq_map, Bundle.map_seq_map, h.valid.grad_inc hq ok hu]

theorem grade_res {a' b'} (ok : l.slots.GOK w a b) (hy : s.Core C Y)
    (ok' : l.slots.GOK w a' b') (x : a' ≤ a) (y : b' ≤ b) :
    l.gradeJet s w a b C Y ≤
      (C.gen ◁ₐ (l.slots.grade w a b).map _ (l.slots.gres w a b a' b')).pull
        (l.gradeJet s w a' b' C Y) := by
  unfold Tape.Label.gradeJet
  rw [← Mor.seq_pull, ← wl_seq, Bundle.map_seq_map, h.valid.gres_inc ok ok' x y,
    Bundle.map_seq _ (l.slots.slot w b), wl_seq, Mor.seq_pull,
    ← h.seed_res ⟨ok'.right,ok.right,y⟩ hy, Mor.pull_push]
  exact Mor.pull_mono _ le_sup_left

theorem grade_same {a'} (ok : l.slots.GOK w a b) (ok' : l.slots.GOK w a' b) (x : a' ≤ a) :
    (C.gen ◁ₐ (l.slots.grade w a b).map _ (l.slots.gres w a b a' b)).pull
      (l.gradeJet s w a' b C Y) = l.gradeJet s w a b C Y := by
  unfold Tape.Label.gradeJet
  rw [← Mor.seq_pull, ← wl_seq, Bundle.map_seq_map, h.valid.gres_same ok ok' x]

theorem grade_rat (ok : l.slots.GOK w a b) (hy : s.Code C Y) :
    (C.tensor (l.slots.grade w a b)).Rational (l.gradeJet s w a b C Y) := by
  unfold Tape.Label.gradeJet
  rw [← fiberLeft]
  exact (h.seed_rat ok.right hy).pull _ _


theorem grade_rank (ok : l.slots.GOK w a b) (hy : s.Core C Y) :
    rk (l.gradeJet s w a b C Y) = t.mult * (b.mass - a.mass) * rk Y := by
  let i := (l.slots.grade w a b).map _ (l.slots.inc w a b)
  let p := (l.slots.slot w b).map _ (l.slots.res w b a)
  have h₀ := h.valid.inc_short ok
  have hi : (C.gen ◁ₐ i).Monic := (R.exact_leftG C.gen).map_monic
    ((Bundle.monic_map_iff _ _ _).2 h₀.monic)
  have eq : i.range = p.ker := by
    unfold i p
    rw [← Bundle.fiber_range, ← Bundle.fiber_ker, h₀.exact.range]
  have e : (C.gen ◁ₐ i).range = (C.gen ◁ₐ p).ker := by
    refine ((R.exact_leftG C.gen).sub_range i).symm.trans ?_
    rw [eq]
    exact (R.exact_leftG C.gen).sub_ker p
  unfold Tape.Label.gradeJet
  rw [rank_split hi e, h.seed_res ok hy, h.seed_rank ok.left hy, h.seed_rank ok.right hy]
  ring

theorem grade_sat (ok : l.slots.GOK w a b) (hy : s.Code C Y) :
    (C.tensor (l.slots.grade w a b)).sat (l.gradeJet s w a b C Y) =
      (C.obj ◁ₐ l.slots.inc w a b).pull
        ((C.tensor (l.slots.slot w b)).sat (l.seedJet s w b C Y)) := by
  rw [← (h.seed_rat ok.right hy).sat_pull (C.tensor (l.slots.grade w a b)), fiberLeft]
  rfl


theorem grade_d (ok : l.slots.GOK w a b) (hy : s.Code C Y) :
    ((C.tensor (l.slots.grade w a b)).d (l.gradeJet s w a b C Y)).toReal =
      rk Y * (l.slots.grade w a b).deg + t.mult * (b.moment - a.moment) * (C.d Y).toReal := by
  have h₀ := h.valid.inc_short ok
  have hi : (C.obj ◁ₐ l.slots.inc w a b).Monic := (R.exact_left C.obj).map_monic h₀.monic
  have e : (C.obj ◁ₐ l.slots.inc w a b).range = (C.obj ◁ₐ l.slots.res w b a).ker :=
    ((R.exact_left C.obj).map_exact h₀.exact).range
  have g (d) (hd : l.slots.OK w d) :
      R.deg ((C.tensor (l.slots.slot w d)).sat (l.seedJet s w d C Y)).obj =
        rk Y * (l.slots.slot w d).deg + t.mult * d.moment * (C.d Y).toReal := by
    simpa only [(h.seed_rat hd hy).d_eq, EReal.toReal_coe] using h.seed_d hd hy
  rw [(h.grade_rat ok hy).d_eq, EReal.toReal_coe, h.grade_sat ok hy,
    deg_split hi e, h.seed_res_sat ok hy, g _ ok.right, g _ ok.left, h.valid.deg_grade ok]
  ring

end SlotEstimates
end OAI.NumberTheory.Langlands.FundamentalCurve
