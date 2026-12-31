module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes

/-!
# Slot validity from generic MDS
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open GaloisReciprocity.Fwd
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {p : Nat.Primes} {B C : Box L} {w a b : ℝ}

namespace Aperture

lemma uncross {j : ℤ} {r} (e : Lens p j B C r) :
    B.mass < C.mass ∧ ∃ D : Box L, D ≤ C ∧ Cross p (-j) D B 0 r := by
  let D : Box L := ⟨shifted p j B.band,C.age,C.pos⟩
  have d : D ≤ C := ⟨e.band, le_rfl⟩
  have l : B.mass < D.mass := by
    simp only [Box.mass,D,shifted,FBand.shift_len]
    exact mul_lt_mul_of_pos_right e.age B.band.len_pos
  refine ⟨l.trans_le (mass_mono d),D,d,?_,e.age,e.pos.le,?_⟩
  · simp [D,shifted, ← FBand.shift_add]
  · rw [sub_zero,crossDepth,min_comm,mul_right_comm]
    exact e.le

variable (h : t.Valid)
include h

lemma ev_le (p a b w B) :
    (t.evR p B w a b).range ≤ P.sp p a b (t.T w) ((t.evG B w).range) := by
  rw [← Mor.push_top, ← h.places.sp_top (Set.mem_univ _) _ _ (t.S B w)]
  exact h.places.push_sp_le (Set.mem_univ _) _ _ (t.ev B w) (Mor.push_top _).le

lemma ev_range (p a b) (hb : B.mass < w) :
    (t.evR p B w a b).range = P.sp p a b (t.T w) ((t.evG B w).range) := by
  refine eq_of_le_of_rk_ge (ev_le h ..) ?_
  have e : rk (t.evR p B w a b).range =
      Arith.width a b * rk (⊤ : (t.S B w).Cut) := by
    rw [← h.places.rk_top (Set.mem_univ p), ← Mor.push_top]
    exact R.deg_push_of_monic (h.evR_monic p hb a b) ⊤
  rw [h.places.rk_sp (Set.mem_univ _),e, ← Mor.push_top]
  exact (congrArg (Arith.width a b * ·) ((len _).sb_push_monic (h.evG_monic hb) ⊤)).le

lemma lens {j : ℤ} {r} (hc : C.mass ≤ w) (e : Lens p j B C r) :
    P.sp p 0 r (t.T w) ((t.evG B w).range) ≤ P.sp p 0 r (t.T w) ((t.evG C w).range) := by
  obtain ⟨l,D,d,x⟩ := uncross e
  have hw := C.mass_pos.le.trans hc
  rw [← ev_range h p _ _ (l.trans_le hc)]
  refine le_trans ?_ (ev_le h p 0 r w C)
  have k : t.cross p D B w 0 r ≫ₐ t.evR p D w 0 r = t.evR p B w 0 r := h.cross_ev x hw
  rw [← k, ← h.res_evR p d hw, ← Mor.seq_assoc]
  exact Mor.range_seq_le ..

end Aperture

theorem slot_valid (h : t.Valid) (g : t.RankLaws) (hw : 0 < w) (U) :
    (t.slotScalar w).Valid P U where
  bw := h.pos
  neutral := h.neutral hw.le
  width_pos := hw
  mult_pos := h.mult_pos
  rank := h.rank hw.le
  mono l _ := h.slotScalar_mono hw.le l
  slot_rank {B} hb := by
    change B.mass ≤ w at hb
    have d := g.eval_rank {B} (by simp) hw.le
    rw [Finset.sup_singleton, Finset.sum_singleton,min_eq_right hb] at d
    exact d
  indep f := g.eval_indep _ f.1 f.2
  lens _ _ _ := Aperture.lens h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
