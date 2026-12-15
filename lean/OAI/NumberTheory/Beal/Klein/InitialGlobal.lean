module

public import OAI.NumberTheory.Beal.Klein.LatticeConditions
public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.Linear
import OAI.NumberTheory.Beal.Klein.Map
import Mathlib.Tactic.LinearCombination

/-!
# Finding a candidate in the initial (3,4,7) lattice

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial
open Phys

structure Setup (L : Mat ℝ) (A : Form ℤ) : Prop where
  vol : L.vol = 1
  model : Model L 1 A.cast
  legal : Legal A

theorem setup [PhysicalTheory] [GeometryTheory] (loc : LocalGoal) (s : Solution) :
    ∃ L A, Setup L A ∧ Lifted s L.a := by
  obtain ⟨v, lv⟩ := GeometryTheory.lift s
  obtain ⟨a,b,bez,legal⟩ := loc s
  refine ⟨mainBasis v a b, _, ⟨?_, ?_, legal⟩, lv⟩
  · rw [PhysicalTheory.mainVol]
    change _ + _ * (invs v).j = _
    rw [lv.1]
    simp only [InvData.m, mul_zero, zero_mul, add_zero]
    exact_mod_cast bez
  · have h : (initial s).map (↑) = invs v := by
      simp [lv.1, initial, InvData.map]
    rw [Form.cast, (IsMap.intCast ℝ).mainForm, h]
    exact PhysicalTheory.mainModel ..

lemma t9 {A : Form ℤ} (hA : Integral A) (v : Vec ℤ) : A.t9 v = 9 * t A v := by
  rw [Form.t9, hA, Mat.mulVec_scale, Vec.scale_dot, Vec.dot_scale, ← mul_assoc]
  rfl

lemma sift [PhysicalTheory] (sieve : SiftGoal)
    (x : Vec ℝ) (d : InvData ℤ) (hx : x.sq ≤ 7.72)
    (realize : invs x = d.cast) (sign : 0 ≤ d.j) (ok : allowed d.q d.h d.t) :
    d ∈ candidates ∨ d ∈ exceptions := by
  obtain ⟨rq,rh,rt,rj⟩ : q x = d.q ∧ h x = d.h ∧ Phys.t x = d.t ∧ j x = d.j :=
    InvData.mk.inj realize
  obtain ⟨bq,bh,bl,bu⟩ := PhysicalTheory.upper x
  rw [rq] at bq
  rw [rh] at bh
  rw [rt] at bl bu
  have nn : 0 ≤ x.sq := by simp only [Vec.sq, Vec.dot, ← pow_two]; positivity
  have bd (c : ℝ) (n : ℕ) (hc : 0 ≤ c) : c * x.sq^n ≤ c * 7.72^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn hx n) hc
  refine sieve d ?_ ?_ ?_ ?_ sign ?_ ok
  · have hr : |(d.q:ℝ)| < 7 := (bq.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    have : |d.q| < 7 := by exact_mod_cast hr
    rw [abs_lt] at this
    omega
  · have hr : |(d.h:ℝ)| < 125 := (bh.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    have : |d.h| < 125 := by exact_mod_cast hr
    rw [abs_lt] at this
    omega
  · have hr : (-163840:ℝ) ≤ d.t :=
      le_trans (by norm_num) ((neg_le_neg (bd _ _ (by norm_num))).trans bl)
    exact_mod_cast hr
  · have hr : (d.t:ℝ) < 98304 :=
      (bu.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    exact_mod_cast hr
  · apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow, (IsMap.intCast ℝ).rhs, ← rj, ← rq, ← rh, ← rt]
    exact PhysicalTheory.syzygy x

namespace Setup
variable [PhysicalTheory] {L : Mat ℝ} {A : Form ℤ}
variable (s : Setup L A)
include s

lemma eval_real (v : Vec ℤ) :
    q (L.mulVec v.cast) = A.q v ∧
    h (L.mulVec v.cast) = A.h v ∧
    Phys.t (L.mulVec v.cast) = t A v := by
  have map := IsMap.intCast ℝ
  have h := PhysicalTheory.eval (s.vol ▸ by norm_num) s.model v.cast
  rw [Form.cast, Vec.cast, ← map.q, ← map.h, ← map.t9, t9 s.legal.integral] at h
  simp [s.vol] at h
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma ready : Ready L := by
  refine ⟨s.vol, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨rq,rh,rt⟩ := s.eval_real v
  unfold q at rq
  unfold Phys.t at rt
  refine ⟨⟨-3 * A.q v, ?_⟩, ⟨_,rh⟩, ⟨12 * t A v, ?_⟩⟩
  · push_cast
    linear_combination -3*rq
  · push_cast
    linear_combination 12*rt

/-- Realization with nonnegative j by possibly flipping the vector. -/
lemma realize (v : Vec ℤ) :
    ∃ x k, InL L x ∧ 0 ≤ k ∧ invs x = (row A v k).cast ∧
      x.sq = (L.mulVec v.cast).sq := by
  obtain ⟨rq,rh,rt⟩ := s.eval_real v
  obtain ⟨k,rj⟩ := PhysicalTheory.integral_j s.vol s.model ⟨v,rfl⟩ ⟨_,rq⟩ ⟨_,rh⟩ ⟨_,rt⟩
  rcases le_total 0 k with hk|hk
  · exact ⟨_, k, ⟨v,rfl⟩, hk, InvData.ext rq rh rt rj, rfl⟩
  · refine ⟨(L.mulVec v.cast).scale (-1), -k, ⟨-v, ?_⟩, neg_nonneg.mpr hk, ?_, ?_⟩
    · have eq : ((-v).cast : Vec ℝ) = -v.cast := by ext <;> simp
      rw [eq, Mat.mulVec_neg, Vec.neg_scale, Vec.one_scale]
    · rw [PhysicalTheory.hom, rq,rh,rt,rj]
      norm_num [InvData.cast, InvData.map, row]
    · rw [Vec.sq_scale]; norm_num

lemma candidate [GeometryTheory] (sieve : SiftGoal) :
    ∃ x d, InL L x ∧ d ∈ candidates ∧ invs x = d.cast := by
  by_contra no
  have bad (v : Vec ℤ) (prim : Primitive v) (small : (L.mulVec v.cast).sq ≤ 7.72) :
      ∃ k, row A v k ∈ exceptions := by
    obtain ⟨x,k,mem,sign,inv,sq⟩ := s.realize v
    rcases sift sieve x _ (sq.trans_le small) inv sign (s.legal.ok v prim) with hit|exc
    · exact (no ⟨_,_,mem,hit,inv⟩).elim
    · exact ⟨_,exc⟩
  obtain ⟨U,det,short1,short2⟩ := GeometryTheory.short L s.vol
  obtain ⟨i,exc1⟩ := bad U.a ⟨_, det⟩ short1
  have exc_q (d : InvData ℤ) (e : d ∈ exceptions) : 1 ≤ |d.q| := by
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have q1 : 1 ≤ |q (L.mulVec U.a.cast)| := by
    rw [(s.eval_real U.a).1]
    exact_mod_cast exc_q _ exc1
  rw [Mat.det, Vec.dot_cross_rotate] at det
  obtain ⟨k,exc2⟩ := bad U.b ⟨_, det⟩ (short2 q1)
  rw [Vec.dot_cross_rotate, Vec.dot_comm] at det
  exact s.legal.incompatible ⟨_,det⟩ exc1 exc2

end Setup

public theorem candidate_of_local [PhysicalTheory] [GeometryTheory]
    (loc : LocalGoal) (sieve : SiftGoal) : CandidateGoal := by
  intro s
  obtain ⟨L,A,h,lift⟩ := setup loc s
  obtain ⟨x,d,hx⟩ := h.candidate sieve
  exact ⟨L,A,x,d,h.ready,lift,h.model,hx⟩

end OAI.NumberTheory.Beal.Klein.Initial
