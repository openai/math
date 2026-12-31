module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossAlignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Alignment of actual and slot kernels at an evaluation

Aligned profiles under a return have actual inclusion on reduction,
read at an evaluation witnessing the alignment.

We extend the atom comparison by the analytic crossing rule. To
pass to slots at arbitrary widths, transport by other-prime radix
from the broad case, where we can evaluate onto the slot.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Profile Set Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {p : Nat.Primes} {d : ℝ} {r : TimeGroup G} {f g f' g' : Profile G}

lemma Aligned.inf (h : Aligned p r d f g) (h' : Aligned p r d f' g') :
    Aligned p r d (f ⊓ f') (g ⊓ g') := by
  intro z hz
  change 0 < min _ _ at hz
  obtain ⟨a,b⟩ := lt_min_iff.mp hz
  change d ≤ (min _ _ - min _ _) * _
  rcases le_total (f z) (f' z) with le|le
  · rw [min_eq_left le]
    exact (h z a).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ..) _)
      (aperture_pos ..).le)
  · rw [min_eq_right le]
    exact (h' z b).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right ..) _)
      (aperture_pos ..).le)

lemma Cross.bar_aligned [CompactSpace G] {L a b} {B C : Box L} {j : ℤ}
    (c : Cross p j B C a b) (step : r.1.toAdd = j * logPrime p)
    {s t : Set G} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (match_ : (· * r.2) ⁻¹' t ⊆ s) :
    Aligned p r (b-a) (B.bar hs) (C.bar ht) := by
  intro z hz
  have m := (C.bar_pos_iff ht).mp hz
  have n : z.1.toAdd ∈ B.band.region := by
    have hz' := m.1
    rw [c.band, ← step] at hz'
    exact ⟨lt_of_add_lt_add_right hz'.1, le_of_add_le_add_right hz'.2⟩
  rw [C.bar_mem ht m,B.bar_mem hs ⟨n,match_ m.2⟩, aperture, ← mul_assoc]
  exact c.bound.trans (mul_le_mul_of_nonneg_left
    (min_le_min (Real.exp_le_exp.mpr n.1.le) (Real.exp_le_exp.mpr m.1.1.le))
    (mul_nonneg (sub_nonneg.mpr c.age.le) (logPrime_pos _).le))

end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

private lemma eval_gap_inf {R : Arith} {v : R.Place} (e : v.Eval)
    {X : R.C} (hx : v.IsLocal X) (S A B : Sb X) :
    e.gap S (A ⊓ B) ≤ e.gap S A + e.gap S B := by
  refine le_trans ?_ (add_le_add le_rfl
    (e.gap_mono hx (inf_le_left (b := A)) le_rfl))
  unfold Arith.Place.Eval.gap
  rw [inf_assoc]
  linarith

lemma PrimePlaces.isLocal {R : Arith} (P : PrimePlaces R) (p) (a b) (X) :
    (P.place p).IsLocal (P.reduce p a b X) :=
  (P.place p).isLocal_reduce ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt

open Multiplicative
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}
variable (v : l.ValidAt p h)
include v

variable {B C : Box L} {s : Set G}

variable [LengthComplete R.G] [EvalRank] (e : P.Eval p)

lemma slot_eval_gap (B w a b f g) :
    e.gap (l.spSlotK p B w a b f) (l.spSlotK p B w a b g) =
      width a b * gap (l.slotK B w f) (l.slotK B w g) := by
  have := v.tape.places.spec v.mem
  have len (f) : e.len (l.spSlotK p B w a b f).obj = width a b * rk (l.slotK B w f) :=
    e.len_sp (P.spec p) ..
  rw [Place.Eval.gap,gap,← (v.slot_laws B w a b).sup,
    ← (v.label.slot_laws v.tape B w).sup,len,len,mul_sub]

variable {w : ℝ}

lemma actual_eval_gap_le (hw : 0 ≤ w) (a b f g) :
    e.gap (l.actual p w a b f) (l.actual p w a b g) ≤
      width a b * t.mult * (g - f).mass := by
  have K := v.actual_laws hw a b
  have loc := P.isLocal p a b (t.T w).obj
  refine Box.cover_induction v.tape.pos (P := fun g =>
    e.gap (l.actual p w a b f) (l.actual p w a b g) ≤
      width a b * t.mult * (g-f).mass) ?_ ?_ g
  · intro B g fit
    rw [v.actual_fit hw a b fit, mul_assoc]
    refine (e.gap_mono loc (v.actual_le hw a b f B) le_rfl).trans
      ((e.gap_pull loc (P.isLocal ..) ..).trans ?_)
    rw [v.slot_eval_gap]
    exact mul_le_mul_of_nonneg_left ((v.label.slot_laws v.tape B w).gap_le ..)
      (le_max_right ..)
  · intro i j d hi hj
    have mass := mass_sup_add_mass_inf (i-f) (j-f)
    have dz := d.mono (tsub_le_self (a := i) (b := f)) (tsub_le_self (a := j) (b := f))
    rw [disjoint_iff_inf_le] at dz
    have join : (i ⊔ j) - f = (i-f) ⊔ (j-f) :=
      eq_of_forall_ge_iff fun _ => by simp only [tsub_le_iff_right,sup_le_iff]
    rw [show _ = (0 : Profile G) from le_antisymm dz bot_le,mass_zero,add_zero, ← join] at mass
    rw [mass,mul_add,K.sup]
    exact (eval_gap_inf e loc ..).trans (add_le_add hi hj)

lemma actual_eval_dx_le (hw : 0 ≤ w) (a b f g) :
    e.dx (l.actual p w a b f) (l.actual p w a b g) ≤
      width a b * t.mult * dist f g := by
  rw [dist_comm,dist_eq_mass_sub_add,mul_add]
  exact add_le_add (v.actual_eval_gap_le e hw ..) (v.actual_eval_gap_le e hw ..)

lemma actual_eval_continuous (hw : 0 ≤ w) (a b) :
    Continuous (fun x : Profile G × Profile G =>
      e.gap (l.actual p w a b x.1) (l.actual p w a b x.2)) := by
  let K := l.actual p w a b
  let c := width a b * t.mult
  have nn : 0 ≤ c := mul_nonneg (le_max_right ..) v.tape.mult_pos.le
  have loc := P.isLocal p a b (t.T w).obj
  have bd (x y : Profile G × Profile G) :
      e.gap (K x.1) (K x.2) - e.gap (K y.1) (K y.2) ≤ (c+c) * dist x y := by
    have step (f g : Profile G) (le : dist f g ≤ dist x y) :
        e.gap (K f) (K g) ≤ c * dist x y :=
      (e.gap_le_dx loc ..).trans
        ((v.actual_eval_dx_le e hw a b f g).trans (mul_le_mul_of_nonneg_left le nn))
    linarith only [step x.1 y.1 (by rw [Prod.dist_eq]; exact le_max_left ..),
      step y.2 x.2 (by rw [dist_comm, Prod.dist_eq]; exact le_max_right ..),
      e.gap_triangle loc (K x.1) (K y.1) (K x.2),
      e.gap_triangle loc (K y.1) (K y.2) (K x.2)]
  apply LipschitzWith.continuous (K := (c+c).toNNReal)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (add_nonneg nn nn), Real.dist_eq, abs_sub_le_iff]
  exact ⟨bd x y, by rw [dist_comm]; exact bd y x⟩

variable {f g : Profile G} {a b : ℝ}

omit [EvalRank] in
private lemma atom_gap_le (hw : 0 ≤ w) {j : ℤ} (c : Cross p j B C a b)
    {s u : Set G} (hs : MeasurableSet s) (hu : MeasurableSet u)
    (mu : (· * h e ^ j) ⁻¹' u = s) :
    e.gap (l.actual p w a b (B.bar hs)) (l.actual p w a b (C.bar hu)) ≤ 0 := by
  let ev := t.evR p B w a b
  let f := t.cross p B C w a b
  have sq : t.evR p C w a b = ev ≫ₐ f := (v.tape.ev_cross v.mem c hw).symm
  rw [v.actual_fit hw a b (B.bar_le_profile hs),
    v.actual_fit hw a b (C.bar_le_profile hu), sq,
    v.slot_bar_self, v.slot_bar_self, Mor.seq_pull]
  have lb := P.isLocal p a b (t.S B w).obj
  have lc := P.isLocal p a b (t.S C w).obj
  refine (e.gap_pull (P.isLocal ..) lb ev ..).trans ?_
  rw [← e.gap_gc lb lc, e.gap_eq lc, sub_nonpos]
  have z := v.localAt.cross w e c hu.compl
  dsimp only at z
  rw [preimage_compl,mu] at z
  exact z.le

/-- Aligned profiles: actual inclusion at the evaluation. -/
lemma actual_aligned (hw : 0 ≤ w) (j : ℤ)
    (al : Aligned p ((ofAdd (logPrime p), h e) ^ j) (b-a) f g) :
    e.gap (l.actual p w a b f) (l.actual p w a b g) = 0 := by
  have K := v.actual_laws hw a b
  have loc := P.isLocal p a b (t.T w).obj
  apply le_antisymm _ (e.gap_nonneg loc ..)
  by_cases le : b ≤ a
  · exact (v.actual_eval_gap_le e hw ..).trans
      (by rw [width,max_eq_right (sub_nonpos.mpr le),zero_mul,zero_mul])
  refine CrossRule.of_aligned (L := L)
    (R := fun f g => e.gap (l.actual p w a b f) (l.actual p w a b g) ≤ 0)
    ?_ al
  refine ⟨v.tape.pos, sub_pos.mpr (not_le.mp le), ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_le (v.actual_eval_continuous e hw a b) continuous_const
  · intro f; rw [K.zero]; exact (e.gap_of_le le_top).le
  · intro f g k hi kg
    exact (e.gap_mono loc le_rfl (K.anti kg)).trans hi
  · intro _ _ _ _ h i
    rw [K.sup,K.sup]
    exact (eval_gap_inf e loc ..).trans (add_nonpos
      ((e.gap_mono loc inf_le_left le_rfl).trans h)
      ((e.gap_mono loc inf_le_right le_rfl).trans i))
  · intro B C shift age dep s u hs hu equ
    exact v.atom_gap_le e hw (j := j)
      ⟨by simpa using shift,age,le_of_not_ge le,dep⟩ hs hu (by simpa using equ)

/-- Slot version, for all widths: crossing respects aligned profiles,
using the same shift. -/
lemma slot_aligned {j : ℤ} (c : Cross p j B C a b)
    (al : Aligned p ((ofAdd (logPrime p), h e) ^ j) (b-a) f g) (u) :
    e.gap ((t.cross p B C u a b).push (l.spSlotK p B u a b f))
      (l.spSlotK p C u a b g) = 0 := by
  obtain ⟨q,hq,ne⟩ := v.tape.exists_other p
  obtain ⟨w,wfor⟩ := exists_gt (max u (B.age * logPrime p))
  obtain ⟨uw,wide⟩ := max_le_iff.mp wfor.le
  have hw := (mul_pos B.pos (logPrime_pos p)).le.trans wide
  have cmp := v.tape.cross_comparison v.mem c
  have loc (B w) := P.isLocal p a b (t.S B w).obj
  apply le_antisymm _ (e.gap_nonneg (loc ..) ..)
  rw [e.gap_gc (loc ..) (loc ..), ← v.slot_rad_pull hq ne B uw,
    ← v.slot_rad_pull hq ne C uw, ← Mor.seq_pull,
    ← cmp.rad hq uw, Mor.seq_pull]
  refine (e.gap_pull (loc ..) (loc ..) ..).trans ?_
  have full : Aligned p ((ofAdd (logPrime p), h e) ^ j) (b-a)
      B.profile C.profile :=
    c.bar_aligned (by simp) .univ .univ (subset_univ _)
  have m := v.actual_aligned e hw j (al.inf full)
  rw [v.actual_clip hw, v.actual_clip hw, ← cmp.ev hw, Mor.seq_pull,
    ← e.gap_gc (P.isLocal ..) (loc ..), (v.tape.evR_epic v.mem wide a b).push_pull] at m
  exact m.le

/-- The specialized source also satisfies the actual target conditions. -/
lemma sp_actual_aligned (hw : 0 ≤ w) (j : ℤ)
    (al : Aligned p ((ofAdd (logPrime p), h e) ^ j) (b-a) f g) :
    e.gap (l.spKernel p w a b f) (l.actual p w a b g) = 0 := by
  have loc := P.isLocal p a b (t.T w).obj
  apply le_antisymm _ (e.gap_nonneg loc ..)
  exact (e.gap_mono loc (v.sp_le_actual hw ..) le_rfl).trans
    (v.actual_aligned e hw j al).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
