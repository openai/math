module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.GridFare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard.Shorten
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Select
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Cost selection, short vertical axes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type} [Fintype ι]
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}
open scoped Ac
variable {L : ℝ} (Y : Yard B L) (e : ι ↪ ℕ)

lemma bill_zero {R : Arith} {X : R.Bundle} (h : X.Neutral) : Bill X ⊤ 0 := by
  rw [Bill,X.d_top,h.deg,neg_zero]

lemma rent_mono (K : FBand L) (n : ℕ) {h x y} (l : x ≤ y) :
    rent K h x n ≤ rent K h y n := by
  have p := K.lower_pos
  unfold rent
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right l
    (by linarith only [lg_half n]))) (by positivity)

private lemma lg_jump (n j : ℕ) : lg (n+3*j) ≤ 4*2^j*lg n := by
  have r (n : ℕ) : lg n = (n+1 : ℝ) * Real.log 2 := by
    rw [lg, Real.log_mul (by positivity) (by positivity),Real.log_pow]
    ring
  rw [r,r,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  have p : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have l : (j:ℝ) < 2^j := by exact_mod_cast j.lt_two_pow_self
  push_cast
  linarith only [l,p,Nat.cast_nonneg (α:=ℝ) n,
    mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℝ) n)]

lemma rent_jump (K : FBand L) (l : L ≤ 0.54) (n j : ℕ) {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) :
    rent K h s (n+3*j) ≤ 4*2^j*rent K h s n := by
  have t := lg_jump n j
  have f := le_mul_of_one_le_left (log_fee K l)
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4)
      (one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 2)))
  have p := K.lower_pos
  rw [rent,rent,mul_left_comm (4*_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linear_combination mul_le_mul_of_nonneg_left (add_le_add f t) hh +
    mul_le_mul_of_nonneg_left t hs

namespace Yard

variable {a b : Shape} {I : Box L} {w : ℝ}

omit [Coherent B.R] in
lemma debit (a : Shape) (wide : I.mass < w) : Debit (Y.slot a I w) :=
  Debit.of_mono ((Y.slot a I w).integral_map _ ((Y.tape a).ev ..))
    ((Y.valid a).evG_monic wide)
    ((Y.valid a).neutral (I.mass_pos.trans wide).le).nonpos

omit [Coherent B.R] in
lemma debit_tensor [B.R.NeutralTensor] (a : Shape) (wide : I.mass < w) (k : C.Neutral) :
    Debit ((Y.slot a I w).tensor C) :=
  Debit.of_mono (((Y.slot a I w).integral_map _ ((Y.tape a).ev ..)).tensor C.integral_aid)
    (((Y.valid a).evG_monic wide).tensor (by rw [Mor.monic_iff_ker,Mor.ker_aid]))
    (((Y.valid a).neutral (I.mass_pos.trans wide).le).tensor k).nonpos

variable [ETape.StructureAPI] [PNT.DiscBound]


omit [Coherent B.R] [ETape.StructureAPI] [PNT.DiscBound] in
lemma rank_pos (a : Shape) (I : Box L) (w) : 0 < (Y.slot a I w).rank := by
  rw [Y.rank]; exact mul_pos a.mult_pos I.mass_pos

omit [Coherent B.R] in
lemma bill_age (a : Shape) (r : Tax I) (wide : I.mass < w) (hw : w ≤ 2*I.age)
    (u n) : Bill (Y.slot a I w) ((Y.base a w r).age u)
      ((Y.slot a I w).rank * rent I.band I.age 0 n) := by
  have nn := rent_nn I.band (Y.valid a).short I.pos.le (le_refl 0) n
  change Bill _ ((SlotBand.panel ..).tile ..) _
  rcases (r.nn u).eq_or_lt with z|pos
  · rw [← z,Fresco.tile_zero]
    exact (bill_bot _).weaken (mul_nonneg (Y.rank_pos ..).le nn)
  let J : Box L := ⟨I.band,_,pos⟩
  have l : J.mass ≤ I.mass :=
    mul_le_mul_of_nonneg_right (r.le _) I.band.len_pos.le
  erw [(SlotBand.panel _ I w).tile_cell J (coord_left (I:=I) le_rfl) (coord_right (I:=I) le_rfl)]
  change Bill _ ((Y.tape a).resG I J w).range _
  rw [← Mor.push_top]
  apply bill_push ⟨_,rfl⟩ (Y.debit a (l.trans_lt wide))
  apply (Y.bill_slot a J w n (r.le _) hw).weaken
  rw [Y.rank,Y.rank]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l a.mult_pos.le) nn

open DyadRoot

variable (r : Tax I) (m : Motif C ι) [B.R.NeutralTensor]

def tooth (a : Shape) (n : ℕ) := ∑ i, (a (e i) : ℝ)/2^n

section
omit [ETape.StructureAPI] [PNT.DiscBound]
lemma tooth_nn (a : Shape) (n) : 0 ≤ tooth e a n :=
  Finset.sum_nonneg fun _ _ => div_nonneg (a.cast_pos _).le (by positivity)

lemma tooth_mono (a : Shape) : Antitone (tooth e a) :=
  fun _ _ l => Finset.sum_le_sum (fun _ _ => div_le_div_of_nonneg_left (a.cast_pos _).le
    (by positivity) (pow_le_pow_right₀ (by norm_num) l))

lemma tooth_jump (a : Shape) (n j) :
    tooth e a (n+3*j) = tooth e a n * Scan.s j := by
  rw [tooth,tooth,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Scan.s,pow_add,pow_mul,← div_div,one_div,inv_pow]

  norm_num [div_eq_mul_inv]
end

variable (wide : I.mass < w) (hw : w ≤ 2*I.age)
    (ha : Short e a) (hb : Short e b) (f : Slice a b)
    (margin : ∀ i, (b (e i) : ℝ) + m.width i / r.freq.lo < a (e i))
    (k : C.Neutral) (pos : 0 < C.rank) (rot : m.Rolls)
    (good : m.Woven (Y.loom e b w r))
include wide hw ha hb f margin k pos rot good

private lemma step_plan (n : ℕ) {x} (l : r.freq.hi * tooth e a n < x) :
    let V := m.cut (Y.loom e b w r)
    let U := m.stage (Y.loom e a w r)
    ∃ s : Shuttle ((Y.slot a I w).tensor C) ((Y.slot b I w).tensor C),
      charge _ s.graph ≤ (Y.slot a I w).rank * rent I.band I.age (tooth e a n) n * C.rank ∧
      ∀ t, V (t-x) ≤ s.run (U t) ∧ s.run (U t) ≤ V (t+x) := by
  classical
  let := Fintype.ofFinite (grid n)
  have : Nonempty (grid n) := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card,card_grid]; positivity)
  let v := Y.loom e a w r
  let g := subring n
  have sum : (∑ i, g.depth v i) = tooth e a n := by
    unfold Ringlet.depth tooth
    rw [← Nat.card_eq_fintype_card,card_grid,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have cost j := Y.bill_chip e a w r n j le_rfl hw
  obtain ⟨s,budget,turn⟩ := Motif.transfer g rot (Y.debit_tensor a wide k)
    (Y.debit_tensor b wide k) (bill_zero k) (fun j => (cost j).rat)
    (f:=Y.jet.projSG f I w) ⟨_,rfl⟩
    (v:=v) (v':=Y.loom e b w r) (fun u p y => Y.proj_foot f w r p ha hb u y)
  refine ⟨s,budget.trans ?_, Motif.lap (v:=v) g good margin s turn ?_⟩
  · apply mul_le_mul_of_nonneg_right _ pos.le
    refine (Finset.sum_le_sum (fun j _ => (cost j).bound)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity),sum]
  rw [Loom.tax,← Finset.mul_sum,sum]
  exact l

lemma select_fare {u x F : ℝ} (hx : 0 < x) (price : 0 < F)
    (low : ∀ t ≤ u+x, Bill C (m.span (Motif.root 1) t) (C.rank * F))
    (n : ℕ) (l : r.freq.hi * tooth e a n < x/64) :
    ∃ t ∈ Set.Ioc u (u+x), Bill ((Y.slot b I w).tensor C) (m.cut (Y.loom e b w r) t)
      (14 * (((Y.slot a I w).tensor C).rank * (F + 4 * rent I.band I.age (tooth e a n) n))) := by
  have kL := (Y.valid a).short
  have tn := tooth_nn e a n
  have nn := rent_nn I.band kL I.pos.le tn n
  have ra := Y.rank_pos a I w
  have vol := mul_pos ra pos
  rw [show ((Y.slot a I w).tensor C).rank = (Y.slot a I w).rank * C.rank from
    B.R.rank_tensor ..]
  refine select (Y.debit_tensor a wide k) (Y.debit_tensor b wide k)
    (m.stage_mono (Y.loom e a w r)) (m.cut_mono _) (m.open_cut _) hx ?_ ?_ ?_
  · positivity
  · intro t ht
    apply Bill.weaken (m.bill_stage (Y.loom e a w r) (fun u => Y.bill_age a r wide hw u n)
      (fun s h => low _ (h.trans ht)) (mul_nonneg ra.le (rent_nn I.band kL I.pos.le le_rfl n))
      (by positivity))
    have cmp := rent_mono I.band n (h:=I.age) tn
    linear_combination mul_le_mul_of_nonneg_left cmp vol.le + 3 * mul_nonneg vol.le nn
  intro j
  have h : r.freq.hi * tooth e a (n+3*j) < x * Scan.s j / 64 := by
    rw [tooth_jump]
    linear_combination mul_lt_mul_of_pos_right l (Scan.small j).1
  obtain ⟨s,c,z⟩ := Y.step_plan e r m wide hw ha hb f margin k pos rot good _ h
  refine ⟨s,c.trans ?_,fun t _ => z t⟩
  have g := (rent_mono I.band _ (tooth_mono e a (Nat.le_add_right n (3*j)))).trans
    (rent_jump I.band kL n j I.pos.le tn)
  have p : 0 ≤ 2^j * ((Y.slot a I w).rank * C.rank * F) := by positivity
  linear_combination mul_le_mul_of_nonneg_left g vol.le + p

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
