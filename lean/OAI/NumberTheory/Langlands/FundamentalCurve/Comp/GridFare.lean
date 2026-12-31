module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard.LoomYard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.YardFare

/-! Grid fare for packet laws -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type} [Fintype ι]
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}
open scoped Ac
variable {L : ℝ} (Y : Yard B L) (e : ι ↪ ℕ)

open Real DyadRoot

def lg (n : ℕ) := log (2*2^n)
def logFee (x : ℝ) := log (2/x)

def rent (K : FBand L) (h s : ℝ) (n : ℕ) :=
  500 * K.lower * (h * (logFee K.len + lg n) + s * lg n)

def subring (n : ℕ) : Ringlet (grid n) := ⟨Subtype.val,Subtype.val_injective⟩

lemma lg_half (n : ℕ) : 1/2 ≤ lg n := by
  have l : log 2 ≤ lg n := Real.log_le_log (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
  have k := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  linarith

lemma log_fee (K : FBand L) (k : L ≤ 0.54) : 0 ≤ logFee K.len :=
  Real.log_nonneg ((one_le_div K.len_pos).mpr (K.short.trans (k.trans (by norm_num))))

lemma rent_nn (K : FBand L) (k : L ≤ 0.54) {h s : ℝ} (a : 0 ≤ h) (b : 0 ≤ s) (n) :
    0 ≤ rent K h s n :=
  have t := K.lower_pos
  have g := log_fee K k
  have l : 0 ≤ lg n := (by norm_num : (0:ℝ) ≤ 1/2).trans (lg_half _)
  by unfold rent; positivity

lemma band_narrow (K : FBand L) (k : L ≤ 0.54) : K.upper ≤ 3 * K.lower := by
  have p := add_one_le_exp (K.lo-K.hi)
  rw [exp_sub,le_div_iff₀ (Real.exp_pos _)] at p
  have q : K.hi-K.lo ≤ 0.54 := K.short.trans k
  unfold FBand.lower FBand.upper
  linarith only [p,mul_le_mul_of_nonneg_right q (exp_pos K.hi).le,exp_pos K.hi]

variable [PNT.DiscBound]

private lemma quoteNum (k : L ≤ 0.54) (I : Box L) (n : ℕ)
    {s h w r : ℝ} (hs : 0 ≤ s) (hh : I.age ≤ h) (hw : w ≤ 2*h)
    (hr : r ≤ s * (3 + log (2^n))) :
    I.moment * (w + I.age * Price.rate (cyclo n) I.band.len + r) ≤
      I.mass * rent I.band h s n := by
  have pos := I.pos.le
  have nnh := pos.trans hh
  have fee := log_fee I.band k
  have l := lg_half n
  have l' : log (2^n) ≤ lg n := Real.log_le_log (by positivity) (by
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  let D := h * (logFee I.band.len + lg n) + s * lg n
  have nn : 0 ≤ D := by
    have : 0 ≤ lg n := by linarith only [l]
    unfold D; positivity
  have p : Price.rate (cyclo n) I.band.len ≤ 100 * (logFee I.band.len + lg n) := by
    unfold Price.rate logFee lg
    unfold lg at l
    linarith only [rootDiscr_cyclo_le n,l]
  have pi := mul_le_mul_of_nonneg_left p pos
  have g : 1/2 ≤ logFee I.band.len + lg n := l.trans (le_add_of_nonneg_left fee)
  have z : 0 ≤ 100 * (logFee I.band.len + lg n) := by linarith only [g]
  have a : w + I.age * Price.rate (cyclo n) I.band.len + r ≤ 125 * D := by
    unfold D
    linarith only [pi,mul_le_mul_of_nonneg_right hh z,hr,hw,hs,nnh,
      mul_le_mul_of_nonneg_left g nnh,
      mul_le_mul_of_nonneg_left l hs, mul_le_mul_of_nonneg_left l' hs]
  refine (mul_le_mul_of_nonneg_left a I.moment_pos.le).trans ?_
  have e := moment I ((band_narrow I.band k).trans
    (show 3 * _ ≤ 4 * _ from mul_le_mul_of_nonneg_right (by norm_num) I.band.lower_pos.le))
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  unfold rent D; exact (by ring_nf; exact le_rfl)

namespace Yard
variable (a : Shape) (I : Box L) (w : ℝ)

omit [Coherent B.R] [PNT.DiscBound] in
lemma rect_rat (s P d) : (Y.slot a I w).Rational (Y.jet.rect a I w s P d) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Jets.rect,Finset.inf_empty]
    exact (Y.slot ..).rational_top
  | @insert i s _ ih =>
    rw [Jets.rect,Finset.inf_insert]
    exact (Y.laws.rational ..).inf ih

omit [Coherent B.R] in
lemma bill_rect (n : ℕ) (s : Finset ℕ) (P : ℕ → Site)
    (ok : ∀ i ∈ s, ∃ j : grid n, (subring n).pt j = P i)
    {h : ℝ} (hh : I.age ≤ h) (hw : w ≤ 2*h) :
    let d i := (a i : ℝ) / 2^n
    let x := Y.jet.rect a I w s P d
    Bill (Y.slot a I w) x (rk x * rent I.band h (∑ i ∈ s, d i) n) := by
  intro d x
  have nn i : d i ∈ Set.Ioc 0 (a i : ℝ) :=
    ⟨div_pos (a.cast_pos _) (by positivity),div_le_self (a.cast_pos _).le
      (one_le_pow₀ (by norm_num))⟩
  apply (bill (Y.rect_rat ..)).weaken
  apply (Y.laws.cheap (cyclo n) a I w s P d ?_).trans
  swap
  · intro i hi
    obtain ⟨j,e⟩ := ok i hi
    rw [← e]
    exact ⟨Site.over_unit.mpr (over_cyclo j.property), nn i⟩
  let m := ∏ i ∈ s, a.frac i (d i)
  have nm : 0 ≤ m := Finset.prod_nonneg fun _ _ => le_max_left ..
  have rank : rk x = a.mult * I.mass * m :=
    (Y.laws.rank ..).trans (congrArg (· * m) (Y.rank ..))
  rw [rank,Jets.rectQuote,mul_right_comm _ I.mass,mul_right_comm _ I.moment,
    mul_assoc _ I.moment,mul_assoc _ I.mass]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg a.mult_pos.le nm)
  refine quoteNum (Y.valid a).short I n (Finset.sum_nonneg (fun i _ => (nn i).1.le)) hh hw ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨j,e⟩ := ok i hi
  have z : (P i).height = 0 := e ▸ Site.height_ofDyad _
  have l : (a i : ℝ) / d i = 2^n := by
    unfold d; rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (a.cast_pos _).ne']
  rw [z,mul_zero,zero_add,l]

omit [Coherent B.R] in
lemma bill_slot (n : ℕ) {h} (hh : I.age ≤ h) (hw : w ≤ 2*h) :
    Bill (Y.slot a I w) ⊤ ((Y.slot a I w).rank * rent I.band h 0 n) := by
  have k := Y.bill_rect a I w n ∅ (fun _ => .origin) (by simp) hh hw
  dsimp only at k
  rw [Jets.rect,Finset.inf_empty,Sb.rk_top,Finset.sum_empty] at k
  exact k

omit [Coherent B.R] in
lemma bill_grid (n : ℕ) (s : Finset ℕ) (P : ℕ → Site)
    (ok : ∀ i ∈ s, ∃ j : grid n, (subring n).pt j = P i)
    {h : ℝ} (hh : I.age ≤ h) (hw : w ≤ 2*h) :
    let d i := (a i : ℝ) / 2^n
    Bill (Y.slot a I w) (Y.jet.rect a I w s P d)
      ((Y.slot a I w).rank * rent I.band h (∑ i ∈ s, d i) n / (2^n)^s.card) := by
  intro d
  have p : ∀ i ∈ s, a.frac i (d i) = ((2:ℝ)^n)⁻¹ := by
    intro i _
    rw [Shape.frac,div_right_comm,div_self (a.cast_pos _).ne',one_div,
      min_eq_right (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))),max_eq_right (by positivity)]
  apply (Y.bill_rect a I w n s P ok hh hw).weaken
  have rank : rk (Y.jet.rect a I w s P d) =
      (Y.slot a I w).rank * ∏ i ∈ s, a.frac i (d i) := Y.laws.rank ..
  rw [rank, Finset.prod_congr rfl p,Finset.prod_const,inv_pow,mul_right_comm,div_eq_mul_inv]


variable [ETape.StructureAPI] {I} (r : Tax I) (n : ℕ) [Fintype (grid n)]

open scoped Classical in
lemma bill_chip (j : ι → grid n)
    {h} (hh : I.age ≤ h) (hw : w ≤ 2*h) :
    let d := (subring n).depth (Y.loom e a w r)
    Bill (Y.slot a I w) ((subring n).chip (Y.loom e a w r) j)
      ((Y.slot a I w).rank * rent I.band h (∑ i, d i) n / Fintype.card (ι → grid n)) := by
  intro d
  let s := Finset.univ.map e
  let P := Function.extend e ((subring n).pt ∘ j) (fun _ => Site.origin)
  have p i : P (e i) = (subring n).pt (j i) := e.injective.extend_apply ..
  have b i : (a (e i) : ℝ) / 2^n = d i := by
    unfold d Ringlet.depth
    rw [← Nat.card_eq_fintype_card,card_grid,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have k := Y.bill_grid a I w n s P (by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact ⟨_,(p i).symm⟩) hh hw
  dsimp only [s] at k
  rw [Jets.rect,Finset.inf_map,Finset.inf_univ_eq_iInf,Finset.sum_map, Finset.card_map,
    Finset.card_univ] at k
  simp only [Function.comp_def,p,b] at k
  rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := grid n),card_grid,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact k

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
