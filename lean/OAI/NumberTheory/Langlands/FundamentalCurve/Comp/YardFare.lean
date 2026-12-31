module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Vertical fare
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric
variable {B : Base} {L : ℝ}
open MDS

lemma band_moment (K : FBand L) : K.moment ≤ K.len * K.upper := by
  have h := Real.add_one_le_exp (K.lo-K.hi)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  unfold FBand.moment FBand.len FBand.upper FBand.lower
  linarith only [h]

lemma moment (I : Box L) {x} (k : I.band.upper ≤ x) : I.moment ≤ I.mass * x := by
  unfold Box.moment Box.mass
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((band_moment _).trans (mul_le_mul_of_nonneg_left k I.band.len_pos.le)) I.pos.le

namespace Quote
variable {R : Arith} {ι : Type*} {A C : R.Bundle} {X : ι → A.Cut} {p : ι → ℝ}

lemma bot (A : R.Bundle) (p : ι → ℝ) : Quote A (fun _ => ⊥) p where
  rational _ := A.rational_bot
  bound := ⟨charge A ⊥, by simp only [Sb.rk_bot, mul_zero, add_zero, le_refl, implies_true]⟩

lemma sat {f} (hf : Mor.SatMono (f : Mor A.obj C.obj)) (h : Quote A X p) :
    Quote C (fun i => (A.map C f).push (X i)) p where
  rational i := (h.rational i).push C f
  bound := h.bound.imp fun _ g i => by
    have k : rk ((A.map C f).push (X i)) = _ :=
      (len _).sb_push_monic ((A.monic_map_iff C f).mpr hf.monic) _
    rw [k,charge,A.d_push_sat C hf]
    exact g _

end Quote

namespace Yard
variable (Y : Yard B L) (a : Shape) (I : Box L) (w : ℝ) (i : ℕ)
  [Coherent B.R]

lemma fare (F : GField) {x y} (k : I.band.upper ≤ x)
    (hy : y ∈ Set.Icc 0 (a i : ℝ)) :
    Quote (Y.slot a I w) (fun P : Sites F.toLField => Y.pkt a I w i P.val y)
      (fun P => P.val.height * (x*(a i-y))) := by
  rcases hy.1.eq_or_lt with z|p
  · have e P : Y.pkt a I w i P y = ⊥ := (Y.axis ..).bot _ z.ge
    simp only [e]
    exact Quote.bot ..
  let s := w + I.age * Price.rate F I.band.len
  let t := y * (3 + Real.log ((a i : ℝ)/y))
  refine ⟨fun _ => Y.laws.rational .., a.mult * I.moment * a.frac i y * (s+t), fun P => ?_⟩
  rw [pkt_rank,rank]
  have h := Y.laws.cheap F a I w {i} (fun _ => P.val) (fun _ => y)
    (by simpa using And.intro P.2 (show y ∈ Set.Ioc _ _ from ⟨p,hy.2⟩))
  rw [Jets.rect,Finset.inf_singleton,Jets.rectQuote,
    Finset.prod_singleton, Finset.sum_singleton] at h
  apply h.trans
  change _ * (s + (_ + t)) ≤ _
  have nn : 0 ≤ (a i - y) * P.val.height * a.mult * a.frac i y :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2)
      (Site.height_nonneg _)) a.mult_pos.le) (le_max_left ..)
  linear_combination mul_le_mul_of_nonneg_left (moment I k) nn

variable [ETape.StructureAPI] {I}

omit [Coherent B.R] in
lemma room (r : Tax I) (j u) :
    (Y.base a w r).room j u =
      (SlotBand.panel (Y.valid a) I w).tile j.lo j.hi (r.clock u) :=
  (SlotBand.panel ..).tile_bin r j (r.nn u) (r.le u)

lemma firm (r : Tax I) (F : GField) :
    Firm (Y.slot a I w) (Y.axis a I w i) (Y.base a w r) F.toLField where
  pkt := Y.laws.rational a I w i
  age u := SlotBand.paid _ _ _ _ (r.le u)
  bin j := by
    unfold base SlotBand.pattern
    rw [Fresco.bin]
    exact SlotBand.paid _ _ _ _ le_rfl
  quoted := by
    intro j u y _ _ hy
    simp only [ray,room]
    let f := SlotBand.panel (Y.valid a) I w
    refine f.tile_induction j.lo j.hi _ (r.le u)
      (fun U => Quote (Y.slot a I w)
        (fun P : Sites F.toLField => Y.pkt a I w i P.val y ⊓ U)
        (fun P => P.val.height * (j.hi * (a i - y)))) ?_ ?_
    · simpa only [inf_bot_eq] using Quote.bot _ _
    · intro K k lo hi _
      have upper : K.band.upper ≤ j.hi := by
        rw [FBand.upper,←hi]
        exact (coord_span (by rw [lo,hi]; exact K.band.lt)).2
      have q := (Y.fare a K w i F upper hy).sat ((Y.valid a).res_sat w k)
      convert q using 1
      funext P
      exact (Y.window _ _ _ k ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
