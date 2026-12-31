module

public import OAI.NumberTheory.Langlands.Green
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthMean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixAPI
import OAI.NumberTheory.Langlands.Profile.StrictCover
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Upper & erosion depths for Green
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base

open _root_.MeasureTheory ArithmeticIntersections Arith TimeGroup Set Filter Topology Profile
open scoped ENNReal Ac

variable {B : Base} {F : GField} [IsCompactLie F.G] {L} {t : Tape B.P L}

structure Glass (l : t.Label F.G) : Prop where
  mech : l.Mechanic
  moment : B.MomentLaw
  contact : (B.artin F).ContactLaw
  speaks : l.Speaks (B.artin F)

namespace Glass

variable {l : t.Label F.G} (h : Glass l)
include h

lemma braid : (B.artin F).BraidLaw l := h.contact.braid h.speaks

variable {i : Option Nat.Primes} (e : (B.compact i).Eval)
  {H A C U : Profile F.G} {w : ℝ}

private lemma cover {S : Set (TimeGroup F.G × ℝ)} (r : IsRoof S) (off : 1 ∉ Prod.fst '' S) :
    ∃ f : ℕ → Profile F.G, StrictCover (fun A => Continuous A) S f ∧
    ∀ᶠ n in atTop, (f n).ContactTest ∧ (f n).fee (B.kernelMeasure F i e) < ∞ := by
  obtain ⟨f,j⟩ := fillsRoofs_continuous r
  refine ⟨f,j,?_⟩
  filter_upwards [j.eventually_tsupport (isOpen_compl_singleton (x := 1))
    (fun _ m hx => off ((mem_singleton_iff.mp hx) ▸ m))] with n p
  have k : (f n).ContactTest := ⟨j.good n, fun b => p b rfl⟩
  exact ⟨k,(f n).integrable_iff_fee.mp
    (h.moment.integrable F i e (h.contact.cone k).integrable)⟩

omit h [IsCompactLie F.G] in
private lemma away (off : 1 ∉ tsupport U) : 1 ∉ Prod.fst '' U.shadow := by
  rintro ⟨p,m,r⟩; exact off (r ▸ U.fst_shadow m)

lemma integrable (off : 1 ∉ tsupport U) : Integrable U (B.kernelMeasure F i e) := by
  obtain ⟨f,j,k⟩ := h.cover e U.isRoof_shadow (away off)
  obtain ⟨n,_,d⟩ := k.exists
  exact U.integrable_iff_fee.mpr (lt_of_le_of_lt (fee_mono _
    (fun z => (U.le_roof_shadow z).trans (j.le n z))) d)
lemma erosion (a : l.RegularLsc A) (c : l.RegularLsc C) (aw : A.mass < w)
    (off : 1 ∉ tsupport U) (g : C.Covers (grow A.shadow U.shadow)) :
    e.Lower (l.mark w A C) (∫ z, U z ∂B.kernelMeasure F i e) := by
  obtain ⟨f,j,k⟩ := h.cover e U.isRoof_shadow (away off)
  have p := ((ShrinksTo.const _ _).grow j.shrinks A.isRoof_shadow.compact
    U.isRoof_shadow.compact).covers c.lsc g
  obtain ⟨n,⟨test,_⟩,cover⟩ := (k.and p).exists
  refine h.braid.lower e a c aw test cover ?_
  rw [h.moment.depth F i e (h.contact.cone test), ← U.fee_eq (h.integrable e off)]
  exact fee_mono _ (fun z => (U.le_roof_shadow z).trans (j.le n z))

lemma upper_sep [SlopeKit B.R] (ok : l.BraidOK w H A C)
    (sep : Disjoint (tsupport A) (tsupport C)) :
    Integrable (roof (A.upper C)) (B.kernelMeasure F i e) ∧
    e.Done (l.BraidCost w H A C) (∫ z, roof (A.upper C) z ∂B.kernelMeasure F i e) := by
  have r := A.isRoof_upper C
  have off : 1 ∉ Prod.fst '' A.upper C := by
    rintro ⟨q,m,p⟩
    obtain ⟨x,mx,y,my,rfl⟩ := (A.mem_upper C).mp m
    have xy : x.1 = y.1 := inv_mul_eq_one.mp p
    exact disjoint_left.mp sep (A.fst_shadow mx) (xy.symm ▸ C.fst_shadow my)
  obtain ⟨f,j,k⟩ := h.cover e r off
  obtain ⟨n,_,d⟩ := k.exists
  let μ := B.kernelMeasure F i e
  have fin : r.profile.fee μ < ∞ := lt_of_le_of_lt (fee_mono _ (j.le n)) d
  have int := r.profile.integrable_iff_fee.mpr fin
  refine ⟨int, ?_⟩
  have T : Tendsto (fun n => ((f n).fee μ).toReal) atTop
      (𝓝 (∫ z, r.profile z ∂μ)) := by
    have t := (ENNReal.tendsto_toReal fin.ne).comp (j.tendsto_fee n d)
    change Tendsto _ _ (𝓝 (r.profile.fee μ).toReal) at t
    rwa [r.profile.fee_eq int, ENNReal.toReal_ofReal (integral_nonneg r.profile.nonneg)] at t
  refine ge_of_tendsto (ENNReal.tendsto_ofReal
    ((e.continuous_trace_time _).continuousAt.tendsto.comp T)) ?_
  filter_upwards [k] with m hm
  apply h.braid.upper e ok hm.1 (j.covers m)
  rw [h.moment.depth F i e (h.contact.cone hm.1)]
  exact (ENNReal.ofReal_toReal hm.2.ne).ge

lemma window [PrefixKit B.R] (a : l.RegularLsc A) (c : l.RegularLsc C)
    (aw : A.mass < w) (cw : C.mass < w)
    (off : 1 ∉ tsupport U) (g : C.Covers (grow A.shadow U.shadow))
    (r s : ℝ) (st : s - r ≤ (∫ z, U z ∂B.kernelMeasure F i e)) :
    let R := (B.compact i).reduce r s
    e.len ((R.map (l.eval w A)).push (R.map (l.eval w C)).ker).obj = 0 := by
  intro R
  have x := e.lower_mono st (h.erosion e a c aw off g)
  have re : R.RightExact := (B.compact i).reduce_rightExact r s
  have k : R.sub (l.eval w C).ker = (R.map (l.eval w C)).ker :=
    (re (l.eval w C).exact_ker (h.mech.epic ⟨c,cw⟩)).1.range
  rw [← k, ← re.sub_push, h.mech.ker ⟨c,cw⟩, e.len_reduce_sub]
  exact sub_eq_zero.mpr x.symm

end Glass
end OAI.NumberTheory.Langlands.Base
