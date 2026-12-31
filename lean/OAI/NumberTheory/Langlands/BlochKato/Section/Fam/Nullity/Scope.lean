module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Nullity.Tilt
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import OAI.NumberTheory.Langlands.CutTilt

/-!
# Unary preservation for HN on subintervals

Force optimizer near interval by price penalty. Tilt gives unary optimizer
at every finite penalty. Thus adding free off-axis charge penalty doesn't
decrease that optimum. General penalty theorem `Supermodular.tendsto_penalty`
then yields unary exact attainment on the interval. Vary strike.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

namespace Nullity

open Set _root_.Filter _root_.Topology

variable {D : DivSys} {F : Fam D} {M : F.Model} {i : Bool} {x y : F.Generic}

private def constraintD (i : Bool) (x y : F.Generic) :=
  F.free.axis (!i) + (Degree.cut x + Degree.cut y + Degree.flat (-1))

private def cost (i : Bool) (x y u : F.Generic) : EReal :=
  constraintD i x y u + -↑(rk x)

private lemma cost_super (i : Bool) (x y : F.Generic) : Supermodular (cost i x y) := by
  intro u v
  unfold cost
  rw [add_add_add_comm, add_add_add_comm ((constraintD i x y) (u ⊔ v))]
  exact add_le_add (Degree.supermod ..) le_rfl


private lemma cost_usc (i : Bool) (x y : F.Generic) :
    UpperSemicontinuous (cost i x y) := by
  intro u a h
  have iff (z) : cost i x y z < a ↔ constraintD i x y z < a + ↑(rk x) :=
    EReal.sub_lt_iff (by simp) (by simp)
  exact ((constraintD i x y).upperSemicontinuous u _ ((iff u).mp h)).mono
    (fun z => (iff z).mpr)

private lemma cost_eq (i : Bool) (x y u : F.Generic) :
    cost i x y u = F.free.axis (!i) u - ↑(gap x u + gap u y) := by
  unfold cost constraintD
  rw [Degree.add_apply, Degree.add_apply, Degree.add_apply, Degree.flat_apply,
    Degree.cut_apply, Degree.cut_apply, add_assoc (F.free.axis _ u), ← EReal.coe_neg,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  unfold gap
  rw [inf_comm u x]
  ring

variable [F.Sound] [AxisAPI]

private lemma cost_le (i : Bool) (x y u : F.Generic) :
    cost i x y u ≤ 0 := by
  rw [cost_eq]
  exact EReal.sub_nonpos.mpr (((F.neutral _).1 u).trans
    (EReal.coe_nonneg.mpr (add_nonneg (gap_nonneg ..) (gap_nonneg ..))))

private lemma cost_zero {u : F.Generic} :
    cost i x y u = 0 ↔ F.Thin i u ∧ u ∈ Icc x y := by
  rw [cost_eq]
  constructor
  · intro h
    have e : (↑(gap x u + gap u y) : EReal) ≤ F.free.axis (!i) u := by
      apply (EReal.sub_nonneg ..).mp h.ge <;> simp
    have l := (F.neutral (!i)).1 u
    have r := add_nonneg (gap_nonneg x u) (gap_nonneg u y)
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (gap_nonneg ..) (gap_nonneg ..)).mp
      ((EReal.coe_nonpos.mp (e.trans l)).antisymm r)
    exact ⟨l.antisymm ((EReal.coe_nonneg.mpr r).trans e), gap_eq_zero.mp a, gap_eq_zero.mp b⟩
  · rintro ⟨k,l,u⟩
    rw [k,gap_eq_zero.mpr l,gap_eq_zero.mpr u]
    simp

variable [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private lemma exists_opt (hm : M.Clean i) (h : x ≤ y)
    (hx : F.Thin i x) (hy : F.Thin i y) (t : ℝ) :
    let B := (M.axis i).net t
    ∃ u, F.Thin i u ∧ u ∈ Icc x y ∧ ∀ v ∈ Icc x y, B v ≤ B u := by
  intro B
  have e : B = ((M.axis i) + Degree.flat (-t)).toFun := Degree.net_eq ..
  have s : Supermodular B := by rw [e]; exact Degree.supermod _
  have b : ∃ C : ℝ, ∀ z, B z ≤ C := by rw [e]; exact Degree.bounded _
  have c : UpperSemicontinuous B := by rw [e]; exact Degree.upperSemicontinuous _
  obtain ⟨u,⟨k,d⟩,_⟩ := (s.constrained_opt c b (cost_super i x y) (cost_usc i x y)
    (cost_le i x y) ⟨x,cost_zero.mpr ⟨hx,le_rfl,h⟩⟩).1
  refine ⟨u,(cost_zero.mp k).1,(cost_zero.mp k).2,fun v hv => ?_⟩
  rw [d]
  apply ge_of_tendsto (s.tendsto_penalty c b (cost_super i x y) (cost_usc i x y) (cost_le i x y))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
  obtain ⟨p,l,_,o⟩ := bid_won hm h hx hy t hn
  refine le_iSup_of_le p ?_
  have le := o v
  rw [bid,gap_eq_zero.mpr hv.1,gap_eq_zero.mpr hv.2,add_zero,mul_zero,EReal.coe_zero,
    sub_zero] at le
  rw [cost_eq,l, zero_sub, mul_neg, ← EReal.coe_mul]
  exact le

lemma slice_hn (hm : M.Clean i) (h : x ≤ y)
    (hx : F.Thin i x) (hy : F.Thin i y) (fx : M.axis i x ≠ ⊥) (fy : M.axis i y ≠ ⊥) (t) :
    F.Thin i (((M.axis i).slice' h).hn.ge t).val := by
  let E := (M.axis i).slice' h
  have hv (s) : ∃ v : RankIcc h, F.Thin i v.val ∧ E.IsOpt s v := by
    obtain ⟨v,th,k,l⟩ := exists_opt hm h hx hy s
    refine ⟨⟨v,k.1,k.2⟩,th,(E.isOpt_iff_forall_le ..).mpr fun u => ?_⟩
    rw [show E = _ from (M.axis i).slice'_eq h fx fy, Degree.net_slice, Degree.net_slice]
    exact EReal.sub_le_sub (l u.val ⟨u.lower,u.upper⟩) le_rfl
  choose v th opt using hv
  let L := (fun z => (v z).val) '' Iio t
  let p := E.hn.ge t
  have lp : p.val ≤ sInf L := by
    refine le_sInf ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (opt z).anti (E.opt_hn_ge _) hz
  obtain ⟨s,hs⟩ := exists_lt t
  let b : RankIcc h := ⟨sInf L, p.lower.trans lp,
    (sInf_le (show (v s).val ∈ L from ⟨_,hs,rfl⟩)).trans (v s).upper⟩
  have rb : b ≤ p := by
    refine (E.hn.ge_eq t).ge.trans' ?_
    refine le_iInf₂ fun z hz => le_trans ?_ (opt z).le_hn_ge
    exact sInf_le (show (v z).val ∈ L from ⟨_,hz,rfl⟩)
  change F.Thin i p.val
  rw [lp.antisymm rb]
  apply thin_inf
  rintro _ ⟨z,hz,rfl⟩
  exact th _

end Nullity

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
