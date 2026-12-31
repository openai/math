module

public import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint
public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.ExternalFrame
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Clear

/-!
# Euler term in a finite frame

It is the sum of local Euler terms (bottom to frame cell) even
for assembly by direct mixing. Also record saturation criterion
for exactness up to vanishing defect on quotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Fam Filter Topology

namespace Fam

variable {D : DivSys} {F : Fam D}

lemma diag_growing : Tendsto (fun a : ℝ => fun _ : Bool => a) atTop (growing 1) := by
  apply tendsto_inf.mpr
  constructor
  · refine tendsto_atTop.2 fun w => (eventually_ge_atTop (max (w false) (w true))).mono fun a h => ?_
    simpa [Pi.le_def] using h
  · simp [tendsto_principal]

namespace Model

variable [RRAPI] [F.Sound] {M : F.Model} {x y : F.Generic}

lemma diag_resid (hm : M.FiniteChi) (h : F.Cell x y) :
    Tendsto (fun a => (M.hilb x y (fun _ => a)).toReal - M.poly x y (fun _ => a))
      atTop (𝓝 (M.chiOn x y).toReal) := by
  apply EReal.tendsto_coe.mp
  rw [EReal.coe_toReal (F.rr.chiOn_ne_top M h) (F.rr.chiOn_finite hm h)]
  refine ((F.rr.resid_limit M h 1).comp diag_growing).congr fun a => ?_
  rw [EReal.coe_sub,EReal.coe_ennreal_toReal (F.rr.hilb_finite M h _).ne]
  rfl

omit [RRAPI] [F.Sound] in
lemma poly_add (M : F.Model) (x y z w) :
    M.poly x y w + M.poly y z w = M.poly x z w := by
  simp only [poly, chargesOn, polar]
  ring

variable [AxisAPI]

/-- Equality in Euler subadditivity at a cut implies clearness of the quotient. -/
lemma clear_quot (hm : M.FiniteChi) (hx : F.Regular x)
    (h : (M.chiOn ⊥ x).toReal + (M.chiOn x ⊤).toReal = M.chi.toReal) :
    F.Clear (M.val ⊔ F.rep x) := by
  let lo := F.rr.regular_bot.cell hx bot_le
  let hi := hx.cell F.rr.regular_top le_top
  have l := ((diag_resid hm lo).add (diag_resid hm hi)).sub (diag_resid hm (lo.trans hi))
  rw [h,chi,sub_self] at l
  have z := ENNReal.continuous_ofReal.continuousAt.tendsto.comp l
  rw [ENNReal.ofReal_zero] at z
  refine z.congr fun a => ?_
  let w : Width := fun _ => a
  have hf := ENNReal.add_ne_top.mpr ⟨(F.rr.hilb_finite M lo w).ne, (F.rr.hilb_finite M hi w).ne⟩
  rw [← M.hilb_exact lo.le hi.le] at hf
  obtain ⟨hf,hg⟩ := ENNReal.add_ne_top.mp hf
  dsimp only [Function.comp_apply]
  rw [sub_add_sub_comm, poly_add, sub_sub_sub_cancel_right]
  rw [← ENNReal.toReal_add (F.rr.hilb_finite M lo w).ne (F.rr.hilb_finite M hi w).ne,
    ← M.hilb_exact lo.le hi.le, ENNReal.toReal_add hf hg, add_sub_cancel_left,
    ENNReal.ofReal_toReal hg, F.ax.sect_all, sect_top]

variable [BasicAPI]

lemma cell_charge_limit (M : F.Model) (i) (hx : F.Regular x) :
    Tendsto (fun a => (F.band i a (M.val ⊓ F.rep x) ⊥).toReal - rk x * a)
      atTop (𝓝 (M.charge i x).toReal) := by
  have g := F.rr.regular_good hx
  apply EReal.tendsto_coe.mp
  rw [F.ax.good_charge M i g]
  refine (F.ax.charge_limit M i g.1).congr fun a => ?_
  rw [EReal.coe_sub,EReal.coe_ennreal_toReal
    (F.basic.band_finite i a (M.small.mono inf_le_left) ⊥).ne]

end Model
end Fam

namespace Framer

variable {D : DivSys} {F : Fam D} {ι : Type} [Fintype ι]
variable [F.Sound] [BasicAPI]
variable (A : Framer F ι) (M : ι → F.Model)

lemma size_mix (g : Gap F) :
    g (A.mix M).val ⊥ = ∑ i, g ((M i).val ⊓ F.rep (A.generic.cell i)) ⊥ := by
  simp_rw [CellFrame.cell, rep_generic]
  exact g.size_blend _ _

lemma frame_rk_sum : ∑ i, rk (A.generic.cell i) = 1 := by
  suffices ∀ s : Finset ι, ∑ i ∈ s, rk (A.generic.cell i) = rk (s.sup A.generic.cell) by
    rw [this, A.generic.full, F.basic.rk_top]
  classical
  intro s; induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, ih, ← rk_sup_add_rk_inf]
    simp [(A.generic.indep Finset.univ (Finset.subset_univ s) (Finset.mem_univ i) hi).eq_bot]

variable [AxisAPI] [RRAPI] (h : ∀ i, F.Regular (A.generic.cell i))
include h

lemma charges_mix (j) :
    (A.mix M).charges j = ∑ i, ((M i).charge j (A.generic.cell i)).toReal := by
  apply tendsto_nhds_unique ((A.mix M).charge_total_limit j)
  refine (tendsto_finsetSum _ (fun i _ => (M i).cell_charge_limit j (h i))).congr fun a => ?_
  rw [A.size_mix, ENNReal.toReal_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul,A.frame_rk_sum,one_mul]
  exact fun i _ => (F.basic.band_finite j a ((M i).small.mono inf_le_left) _).ne

lemma remainder_mix (w) :
    (A.mix M).remainder w = ∑ i, (((M i).hilb ⊥ (A.generic.cell i) w).toReal -
      (M i).poly ⊥ (A.generic.cell i) w) := by
  simp only [Model.remainder, Model.poly, polar, A.charges_mix M h, Model.chargesOn,
    F.ax.charge_bot, EReal.toReal_zero, show rk (⊥ : F.Generic) = 0 by simp, sub_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul,A.frame_rk_sum,one_mul]
  simp_rw [Model.hilb, F.ax.sect_bot, F.basic.rep_bot]
  rw [Model.volume,A.size_mix,ENNReal.toReal_sum]
  exact fun i _ => (((M i).small.mono inf_le_left).finite ..).ne

variable (hM : ∀ i, (M i).FiniteChi)
include hM

lemma chi_mix :
    (A.mix M).chi = ↑(∑ i, ((M i).chiOn ⊥ (A.generic.cell i)).toReal) := by
  have d := diag_growing.mono_right (show growing 1 ≤ atTop from inf_le_left)
  apply tendsto_nhds_unique ((A.mix M).tendsto_remainder.comp d)
  exact EReal.tendsto_coe.mpr
    ((tendsto_finsetSum _ (fun i _ => Model.diag_resid (hM i)
      (F.rr.regular_bot.cell (h i) bot_le))).congr (fun a => (A.remainder_mix M h _).symm))

lemma finite_mix : (A.mix M).FiniteChi := by
  simp [Model.FiniteChi,A.chi_mix M h hM]

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
