module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Spectral
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Centered

/-!
# Splice on a regular prefix

If M ≤ N are models, their splice along X is the specialization
`M.spec N X`. It enlarges M by exactly the extra charges seen on X,
and gains at least the χ difference on X. Applied along the centered
orbit, this shows admissibility of the splice.

For finite-χ results, no transverse structure on divisors is needed.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

open Transverse

section Generic
variable {D : DivSys} {F : Fam D} {M N : F.Model} {x : F.Generic}
open scoped ENNReal

theorem spec_prefix (h : M ≤ N) (x : F.Generic) :
    (M.spec N x).val ⊓ F.rep x = N.val ⊓ F.rep x :=
  le_antisymm (inf_le_inf ((le_def ..).mp (spec_le h)) le_rfl)
    (le_inf inf_rep_le_spec inf_le_right)

theorem spec_suffix (M N : F.Model) (x y : F.Generic) :
    (M.spec N x).sect x y = M.sect x y := by
  rw [sect, val_spec, F.bd.closure_sup_closure_left, sup_assoc, sup_eq_right.mpr (inf_le_right (a := N.val))]
  rfl

variable [F.Sound] [AxisAPI] [RRAPI] (h : M ≤ N) (hx : F.Regular x)
include h hx

theorem charges_spec :
    (M.spec N x).charges = (N.chargesOn ⊥ x - M.chargesOn ⊥ x) + M.charges := by
  funext i
  have e : F.beta i (M.spec N x).val M.val = F.beta i (N.val ⊓ F.rep x) M.val := by
    rw [val_spec, (F.beta i).congr_left (F.beta_bd ..) ((F.beta i).zero (F.le_bd _)),
      sup_comm, (F.beta i).sup]
  have hg := F.rr.regular_good hx
  simp only [Pi.add_apply, Pi.sub_apply, chargesOn, F.ax.charge_bot, EReal.toReal_zero,
    sub_zero]
  rw [← sub_eq_iff_eq_add, F.ax.charges_sub (M.le_spec ..), e]
  have inc := F.ax.charge_change h i hg.1
  rw [← F.ax.good_charge M i hg] at inc
  rw [← F.ax.good_charge N i hg] at inc
  have e' : ((F.beta i (N.val ⊓ F.rep x) M.val : ℝ≥0∞) : EReal) =
      ↑((N.charge i x).toReal - (M.charge i x).toReal) := by
    rw [EReal.coe_sub, inc, EReal.add_sub_cancel_left]
  simpa [-EReal.coe_sub] using (congrArg EReal.toReal e')

variable (hm : M.FiniteChi) (hn : N.FiniteChi)
include hm hn

theorem stamp_splice :
    Stamp (M.val ⊔ (N.val ⊓ F.rep x)) ⊥ 1 (M.spec N x).charges
      (M.chi.toReal + ((N.chiOn ⊥ x).toReal - (M.chiOn ⊥ x).toReal)) := by
  have s := stamp_change hm hn h (F.rr.regular_bot.cell hx bot_le)
  rw [F.ax.sect_bot, F.ax.sect_bot,
    show M.val ⊓ F.rep x = (N.val ⊓ F.rep x) ⊓ M.val by
      rw [inf_right_comm, inf_eq_right.mpr ((le_def ..).mp h)]] at s
  rw [sup_comm, charges_spec h hx, add_comm M.chi.toReal]
  simpa only [zero_add] using s.of_inf.join (stamp_all hm) bot_le

/-- χ gain. -/
theorem le_chi_spec :
    ↑(M.chi.toReal + ((N.chiOn ⊥ x).toReal - (M.chiOn ⊥ x).toReal) : ℝ) ≤ (M.spec N x).chi :=
  (stamp_splice h hx hm hn).le_chi (fun w => (F.ell w).mono_left (F.le_bd _))

theorem finite_spec : (M.spec N x).FiniteChi :=
  ((EReal.bot_lt_coe _).trans_le (le_chi_spec h hx hm hn)).ne'

theorem gain_spec :
    (N.chiOn ⊥ x).toReal - (M.chiOn ⊥ x).toReal ≤ (M.spec N x).chi.toReal - M.chi.toReal := by
  rw [le_sub_iff_add_le', ← EReal.coe_le_coe_iff,
    EReal.coe_toReal (F.ax.chi_ne_top _) (finite_spec h hx hm hn)]
  exact le_chi_spec h hx hm hn

theorem stamp_spec_loss :
    Stamp (M.spec N x).val (M.val ⊔ (N.val ⊓ F.rep x)) 0 0
      ((M.spec N x).chi.toReal -
        (M.chi.toReal + ((N.chiOn ⊥ x).toReal - (M.chiOn ⊥ x).toReal))) := by
  simpa only [sub_self] using (stamp_all (finite_spec h hx hm hn)).drop
    (stamp_splice h hx hm hn) (F.le_bd _) bot_le

end Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [AxisAPI] [RRAPI] [OrdinaryAPI]
  {M N : F.Model}

/-- Splice preserves admissibility. -/
theorem Admissible.spec (hm : M.Admissible) (hn : N.Admissible)
    (h : M ≤ N) {x} (hx : F.Regular x) : (M.spec N x).Admissible := by
  intro r
  have hc := F.rr.regular_bot.cell hx bot_le
  obtain ⟨l, hl⟩ := hm r
  obtain ⟨l', hl'⟩ := hn.lower hc r
  obtain ⟨u, hu⟩ := M.bound_center hc
  refine ⟨l + (l' - u), fun d hd ho => ?_⟩
  have hf := hm.finite_center hd
  rw [F.ord.spec_twist]
  refine le_trans ?_ (le_chi_spec ((twist d).monotone h) hx hf (hn.finite_center hd))
  rw [EReal.coe_le_coe_iff]
  refine add_le_add ?_ (sub_le_sub (hl' d hd ho) (hu d hd hf))
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (F.ax.chi_ne_top _) hf]
  exact hl d hd ho

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
