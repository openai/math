module

public import OAI.NumberTheory.Langlands.BlochKato.MixedStamp
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine

/-!
# Prefix calculus

The prefix at x, in the family lattice: M intersected with the
generic representative. Also the diamond stamp.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

open Transverse

section
variable {D : DivSys} {F : Fam D} (M : F.Model) {x : F.Generic}

@[expose] def tip (x : F.Generic) : F := M.val ⊓ F.rep x

lemma tip_mono : Monotone M.tip := fun _ _ h => inf_le_inf le_rfl (F.rep_mono h)

lemma tip_le (x) : M.tip x ≤ M.val := inf_le_left

@[simp] lemma tip_top : M.tip ⊤ = M.val := by simp [tip]

lemma tip_inf (x y) : M.tip (x ⊓ y) = M.tip x ⊓ M.tip y := by
  symm; simp only [tip,F.rep_inf]
  rw [inf_inf_inf_comm, inf_idem]

lemma tip_change {M N : F.Model} (h : M ≤ N) (x) : M.tip x ≤ N.tip x :=
  inf_le_inf h le_rfl

variable [F.Sound]

@[simp] lemma tip_bot [BasicAPI] : M.tip ⊥ = ⊥ := by simp [tip,F.basic.rep_bot]

variable [AxisAPI]

lemma sect_tip (x) : M.sect ⊥ x = M.tip x := F.ax.sect_bot M x

lemma charges_all : M.chargesOn ⊥ ⊤ = M.charges := by
  funext i
  simp [chargesOn,F.ax.charge_bot,← F.ax.charge_top]

variable [RRAPI]

lemma charges_tip (hx : F.Regular x) (i) : (M.chargesOn ⊥ x i : EReal) = M.axis i x := by
  simp [chargesOn,F.ax.charge_bot,F.rr.axis_charge M i hx,
    F.ax.good_charge M i (F.rr.regular_good hx)]

variable {M} [BasicAPI]

lemma stamp_tip (hm : M.FiniteChi) (hx : F.Regular x) :
    Stamp (M.tip x) ⊥ (rk x) (M.chargesOn ⊥ x) (M.euler ⊥ x) := by
  simpa only [M.sect_tip,F.basic.rep_bot,rk_bot,sub_zero] using!
    stamp_section hm (F.rr.regular_bot.cell hx bot_le)

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable [F.Sound] [AxisAPI] {x y : F.Generic} {M : F.Model}

lemma Diamond.twist_center (h : M.Diamond x y) {d} (hd : B.D.deg d = 0) :
    (Twists.twist d M).Diamond x y :=
  ⟨h.left,h.right,h.sup,h.inf,fun i => by simp [F.ax.axis_twist,hd,h.axis]⟩

variable [RRAPI]

lemma Diamond.charges (h : M.Diamond x y) :
    M.chargesOn ⊥ (x ⊔ y) + M.chargesOn ⊥ (x ⊓ y) =
      M.chargesOn ⊥ x + M.chargesOn ⊥ y := by
  funext i
  rw [Pi.add_apply,Pi.add_apply,← EReal.coe_eq_coe_iff,EReal.coe_add,EReal.coe_add,
    M.charges_tip h.sup,M.charges_tip h.inf,M.charges_tip h.left,M.charges_tip h.right,h.axis]

lemma stamp_diamond [BasicAPI] (hm : M.FiniteChi) (h : M.Diamond x y) :
    Stamp (M.tip (x ⊔ y)) (M.tip x ⊔ M.tip y) 0 0
      (M.euler ⊥ (x ⊔ y) + M.euler ⊥ (x ⊓ y) - (M.euler ⊥ x + M.euler ⊥ y)) := by
  have k := (stamp_tip hm h.left).drop (stamp_tip hm h.inf)
    (M.tip_mono inf_le_left) bot_le
  rw [M.tip_inf] at k
  refine ((stamp_tip hm h.sup).drop (k.of_inf.join (stamp_tip hm h.right) bot_le)
    (sup_le (M.tip_mono le_sup_left) (M.tip_mono le_sup_right)) bot_le).cast ?_ ?_ (by abel)
  · linarith only [Ranked.rk_sup_add_rk_inf x y]
  · rw [sub_eq_zero, sub_add_eq_add_sub, eq_sub_iff_add_eq]; exact h.charges

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
