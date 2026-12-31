module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.StripAxis
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI

/-!
# Observations of rigid windows

Saturation of a rigid join changes no large-width observations.
For generator strips, saturation replaced even by full specialization;
again no difference whenever we supply the expected strip rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

variable {D : DivSys} {F : Fam D} {w : Width} {x y : F}

theorem coSlot_sub (hy : F.Small y) (h : x ≤ y) :
    coSlot w x - coSlot w y = (F.ell w y x).toReal := by
  have e := (F.ell w).split y (bot_le (a := x))
  rw [inf_eq_right.mpr h] at e
  rw [coSlot, coSlot, e, ENNReal.toReal_add (hy.finite _ _).ne
    ((hy.mono h).finite _ _).ne]
  abel

theorem coSlot_anti (hy : F.Small y) (h : x ≤ y) :
    coSlot w y ≤ coSlot w x := by rw [← sub_nonneg, coSlot_sub hy h]; positivity

theorem coSlot_le_iff (hy : F.Small y) (h : x ≤ y) :
    coSlot w x ≤ coSlot w y ↔ F.ell w y x = 0 := by
  rw [le_iff_eq_or_lt, or_iff_left (coSlot_anti hy h).not_gt, ← sub_eq_zero,
    coSlot_sub hy h, ENNReal.toReal_eq_zero_iff, or_iff_left (hy.finite _ _).ne]

theorem coSlot_free : coSlot w F.free.val = 0 := by
  rw [coSlot, F.val_free, F.free_rank, ENNReal.toReal_ofReal (vol_nonneg _), sub_self]

theorem coSlot_eq_ell (hx : x ≤ F.free.val) : coSlot w x = (F.ell w F.free.val x).toReal := by
  rw [← coSlot_sub F.free.small hx, coSlot_free, sub_zero]

theorem coSlot_modular (hx : F.Small x) (hy : F.Small y) :
    coSlot w (x ⊔ y) + coSlot w (x ⊓ y) = coSlot w x + coSlot w y := by
  have e : coSlot w (x ⊓ y) - coSlot w x = coSlot w y - coSlot w (x ⊔ y) := by
    rw [coSlot_sub hx inf_le_left, coSlot_sub (hx.sup hy) le_sup_right, Gap.sup, Gap.inf]
  linarith

variable [F.Sound] [AxisAPI] {M N : F.Model} {i : Bool} {d : D}

theorem Glass.ell_sup (h : Glass i d M) (g : Glass i d N) (hw : D.deg d ≤ w) :
    F.ell w (M ⊔ N).val (M.val ⊔ N.val) = 0 := by
  apply (coSlot_le_iff (M ⊔ N).small (F.le_bd _)).mp
  have e := coSlot_modular (w := w) M.small N.small
  rw [← Model.val_inf, (h.inf g).coSlot_eq hw, h.coSlot_eq hw, g.coSlot_eq hw] at e
  rw [(h.sup g).coSlot_eq hw]
  have c := congrFun (F.ax.charges_modular M N) i
  simp only [Pi.add_apply] at c
  linear_combination e - (w (!i))*c

/-- Specialization against the free lattice in a negative strip. -/
def negativeStrip (i : Bool) (d : D) (x : F) (t : ℝ) : F.Model :=
  (F.axisScope d F.free i).strip (-t) 0 (F.gen x)

variable [BasicAPI] {t : ℝ}
omit [AxisAPI] in
theorem negativeStrip_eq :
    negativeStrip i d x t = (F.line (-(t • d))).spec F.free (F.gen x) := by
  rw [negativeStrip, axisScope, strip_ordinary, zero_smul, twist_zero, neg_smul]
  unfold free
  rw [F.basic.twist_line, add_zero]

omit [AxisAPI] in
theorem negativeStrip_wall (hd : 0 ≤ d) (pure : D.deg d (!i) = 0) (ht : 0 ≤ t) :
    Wall i (t • d) (negativeStrip i d x t) := by
  rw [negativeStrip_eq]
  have h := smul_nonneg ht hd
  exact ⟨h, by simp [pure], Model.le_spec .., Model.spec_le
    (F.line_mono (neg_nonpos.mpr h))⟩

omit [AxisAPI] in
theorem le_negativeStrip (hx : x ≤ F.free.val) :
    x ⊔ F.scalar (t • d) ≤ (negativeStrip i d x t).val := by
  rw [negativeStrip_eq]
  refine sup_le ((le_inf hx (F.le_rep_gen x)).trans Model.inf_rep_le_spec) ?_
  conv_lhs => rw [← neg_neg (t • d), ← val_line]
  exact Model.le_spec ..

variable [OrdinaryAPI]

omit [BasicAPI] in
theorem negativeStrip_cost (hd : 0 ≤ d) (hp : 0 < D.deg d i) (ht : 0 ≤ t) :
    -(negativeStrip i d x t).charges i = D.deg (t • d) i * (1 - rk (F.gen x)) := by
  have h := (F.valid_axisScope hd F.free hp).height_strip (neg_nonpos.mpr ht)
    (F.actual_gen x)
  change ((negativeStrip i d x t).charges i - F.free.charges i) / _ = _ at h
  rw [F.ax.charges_free, Pi.zero_apply, sub_zero, div_eq_iff hp.ne'] at h
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem negativeStrip_ell (hd : 0 ≤ d) (hp : 0 < D.deg d i)
    (pure : D.deg d (!i) = 0) (hx : x ≤ F.free.val) (ht : 0 ≤ t)
    (hw : D.deg (t • d) ≤ w)
    (he : coSlot w (x ⊔ F.scalar (t • d)) ≤
      D.deg (t • d) i * (1 - rk (F.gen x)) * w (!i)) :
    F.ell w (negativeStrip i d x t).val (x ⊔ F.scalar (t • d)) = 0 := by
  apply (coSlot_le_iff (negativeStrip i d x t).small (le_negativeStrip hx)).mp
  apply le_trans _ ((negativeStrip_wall hd pure ht).le_coSlot hw)
  rwa [negativeStrip_cost hd hp ht]

open Filter

theorem negativeStrip_glass (hd : 0 ≤ d) (hp : 0 < D.deg d i)
    (pure : D.deg d (!i) = 0) (hx : x ≤ F.free.val) (ht : 0 ≤ t)
    (he : ∃ᶠ w in atTop, coSlot w (x ⊔ F.scalar (t • d)) ≤
      D.deg (t • d) i * (1 - rk (F.gen x)) * w (!i)) :
    Glass i (t • d) (negativeStrip i d x t) := by
  apply (negativeStrip_wall hd pure ht).glass
  refine he.mono fun w hw =>
    (coSlot_anti (negativeStrip i d x t).small (le_negativeStrip hx)).trans ?_
  rwa [negativeStrip_cost hd hp ht]

end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato
