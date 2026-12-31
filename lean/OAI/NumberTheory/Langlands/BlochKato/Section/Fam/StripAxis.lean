module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI

/-!
# Rigid pure-axis windows

For the small-system argument (D5), trajectories use models beneath
free, truncated along **one** of the axes, with χ=0. The point here
is that without assuming χ=0, the Hilbert residual is nonpositive
on the whole half-quadrant. With χ=0, it vanishes identically there.

Consequently such trajectories are lattice-stable. Moreover when
taking joins, saturation does not change any sufficiently-wide
evaluation (by modularity of predicted lengths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

open Filter Topology

variable {D : DivSys} {F : Fam D} {i : Bool} {d : D} {M N : F.Model}

structure Wall (i : Bool) (d : D) (M : F.Model) : Prop where
  nonneg : 0 ≤ d
  pure : D.deg d (!i) = 0
  lower : F.line (-d) ≤ M
  upper : M ≤ F.free

/-- Rank of an annihilator at widths w. -/
def coSlot (w : Width) (x : F) : ℝ :=
  vol w - (F.ell w x ⊥).toReal

theorem coSlot_nonneg {x} (hx : x ≤ F.free.val) (w) : 0 ≤ coSlot w x := by
  apply sub_nonneg.mpr
  have h := ENNReal.toReal_mono (F.free.small.finite w ⊥).ne
    ((F.ell w).mono_left hx)
  rwa [F.val_free, F.free_rank, ENNReal.toReal_ofReal (vol_nonneg _)] at h

structure Glass (i : Bool) (d : D) (M : F.Model) : Prop extends Wall i d M where
  eq : M.chi = 0

variable [F.Sound] [AxisAPI]

namespace Wall

theorem transverse (h : Wall i d M) : M.charges (!i) = 0 :=
  le_antisymm
    (by simpa only [F.ax.charges_free, Pi.zero_apply] using F.ax.charges_mono h.upper (!i))
    (by simpa [F.ax.charges_line, h.pure] using F.ax.charges_mono h.lower (!i))

theorem resid (h : Wall i d M) {w : Width} (hw : 0 ≤ w) :
    M.resid ⊥ ⊤ w = ↑(-M.charges i * w (!i) - coSlot w M.val) := by
  rw [F.ax.resid_all]
  congr 1
  unfold coSlot
  have pos : ∀ j, 0 ≤ w j := hw
  rw [vol_eq i, max_eq_left (pos i), max_eq_left (pos (!i))]
  have hz := h.transverse
  cases i <;> simp only [quad, polar, Bool.not_false, Bool.not_true] at * <;> rw [hz] <;> ring

theorem resid_nonpos (h : Wall i d M) {w} (hw : D.deg d ≤ w) :
    M.resid ⊥ ⊤ w ≤ 0 := by
  apply (F.ax.resid_anti h.lower (by simp) hw).trans
  rw [h.resid (D.deg_nonneg h.nonneg), h.pure, mul_zero, EReal.coe_nonpos, sub_nonpos]
  exact coSlot_nonneg h.upper _

theorem chi_nonpos (h : Wall i d M) : M.chi ≤ 0 :=
  (F.ax.chi_le h.lower (w := D.deg d) (by simp)).trans (h.resid_nonpos le_rfl)

theorem le_coSlot (h : Wall i d M) {w} (hw : D.deg d ≤ w) :
    -M.charges i * w (!i) ≤ coSlot w M.val := by
  have z := h.resid_nonpos hw
  rwa [h.resid ((D.deg_nonneg h.nonneg).trans hw), EReal.coe_nonpos, sub_nonpos] at z

/-- To show neutrality it suffices to exhibit arbitrarily large slot evaluations
of rank no more than predicted. -/
theorem glass (h : Wall i d M)
    (he : ∃ᶠ w in atTop, coSlot w M.val ≤ -M.charges i * w (!i)) :
    Glass i d M := by
  refine ⟨h, le_antisymm h.chi_nonpos ?_⟩
  by_contra! lt
  have hl := (F.ax.chi_limit M).eventually (gt_mem_nhds lt)
  obtain ⟨w, hw, hw0, hres⟩ :=
    (he.and_eventually ((eventually_ge_atTop 0).and hl)).exists
  change M.resid ⊥ ⊤ w < 0 at hres
  rw [h.resid hw0, EReal.coe_neg', sub_neg] at hres
  exact hres.not_ge hw

omit [F.Sound] [AxisAPI] in
theorem inf (h : Wall i d M) (g : Wall i d N) : Wall i d (M ⊓ N) :=
  ⟨h.nonneg, h.pure, le_inf h.lower g.lower, inf_le_of_left_le h.upper⟩

omit [F.Sound] [AxisAPI] in
theorem sup (h : Wall i d M) (g : Wall i d N) : Wall i d (M ⊔ N) :=
  ⟨h.nonneg, h.pure, le_sup_of_le_left h.lower, sup_le h.upper g.upper⟩

end Wall

namespace Glass

omit [F.Sound] [AxisAPI] in
theorem mono (h : Glass i d M) {e} (he : d ≤ e) (pure : D.deg e (!i) = 0) :
    Glass i e M :=
  ⟨⟨h.nonneg.trans he, pure, (F.line_mono (neg_le_neg he)).trans h.lower, h.upper⟩, h.eq⟩

theorem coSlot_eq (h : Glass i d M) {w} (hw : D.deg d ≤ w) :
    coSlot w M.val = -M.charges i * w (!i) := by
  have z := F.ax.chi_le h.lower (w := w) (by simpa using hw)
  apply le_antisymm _ (h.toWall.le_coSlot hw)
  rwa [h.eq, h.toWall.resid ((D.deg_nonneg h.nonneg).trans hw), EReal.coe_nonneg,
    sub_nonneg] at z

private theorem both (h : Glass i d M) (g : Glass i d N) :
    Glass i d (M ⊓ N) ∧ Glass i d (M ⊔ N) := by
  have h1 := h.toWall.inf g.toWall
  have h2 := h.toWall.sup g.toWall
  have z := F.ax.chi_super M N
  rw [h.eq, g.eq, add_zero] at z
  refine ⟨⟨h1, le_antisymm h1.chi_nonpos (z.trans ?_)⟩,
    ⟨h2, le_antisymm h2.chi_nonpos (z.trans ?_)⟩⟩
  · exact add_le_of_nonpos_left h2.chi_nonpos
  · exact add_le_of_nonpos_right h1.chi_nonpos

theorem inf (h : Glass i d M) (g : Glass i d N) : Glass i d (M ⊓ N) := (both h g).1

theorem sup (h : Glass i d M) (g : Glass i d N) : Glass i d (M ⊔ N) := (both h g).2

end Glass

omit [AxisAPI] in
/-- Generic rank from an eventually affine slot cost in the i direction. -/
theorem rk_gen_affine [BasicAPI] {x} (hx : x ≤ F.free.val) {r c : ℝ}
    (he : ∃ᶠ a in atTop, ∃ᶠ b in atTop, coSlot (wp i a b) x = (a * r + c) * b) :
    rk (F.gen x) = 1 - r := by
  have sm := F.free.small.mono hx
  have lim := F.basic.tendsto_gen i sm ⊥
  have gb : F.gen ⊥ = ⊥ := F.basic.gen_bot_iff.mpr rfl
  simp [gb, gap_eq, rk_bot] at lim
  have rhs : Tendsto (fun a => (1 - r) - c / a) atTop (𝓝 (1 - r)) := by
    simpa using tendsto_const_nhds (x := (1-r)) |>.sub
      (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id)
  apply tendsto_nhds_unique_of_frequently_eq lim rhs
  refine (he.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro a ⟨ha, pos⟩
  have band : (F.band i a x ⊥).toReal = a - (a*r + c) := by
    apply tendsto_nhds_unique_of_frequently_eq (F.basic.tendsto_band i a sm ⊥)
      tendsto_const_nhds
    refine (ha.and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro b ⟨hb, pos'⟩
    apply (div_eq_iff pos'.ne').mpr
    rw [coSlot, vol_wp, max_eq_left pos.le, max_eq_left pos'.le, sub_eq_iff_eq_add] at hb
    rw [sub_mul, hb]
    abel
  rw [band]
  field_simp
  ring

end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato
