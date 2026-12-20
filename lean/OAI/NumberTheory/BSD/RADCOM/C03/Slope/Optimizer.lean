module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Further optimizer properties

* Tail limits
* Comparative sorting and increments
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology DistRank

variable {L : Type*} [ValLat L] {D E : Deg L ℝ}
variable {x y : L} {s t : ℝ}

section Cone
variable [PseudoMetricSpace L] [DistRank L]

lemma Feasible.exists_cone_of_loc (h : D.Feasible) {c : ℝ}
    (loc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y ≤ c) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ c + K * d1 y x := by
  obtain ⟨b, hb⟩ := h.bdd
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp loc
  let K := max 0 ((b-c)/r)
  have hk : 0 ≤ K := le_max_left ..
  refine ⟨K, fun y hy ↦ ?_⟩
  rw [← DistRank.eq]
  rcases lt_or_ge (dist y x) r with hl | hl
  · exact (hnear hl hy).trans (le_add_of_nonneg_right (mul_nonneg hk dist_nonneg))
  · have hc : b-c ≤ K*r := (div_le_iff₀ hr).mp (le_max_right ..)
    exact (hb hy).trans (sub_le_iff_le_add'.mp
      (hc.trans (mul_le_mul_of_nonneg_left hl hk)))

lemma RelativeLaw.exists_cone (h : D.RelativeLaw) (hx : D.Reg x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ D.deg x + ε + K * d1 y x := by
  apply h.exists_cone_of_loc
  have loc := h.usc x hx _ (lt_add_of_pos_right _ hε)
  exact (eventually_nhdsWithin_iff.mp loc).mono fun _ h hy ↦ (h hy).le

end Cone

variable [OrderBot L] [LenZero L]

section Tail

variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.H_tail_atTop (h : D.RelativeLaw) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) :
    Tendsto (fun t ↦ D.H t - D.score t x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl ↦ Eventually.of_forall fun t ↦
    hl.trans_le (sub_nonneg.mpr (h.score_le_H t hx)), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.exists_cone hx (half_pos hε)
  filter_upwards [eventually_ge_atTop K] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr (h.H_le_iff.mpr fun y hy ↦ ?_)) (half_lt_self hε)
  rw [score, score]
  specialize hK y hy
  rw [d1_of_ge (lo hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono (lo hy)))

lemma RelativeLaw.H_tail_atBot (h : D.RelativeLaw) (hx : D.Reg x)
    (hi : ∀ ⦃y⦄, D.Reg y → y ≤ x) :
    Tendsto (fun t ↦ D.H t - D.score t x) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl ↦ Eventually.of_forall fun t ↦
    hl.trans_le (sub_nonneg.mpr (h.score_le_H t hx)), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.exists_cone hx (half_pos hε)
  filter_upwards [eventually_le_atBot (-K)] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr (h.H_le_iff.mpr fun y hy ↦ ?_)) (half_lt_self hε)
  rw [score, score]
  specialize hK y hy
  rw [d1_of_le (hi hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono (hi hy)))

lemma Good.H_tail (h : D.Good) : Tendsto D.H atTop (𝓝 0) := by
  simpa [score, h.deg_bot, LenZero.len_bot] using h.relativeLaw.H_tail_atTop h.bot (fun _ _ ↦ bot_le)

lemma FullOn.H_tail' (h : D.FullOn x) :
    Tendsto (fun t ↦ D.H t - D.score t x) atBot (𝓝 0) :=
  h.relativeLaw.H_tail_atBot h.top (fun _ ↦ h.le)

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma RelativeLaw.opt_atTop (h : D.RelativeLaw) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) (tz : Tendsto z l atTop)
    (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 x) := by
  have tu : Tendsto (fun i ↦ z i - 1) l atTop := tendsto_atTop_add_const_right _ _ tz
  rw [DistRank.tendsto_iff]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ d1_nonneg ..) _
    ((h.H_tail_atTop hx lo).comp tu)
  filter_upwards [hp] with i hi
  rw [d1_of_ge (lo hi.1), Function.comp_apply]
  have k := h.score_le_H (z i) hx
  rw [score] at k ⊢
  linear_combination k + h.tangent_of_opt hi (z i - 1)

lemma RelativeLaw.opt_atBot (h : D.RelativeLaw) (hx : D.Reg x)
    (up : ∀ ⦃y⦄, D.Reg y → y ≤ x) (tz : Tendsto z l atBot)
    (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 x) := by
  have tu : Tendsto (fun i ↦ z i + 1) l atBot := tendsto_atBot_add_const_right _ _ tz
  rw [DistRank.tendsto_iff]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ d1_nonneg ..) _
    ((h.H_tail_atBot hx up).comp tu)
  filter_upwards [hp] with i hi
  rw [d1_of_le (up hi.1), Function.comp_apply]
  have k := h.score_le_H (z i) hx
  rw [score] at k ⊢
  linear_combination k + h.tangent_of_opt hi (z i + 1)

end Tail

section
variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma Good.tendsto_hi (h : D.Good) : Tendsto D.hi atTop (𝓝 ⊥) :=
  h.relativeLaw.opt_atTop h.bot (fun _ _ ↦ bot_le) tendsto_id (Eventually.of_forall h.hi_opt)

lemma Good.tendsto_lo (h : D.Good) : Tendsto D.lo atTop (𝓝 ⊥) :=
  h.relativeLaw.opt_atTop h.bot (fun _ _ ↦ bot_le) tendsto_id (Eventually.of_forall h.lo_opt)

lemma FullOn.tendsto_hi' (h : D.FullOn x) : Tendsto D.hi atBot (𝓝 x) :=
  h.relativeLaw.opt_atBot h.top (fun _ ↦ h.le) tendsto_id (Eventually.of_forall h.hi_opt)

lemma FullOn.tendsto_lo' (h : D.FullOn x) : Tendsto D.lo atBot (𝓝 x) :=
  h.relativeLaw.opt_atBot h.top (fun _ ↦ h.le) tendsto_id (Eventually.of_forall h.lo_opt)

end

/-- Comparative sorting. The second problem prefers larger cuts, even after
increasing its strike by `b`. The regular domains may differ. -/
structure SortLe (D E : Deg L ℝ) (b : ℝ) : Prop where
  inf {x y : L} : D.Reg x → E.Reg y → D.Reg (x ⊓ y)
  sup {x y : L} : D.Reg x → E.Reg y → E.Reg (x ⊔ y)
  le {x y : L} : D.Reg x → E.Reg y →
    D.deg x + E.deg y + b * gap x y ≤ D.deg (x ⊓ y) + E.deg (x ⊔ y)

variable {b l u : ℝ}

namespace SortLe

section
omit [OrderBot L] [LenZero L]

lemma refl (h : D.Sortable) : D.SortLe D 0 where
  inf := h.inf
  sup := h.sup
  le hx hy := by simpa using h.supermod hx hy

lemma of_increment (hd : D.Sortable) (e : ∀ x, D.Reg x ↔ E.Reg x)
    (inc : ∀ ⦃x y⦄, D.Reg x → D.Reg y → x ≤ y →
      b * (len y - len x) ≤ E.deg y - D.deg y - (E.deg x - D.deg x)) :
    D.SortLe E b where
  inf hx hy := hd.inf hx ((e _).mpr hy)
  sup hx hy := (e _).mp (hd.sup hx ((e _).mpr hy))
  le {x y} hx hy := by
    rw [← e y] at hy
    rw [gap_eq_sup]
    linear_combination hd.supermod hx hy + inc hy (hd.sup hx hy) le_sup_right

variable (h : D.SortLe E b)
include h

lemma mono {a : ℝ} (hab : a ≤ b) : D.SortLe E a where
  inf := h.inf
  sup := h.sup
  le hx hy := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hab (gap_nonneg ..))).trans (h.le hx hy)

lemma restrict {p q : L → Prop}
    (inf : ∀ x y, p x → q y → p (x ⊓ y))
    (sup : ∀ x y, p x → q y → q (x ⊔ y)) :
    (D.restrict p).SortLe (E.restrict q) b where
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  le hx hy := h.le hx.1 hy.1

lemma restrict_le {a c : L} (le : a ≤ c) :
    (D.restrict (· ≤ a)).SortLe (E.restrict (· ≤ c)) b :=
  h.restrict (fun _ _ hx _ ↦ inf_le_left.trans hx) (fun _ _ hx hy ↦ sup_le (hx.trans le) hy)

lemma restrict_ge {a c : L} (le : a ≤ c) :
    (D.restrict (a ≤ ·)).SortLe (E.restrict (c ≤ ·)) b :=
  h.restrict (fun _ _ hx hy ↦ le_inf hx (le.trans hy)) (fun _ _ _ hy ↦ hy.trans le_sup_right)

lemma restrict_Icc {a c a' c' : L} (ha : a ≤ a') (hc : c ≤ c') :
    (D.restrict (· ∈ Icc a c)).SortLe (E.restrict (· ∈ Icc a' c')) b :=
  h.restrict (fun _ _ hx hy ↦ ⟨le_inf hx.1 (ha.trans hy.1), inf_le_left.trans hx.2⟩)
    (fun _ _ hx hy ↦ ⟨hy.1.trans le_sup_right, sup_le (hx.2.trans hc) hy.2⟩)

lemma sort (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    D.score s x + E.score t y + (s+b-t) * gap x y ≤
      D.score s (x ⊓ y) + E.score t (x ⊔ y) := by
  unfold score
  have hg : gap x y = len x - len (x ⊓ y) := rfl
  linear_combination h.le hx hy + s * hg
    - t * gap_eq_sup x y

lemma sort_strikes (hx : D.Reg x) (hy : E.Reg y) (hst : s ≤ t) :
    D.score s x + E.score (t+b) y ≤ D.score t (x ⊓ y) + E.score (s+b) (x ⊔ y) := by
  have hh := mul_nonneg (sub_nonneg.mpr hst)
    (sub_nonneg.mpr (len_mono (show x ⊓ y ≤ y from inf_le_right)))
  unfold score
  linear_combination h.le hx hy + hh + s * len_val x y - b * gap_eq_sup x y

end

section
variable (h : D.SortLe E b) (hd : D.Feasible) (he : E.Feasible)
include h hd he

lemma gap_le (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    (s+b-t) * gap x y ≤ D.H s - D.score s x + (E.H t - E.score t y) := by
  linear_combination h.sort hx hy s t + hd.score_le_H s (h.inf hx hy)
    + he.score_le_H t (h.sup hx hy)

lemma opt (hx : D.Opt s x) (hy : E.Opt t y) (le : t ≤ s+b) :
    D.Opt s (x ⊓ y) ∧ E.Opt t (x ⊔ y) := by
  have hi := h.inf hx.1 hy.1
  have hs := h.sup hx.1 hy.1
  have si := hd.score_le_H s hi
  have ss := he.score_le_H t hs
  have k := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr le) (gap_nonneg x y))).trans (h.sort hx.1 hy.1 s t)
  rw [hx.2, hy.2] at k
  refine ⟨⟨hi, si.antisymm ?_⟩, ⟨hs, ss.antisymm ?_⟩⟩
  · linear_combination k + ss
  · linear_combination k + si

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : E.Opt t y) (lt : t < s+b) : x ≤ y := by
  have k := h.gap_le hd he hx.1 hy.1 s t
  rw [hx.2, hy.2, sub_self, sub_self, zero_add] at k
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right k (sub_pos.mpr lt)).antisymm (gap_nonneg ..))

lemma antitone_sub_H : Antitone (fun t ↦ E.H (t+b) - D.H t) := by
  intro s t hst
  change _ - _ ≤ _ - _
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, he.H_le_iff]
  intro y hy
  rw [le_sub_comm, hd.H_le_iff]
  intro x hx
  linear_combination h.sort_strikes hx hy hst + hd.score_le_H t (h.inf hx hy)
    + he.score_le_H (s+b) (h.sup hx hy)

end

variable [MetricSpace L] [DistRank L] [IicComplete L]
variable (h : D.SortLe E b)
include h

lemma le_hi (hd : D.Feasible) (he : E.ClosedLaw) (hx : D.Opt s x) (le : t ≤ s+b) :
    x ≤ E.hi t :=
  le_sup_left.trans (he.le_hi (h.opt hd he.toFeasible hx (he.hi_opt t) le).2)

lemma lo_le (hd : D.ClosedLaw) (he : E.Feasible) (hy : E.Opt t y) (le : t ≤ s+b) :
    D.lo s ≤ y :=
  (hd.lo_le (h.opt hd.toFeasible he (hd.lo_opt s) hy le).1).trans inf_le_right

lemma hi (hd : D.ClosedLaw) (he : E.ClosedLaw) (le : t ≤ s+b) :
    D.hi s ≤ E.hi t :=
  h.le_hi hd.toFeasible he (hd.hi_opt s) le

lemma lo (hd : D.ClosedLaw) (he : E.ClosedLaw) (le : t ≤ s+b) :
    D.lo s ≤ E.lo t :=
  h.lo_le hd he.toFeasible (he.lo_opt t) le

end SortLe

namespace Increment

lemma symm {M : Type*} [LE M] [Len M] {D E : Deg M ℝ} (h : D.Increment E l u) :
    E.Increment D (-u) (-l) where
  iff x := (h.iff x).symm
  lower hx hy le := by
    linear_combination h.upper ((h.iff _).mpr hx) ((h.iff _).mpr hy) le
  upper hx hy le := by
    linear_combination h.lower ((h.iff _).mpr hx) ((h.iff _).mpr hy) le

variable (h : D.Increment E l u)
include h

omit [OrderBot L] [LenZero L] in
lemma sortLe (hd : D.Sortable) : D.SortLe E l :=
  SortLe.of_increment hd h.iff fun _ _ ↦ h.lower

variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma hi (hd : D.Good) (he : E.Good) (t : ℝ) :
    D.hi t ≤ E.hi (t+l) ∧ E.hi (t+u) ≤ D.hi t :=
  ⟨(h.sortLe hd.sortable).hi hd.closedLaw he.closedLaw le_rfl,
   (h.symm.sortLe he.sortable).hi he.closedLaw hd.closedLaw (by simp)⟩

lemma lo (hd : D.Good) (he : E.Good) (t : ℝ) :
    D.lo t ≤ E.lo (t+l) ∧ E.lo (t+u) ≤ D.lo t :=
  ⟨(h.sortLe hd.sortable).lo hd.closedLaw he.closedLaw le_rfl,
   (h.symm.sortLe he.sortable).lo he.closedLaw hd.closedLaw (by simp)⟩

end Increment

variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma Good.H_zero_iff (h : D.Good) : D.H t = 0 ↔ D.lo t = ⊥ := by
  have hb : D.score t ⊥ = 0 := by simp [score, h.deg_bot, LenZero.len_bot]
  refine ⟨fun he ↦ bot_unique (h.lo_le ⟨h.bot, hb.trans he.symm⟩), fun he ↦ ?_⟩
  rw [← (h.lo_opt t).2, he, hb]

lemma FullOn.H_eq_score_iff (h : D.FullOn x) :
    D.H t = D.score t x ↔ D.hi t = x :=
  ⟨fun he ↦ (h.le (h.hi_reg _)).antisymm (h.le_hi ⟨h.top, he.symm⟩),
    fun he ↦ by rw [← (h.hi_opt t).2, he]⟩

lemma ClosedLaw.le_hi_of_score (h : D.ClosedLaw) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → y ≤ x → D.score t y ≤ D.score t x) : x ≤ D.hi t := by
  have hy := h.hi_opt t
  have s := h.sup hx hy.1
  refine le_sup_left.trans (h.le_hi ⟨s, (h.score_le_H t s).antisymm ?_⟩)
  linear_combination h.score_supermod hx hy.1 t + hu _ (h.inf hx hy.1) inf_le_left - hy.2

lemma ClosedLaw.lo_le_of_score (h : D.ClosedLaw) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → x ≤ y → D.score t y ≤ D.score t x) : D.lo t ≤ x := by
  have hy := h.lo_opt t
  have i := h.inf hx hy.1
  refine (h.lo_le ⟨i, (h.score_le_H t i).antisymm ?_⟩).trans inf_le_left
  linear_combination h.score_supermod hx hy.1 t + hu _ (h.sup hx hy.1) le_sup_left - hy.2

lemma Good.le_hi_of_score (h : D.Good) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → y ≤ x → D.score t y ≤ D.score t x) : x ≤ D.hi t :=
  h.closedLaw.le_hi_of_score hx hu

lemma Good.lo_le_of_score (h : D.Good) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → x ≤ y → D.score t y ≤ D.score t x) : D.lo t ≤ x :=
  h.closedLaw.lo_le_of_score hx hu

end OAI.NumberTheory.BSD.RADCOM.Deg
