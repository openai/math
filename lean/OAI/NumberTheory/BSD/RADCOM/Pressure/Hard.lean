module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

/-!
# Hard constraints

A hard upper constraint `x ≤ a` can be approximated by adding a
large penalty on gap x a. Similarly hard lower constraint. The
greatest optimizer decreases, resp. least optimizer increases, to
the corresponding hard optimizer.

Unlike the two-endpoint clamping lemma with regular endpoints, here
we allow a nonregular target and require closed law. No compactness
assumption: limits by rank completeness and monotonicity.

See also usc of hard-constrained pressure as function of the target
(end of file).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

variable {L ι : Type*} [ValLat L] [Fintype ι]
variable {D : Deg L ℝ} {p : Pens ι L} {a : L}

section Algebra

lemma pObj_push' (D : Deg L ℝ) (p : Pens ι L) (w : ℝ) (a : L) (t : ℝ) (x : L) :
    D.pObj (p.push w a) (t+w) x =
      D.pObj p t x - w * gap a x + w * len a := by
  rw [pObj_push,pObj_add_width,gap,gap,inf_comm a x]
  ring

lemma deg_penalize_push (D : Deg L ℝ) (p : Pens ι L) (w : ℝ) (a x : L) :
    (D.penalize (p.push w a)).deg x = (D.penalize p).deg x - w * gap x a := by
  rw [deg_penalize, deg_penalize, Pens.loss_push]
  abel

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg) {v w : ℝ}
include h hp

lemma sortLe_push (hw : 0 ≤ w) (l : v ≤ w) (a : L) :
    (D.penalize (p.push w a)).SortLe (D.penalize (p.push v a)) 0 := by
  refine SortLe.of_increment (h.penalize (hp.push hw a)) (fun _ => .rfl) ?_
  intro x y _ _ lxy
  simp only [deg_penalize_push]
  linear_combination mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (gap_mono_left lxy a))

lemma sortLe_push' (hv : 0 ≤ v) (l : v ≤ w) (a : L) :
    (D.penalize (p.push v a)).SortLe (D.penalize (p.push w a)) (v-w) := by
  refine SortLe.of_increment (h.penalize (hp.push hv a)) (fun _ => .rfl) ?_
  intro x y _ _ lxy
  have lab : gap y a - gap x a ≤ len y - len x := by
    rw [← gap_of_ge lxy]
    exact sub_le_iff_le_add.mpr (gap_triangle ..)
  simp only [deg_penalize_push]
  linear_combination mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr lab)

lemma sortLe_hard (a : L) (w : ℝ) :
    (((D.restrict (· ≤ a)).penalize p)).SortLe (D.penalize (p.push w a)) 0 where
  inf hx hy := ⟨h.inf hx.1 hy,inf_le_left.trans hx.2⟩
  sup hx hy := h.sup hx.1 hy
  le {x y} hx hy := by
    have e : gap (x ⊔ y) a = gap y a := by
      rw [gap_eq_sup, gap_eq_sup y, sup_comm x, sup_assoc, sup_eq_right.mpr hx.2]
    rw [deg_penalize_push,deg_penalize_push,e]
    change (D.penalize p).deg x + _ + _ ≤ (D.penalize p).deg (x ⊓ y) + _
    linear_combination (h.penalize hp).supermod (x := x) (y := y) hx.1 hy

lemma sortLe_hard' (a : L) (w : ℝ) :
    (D.penalize (p.push w a)).SortLe ((D.restrict (a ≤ ·)).penalize p) w where
  inf hx hy := h.inf hx hy.1
  sup hx hy := ⟨h.sup hx hy.1,hy.2.trans le_sup_right⟩
  le {x y} hx hy := by
    have e : gap (x ⊓ y) a = gap x a - gap x y := by
      rw [gap,gap,gap,inf_assoc,inf_eq_right.mpr hy.2]
      abel
    rw [deg_penalize_push,deg_penalize_push,e]
    change _ + (D.penalize p).deg y + _ ≤ _ + (D.penalize p).deg (x ⊔ y)
    linear_combination (h.penalize hp).supermod (x := x) (y := y) hx hy.1

end Sortable

end Algebra

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible)
include h

lemma hard_le (ne : ∃ x, D.Reg x ∧ x ≤ a) (p : Pens ι L) (t w : ℝ) :
    (D.restrict (· ≤ a)).P p t ≤ D.P (p.push w a) t := by
  rw [h.P_restrict_le_iff ne]
  intro x hx l
  simpa [pObj_push,gap_of_le l] using h.pObj_le_P (p.push w a) t hx

lemma hard_le' (ne : ∃ x, D.Reg x ∧ a ≤ x) (p : Pens ι L) (t w : ℝ) :
    (D.restrict (a ≤ ·)).P p t ≤ D.P (p.push w a) (t+w) - w * len a := by
  rw [h.P_restrict_le_iff ne]
  intro x hx l
  rw [le_sub_iff_add_le]
  simpa [pObj_push',gap_of_le l] using h.pObj_le_P (p.push w a) (t+w) hx

end Feasible

open scoped DistRank
variable [MetricSpace L] [DistRank L]

namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

private lemma limit_constraint {r : L → Prop} (δ : L → ℝ) (δc : Continuous δ)
    (δnn : ∀ x, 0 ≤ δ x) (δr : ∀ x, δ x = 0 → r x)
    {f : ℝ → L} {x : L} (tf : Tendsto f atTop (𝓝 x)) {v : ℝ → ℝ} {t : ℝ}
    (lb : ∀ w, (D.restrict r).P p t ≤ v w)
    (ub : ∀ w, 0 ≤ w → D.Reg (f w) ∧ v w ≤ D.pObj p t (f w) - w * δ (f w)) :
    (D.restrict r).POpt p t x ∧ Tendsto v atTop (𝓝 ((D.restrict r).P p t)) := by
  let c := (D.restrict r).P p t
  have k (a : ℝ) : D.Reg x ∧ c + a * δ x ≤ D.pObj p t x := by
    rw [pObj_eq_score]
    refine (h.penalize hp).usc_score tf tendsto_const_nhds
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (δc.continuousAt.tendsto.comp tf))) ?_
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (0 : ℝ)] with w hw hw0
    obtain ⟨hr, le⟩ := ub w hw0
    refine ⟨hr,?_⟩
    rw [← pObj_eq_score]
    exact (add_le_add (lb w) (mul_le_mul_of_nonneg_right hw (δnn (f w)))).trans
      (le_sub_iff_add_le.mp le)
  have hx := (k 0).1
  have hr : r x := by
    apply δr
    by_contra ne
    have le := (k ((D.pObj p t x - c + 1) / δ x)).2
    rw [div_mul_cancel₀ _ ne] at le
    linarith
  have e : D.pObj p t x = c := le_antisymm (h.pObj_le_P_restrict p t hx hr)
    (by simpa using (k 0).2)
  refine ⟨⟨⟨hx,hr⟩,e⟩, tendsto_order.mpr ⟨fun b hb =>
    Eventually.of_forall fun w => hb.trans_le (lb w), fun b hb => ?_⟩⟩
  have eq (z) : ((D.penalize p).shift t).deg z = D.pObj p t z := by
    simp [Deg.shift,pObj,deg_penalize]; ring
  filter_upwards [tf.eventually (((h.penalize hp).shift t).usc.eventually
    (t := b) (x := x) (fun _ => by rw [eq, e]; exact hb)), eventually_ge_atTop (0 : ℝ)]
    with w hw hw0
  obtain ⟨hfw,le⟩ := ub w hw0
  exact (le.trans (sub_le_self _ (mul_nonneg hw0 (δnn _)))).trans_lt
    (by simpa only [eq] using hw hfw)

variable [IicComplete L]

lemma antitoneOn_PHi_push (a : L) (t : ℝ) :
    AntitoneOn (fun w => D.PHi (p.push w a) t) (Ici 0) := by
  intro v hv w hw l
  unfold PHi
  exact (h.sortLe_push hp hw l a).hi (h.penalize (hp.push hw a))
    (h.penalize (hp.push hv a)) (by linarith)

lemma monotoneOn_PHi_push (a : L) (t : ℝ) :
    MonotoneOn (fun w => D.PHi (p.push w a) (t+w)) (Ici 0) := by
  intro v hv w hw l
  unfold PHi
  exact (h.sortLe_push' hp hv l a).hi (h.penalize (hp.push hv a))
    (h.penalize (hp.push hw a)) (by linarith)

lemma hard_le_PHi (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (D.restrict (· ≤ a)).PHi p t ≤ D.PHi (p.push w a) t := by
  unfold PHi
  exact (h.sortLe_hard hp a w).hi ((h.restrict_le ne).penalize hp)
    (h.penalize (hp.push hw a)) (by linarith)

lemma PHi_le_hard (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    D.PHi (p.push w a) (t+w) ≤ (D.restrict (a ≤ ·)).PHi p t := by
  unfold PHi
  exact (h.sortLe_hard' hp a w).hi (h.penalize (hp.push hw a))
    ((h.restrict_ge ne).penalize hp) (by linarith)

lemma antitoneOn_PLo_push (a : L) (t : ℝ) :
    AntitoneOn (fun w => D.PLo (p.push w a) t) (Ici 0) := by
  intro v hv w hw l
  unfold PLo
  exact (h.sortLe_push hp hw l a).lo (h.penalize (hp.push hw a))
    (h.penalize (hp.push hv a)) (by linarith)

lemma monotoneOn_PLo_push (a : L) (t : ℝ) :
    MonotoneOn (fun w => D.PLo (p.push w a) (t+w)) (Ici 0) := by
  intro v hv w hw l
  unfold PLo
  exact (h.sortLe_push' hp hv l a).lo (h.penalize (hp.push hv a))
    (h.penalize (hp.push hw a)) (by linarith)

lemma hard_le_PLo (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (D.restrict (· ≤ a)).PLo p t ≤ D.PLo (p.push w a) t := by
  unfold PLo
  exact (h.sortLe_hard hp a w).lo ((h.restrict_le ne).penalize hp)
    (h.penalize (hp.push hw a)) (by linarith)

lemma PLo_le_hard (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    D.PLo (p.push w a) (t+w) ≤ (D.restrict (a ≤ ·)).PLo p t := by
  unfold PLo
  exact (h.sortLe_hard' hp a w).lo (h.penalize (hp.push hw a))
    ((h.restrict_ge ne).penalize hp) (by linarith)

section
variable (ne : ∃ x, D.Reg x ∧ x ≤ a)
include ne

private lemma upper (t : ℝ) :
    Tendsto (fun w => D.PHi (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).PHi p t)) ∧
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) := by
  let f w := D.PHi (p.push w a) t
  have mono : Antitone (fun w => f (max 0 w)) := fun _ _ l =>
    h.antitoneOn_PHi_push hp a t (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl l)
  obtain ⟨x,tx⟩ := IicComplete.antitone mono
  have tf : Tendsto f atTop (𝓝 x) :=
    tx.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun w hw => congrArg f (max_eq_right hw))
  obtain ⟨hx,tp⟩ := h.limit_constraint hp (fun y => gap y a) (continuous_id.gap continuous_const)
    (fun y => gap_nonneg y a) (fun _ => gap_eq_zero.mp) tf (h.hard_le ne p t)
    (fun w hw => by
      have k := h.PHi_opt (hp.push hw a) t
      refine ⟨k.reg, ?_⟩
      rw [← pObj_push]
      exact k.eq.ge)
  have e := ((h.restrict_le ne).le_PHi hp hx).antisymm
    (ge_of_tendsto tf ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.hard_le_PHi hp ne t hw))
  exact ⟨e ▸ tf,tp⟩

lemma tendsto_PHi_push (t : ℝ) :
    Tendsto (fun w => D.PHi (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).PHi p t)) :=
  (h.upper hp ne t).1

lemma tendsto_P_push (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) :=
  (h.upper hp ne t).2

end

section
variable (ne : ∃ x, D.Reg x ∧ a ≤ x)
include ne

private lemma lower (t : ℝ) :
    Tendsto (fun w => D.PLo (p.push w a) (t+w)) atTop (𝓝 ((D.restrict (a ≤ ·)).PLo p t)) ∧
    Tendsto (fun w => D.P (p.push w a) (t+w) - w * len a) atTop
      (𝓝 ((D.restrict (a ≤ ·)).P p t)) := by
  let f w := D.PLo (p.push w a) (t+w)
  have mono : Monotone (fun w => f (max 0 w)) := fun _ _ l =>
    h.monotoneOn_PLo_push hp a t (mem_Ici.mpr (le_max_left _ _))
      (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl l)
  have bdd : BddAbove (range fun w => f (max 0 w)) := by
    refine ⟨(D.restrict (a ≤ ·)).PLo p t, ?_⟩
    rintro _ ⟨w,rfl⟩
    exact h.PLo_le_hard hp ne t (le_max_left _ _)
  obtain ⟨x,tx⟩ := IicComplete.monotone mono bdd
  have tf : Tendsto f atTop (𝓝 x) :=
    tx.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun w hw => congrArg f (max_eq_right hw))
  obtain ⟨hx,tp⟩ := h.limit_constraint hp (gap a) (continuous_const.gap continuous_id)
    (gap_nonneg a) (fun _ => gap_eq_zero.mp) tf (h.hard_le' ne p t)
    (fun w hw => by
      have k := h.PLo_opt (hp.push hw a) (t+w)
      refine ⟨k.reg, ?_⟩
      rw [sub_le_iff_le_add, ← pObj_push']
      exact k.eq.ge)
  have e := ((h.restrict_ge ne).PLo_le hp hx).antisymm
    (le_of_tendsto tf ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.PLo_le_hard hp ne t hw))
  exact ⟨e.symm ▸ tf,tp⟩

lemma tendsto_PLo_push (t : ℝ) :
    Tendsto (fun w => D.PLo (p.push w a) (t+w)) atTop (𝓝 ((D.restrict (a ≤ ·)).PLo p t)) :=
  (h.lower hp ne t).1

lemma tendsto_P_push' (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) (t+w) - w * len a) atTop
      (𝓝 ((D.restrict (a ≤ ·)).P p t)) :=
  (h.lower hp ne t).2

end

omit hp

lemma tendsto_P_single (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).H (-t))) := by
  simpa [Pens.push,P_append] using h.tendsto_P_push Pens.empty_nonneg ne t

lemma tendsto_PHi_single (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) :
    Tendsto (fun w => D.PHi (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).hi (-t))) := by
  simpa [Pens.push,PHi,penalize_append] using h.tendsto_PHi_push Pens.empty_nonneg ne t

lemma tendsto_P_single' (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) (t+w) - w * len a) atTop
      (𝓝 ((D.restrict (a ≤ ·)).H (-t))) := by
  simpa [Pens.push,P_append] using h.tendsto_P_push' Pens.empty_nonneg ne t

lemma tendsto_PLo_single (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) :
    Tendsto (fun w => D.PLo (.single w a) (t+w)) atTop (𝓝 ((D.restrict (a ≤ ·)).lo (-t))) := by
  simpa [Pens.push,PLo,penalize_append] using h.tendsto_PLo_push Pens.empty_nonneg ne t

/-! ### Upper semicontinuity -/

variable {α : Type*} [TopologicalSpace α] {f : α → Pens ι L} {g : α → L} {t : α → ℝ}

lemma usc_P_le (ne : ∀ i, ∃ x, D.Reg x ∧ x ≤ g i)
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (· ≤ g i)).P (f i) (t i) := by
  intro i b hb
  obtain ⟨w, hw⟩ := ((h.tendsto_P_push (nn i) (ne i) (t i)).eventually (gt_mem_nhds hb)).exists
  have c : Continuous fun i => D.P ((f i).push w (g i)) (t i) :=
    h.continuous_P' (Pens.continuous_push hf continuous_const hg) ht
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hw)] with j hj
  exact (h.hard_le (ne j) _ _ w).trans_lt hj

lemma usc_P_ge (ne : ∀ i, ∃ x, D.Reg x ∧ g i ≤ x)
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (g i ≤ ·)).P (f i) (t i) := by
  intro i b hb
  obtain ⟨w, hw⟩ := ((h.tendsto_P_push' (nn i) (ne i) (t i)).eventually (gt_mem_nhds hb)).exists
  have c : Continuous fun i => D.P ((f i).push w (g i)) (t i+w) - w * len (g i) :=
    (h.continuous_P' (Pens.continuous_push hf continuous_const hg) (ht.add continuous_const)).sub
      (continuous_const.mul hg.len)
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hw)] with j hj
  exact (h.hard_le' (ne j) _ _ w).trans_lt hj

lemma usc_P_Icc {a b : α → L} (ne : ∀ i, ∃ x, D.Reg x ∧ x ∈ Icc (a i) (b i))
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f)
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (· ∈ Icc (a i) (b i))).P (f i) (t i) := by
  have ne₁ i : ∃ x, D.Reg x ∧ a i ≤ x := (ne i).imp fun _ hx => ⟨hx.1,hx.2.1⟩
  have ne₂ i : ∃ x, (D.restrict (a i ≤ ·)).Reg x ∧ x ≤ b i :=
    (ne i).imp fun _ hx => ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩
  have eq i : D.restrict (· ∈ Icc (a i) (b i)) =
      (D.restrict (a i ≤ ·)).restrict (· ≤ b i) :=
    Deg.ext (fun _ => and_assoc.symm) (fun _ => rfl)
  simp_rw [eq]
  intro i c hc
  have k i := h.restrict_ge (ne₁ i)
  obtain ⟨w,hw,hl⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((k i).tendsto_P_push (nn i) (ne₂ i) (t i)).eventually (gt_mem_nhds hc))).exists
  filter_upwards [h.usc_P_ge ne₁ (fun j => (nn j).push hw (b j))
    (Pens.continuous_push hf continuous_const hb) ha ht i c hl] with j hj
  exact ((k j).hard_le (ne₂ j) _ _ w).trans_lt hj

end ClosedLaw

namespace Good
variable [IicComplete L] (h : D.Good)
include h

lemma tendsto_P_push (hp : p.Nonneg) (a : L) (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) :=
  h.closedLaw.tendsto_P_push hp ⟨_,h.bot,bot_le⟩ t

lemma tendsto_PHi_push (hp : p.Nonneg) (a : L) (t : ℝ) :
    Tendsto (fun w => D.PHi (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).PHi p t)) :=
  h.closedLaw.tendsto_PHi_push hp ⟨_,h.bot,bot_le⟩ t

lemma tendsto_P_single (a : L) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).H (-t))) :=
  h.closedLaw.tendsto_P_single ⟨_,h.bot,bot_le⟩ t

lemma tendsto_PHi_single (a : L) (t : ℝ) :
    Tendsto (fun w => D.PHi (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).hi (-t))) :=
  h.closedLaw.tendsto_PHi_single ⟨_,h.bot,bot_le⟩ t

end Good
end OAI.NumberTheory.BSD.RADCOM.Deg
