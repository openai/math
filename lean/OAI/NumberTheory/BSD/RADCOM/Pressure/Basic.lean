module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

/-!
# Pressure, unconstrained and restricted

Basic properties requiring only a feasible degree (bounded-above degree and domain,
regular point exists). In particular the pressure is finite and continuous. Penalty
weights allowed signed to give the strongest continuity.

Use `D.restrict` for constraints. We repeat key lemmas for good degrees as these are
the most important setting.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology NNReal

variable {L ι : Type*} {D : Deg L ℝ}

lemma Feasible.restrict [LE L] (h : D.Feasible) {r : L → Prop} (ne : ∃ x, D.Reg x ∧ r x) :
    (D.restrict r).Feasible where
  nonempty := ne
  bdd := h.bdd.imp fun _ hc _ hx ↦ hc hx.1
  host := h.host.imp fun _ hu _ hx ↦ hu hx.1

lemma Weak.feasible [Lattice L] [OrderBot L] [TopologicalSpace L] (h : D.Weak) :
    D.Feasible := ⟨⟨_, h.bot⟩, h.bdd, h.host⟩

variable [ValLat L] [OrderBot L] [LenZero L] [Fintype ι]
variable {x u : L} {p q : Pens ι L} {t s c : ℝ}

private lemma gap_le_len (a b : L) : gap a b ≤ len a :=
  sub_le_self _ (LenZero.nonneg _)

lemma P_push_bot (D : Deg L ℝ) (p : Pens ι L) (w t : ℝ) :
    D.P (p.push w ⊥) t = D.P p (t - w) := by
  apply P_congr (fun _ ↦ .rfl)
  intro x _
  rw [pObj_push, gap_of_ge bot_le, LenZero.len_bot]
  simp only [pObj]
  ring

lemma Law.pObj_bot (h : D.Law) (p : Pens ι L) (t : ℝ) :
    D.pObj p t ⊥ = 0 := by simp [pObj, LenZero.len_bot, h.deg_bot]

namespace Feasible
variable (h : D.Feasible)
include h

lemma penalize (p : Pens ι L) : (D.penalize p).Feasible where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    obtain ⟨u, hu⟩ := h.host
    refine ⟨c + (∑ i, |p.w i|) * len u, fun x hx ↦ ?_⟩
    rw [deg_penalize, sub_eq_add_neg]
    exact add_le_add (hc hx) ((neg_le_abs _).trans (p.abs_loss_le x fun _ ↦
      (gap_le_len ..).trans (len_mono (hu hx))))
  host := h.host

lemma pObj_le_P (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    D.pObj p t x ≤ D.P p t := by
  rw [pObj_eq_score]
  exact (h.penalize p).score_le_H _ hx

lemma P_le_iff : D.P p t ≤ c ↔ ∀ x, D.Reg x → D.pObj p t x ≤ c := by
  simp only [P, (h.penalize p).H_le_iff, reg_penalize, pObj_eq_score]

lemma lt_P_iff : c < D.P p t ↔ ∃ x, D.Reg x ∧ c < D.pObj p t x := by
  simp [← not_le, h.P_le_iff]

lemma popt_iff : D.POpt p t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.pObj p t y ≤ D.pObj p t x := by
  simp only [popt_iff_opt, (h.penalize p).opt_iff, reg_penalize, pObj_eq_score]

lemma P_nonneg (h' : D.Law) (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t := by
  simpa only [h'.pObj_bot] using h.pObj_le_P p t h'.bot

lemma monotone_P (p : Pens ι L) : Monotone (D.P p) :=
  fun _ _ hst ↦ (h.penalize p).antitone_H (neg_le_neg hst)

lemma convexOn_P (p : Pens ι L) : ConvexOn ℝ univ (D.P p) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simpa only [P, smul_neg, ← neg_add] using
    (h.penalize p).convexOn_H.2 (mem_univ (-s)) (mem_univ (-t)) ha hb hab

lemma lipschitz_P' (p : Pens ι L) {k : ℝ≥0} (hk : ∀ x, D.Reg x → len x ≤ k) :
    LipschitzWith k (D.P p) := by
  simpa only [mul_one] using! ((h.penalize p).lipschitz_H' hk).comp LipschitzWith.id.neg

lemma lipschitz_P (p : Pens ι L) (hu : ∀ x, D.Reg x → x ≤ u) :
    LipschitzWith (len u).toNNReal (D.P p) :=
  h.lipschitz_P' p fun x hx ↦ (len_mono (hu x hx)).trans (Real.le_coe_toNNReal _)

lemma continuous_P (p : Pens ι L) : Continuous (D.P p) :=
  (h.penalize p).continuous_H.comp continuous_id.neg

section Compare

variable {κ : Type*} [Fintype κ] {q' : Pens κ L}

lemma add_P_le_iff {M : Type*} [ValLat M] [OrderBot M] [LenZero M] {E : Deg M ℝ}
    (g : E.Feasible) {r : Pens κ M} :
    D.P p t + E.P r s ≤ c ↔
      ∀ x, D.Reg x → ∀ y, E.Reg y → D.pObj p t x + E.pObj r s y ≤ c := by
  simp only [← le_sub_iff_add_le, h.P_le_iff]
  simp only [le_sub_comm (a := D.pObj _ _ _), g.P_le_iff]

lemma P_le_of_pObj (le : ∀ x, D.Reg x → D.pObj p t x ≤ D.pObj q' s x) :
    D.P p t ≤ D.P q' s :=
  h.P_le_iff.mpr fun x hx ↦ (le x hx).trans (h.pObj_le_P _ _ hx)

lemma P_le_of_loss (le : ∀ x, D.Reg x → q'.loss x ≤ p.loss x) (t : ℝ) :
    D.P p t ≤ D.P q' t :=
  h.P_le_of_pObj fun x hx ↦ sub_le_sub_left (le x hx) _

lemma sub_P_le_of_pObj (le : ∀ x, D.Reg x → D.pObj p t x - D.pObj q' s x ≤ c) :
    D.P p t - D.P q' s ≤ c :=
  sub_le_iff_le_add.mpr (h.P_le_iff.mpr fun x hx ↦ sub_le_iff_le_add.mp
    ((sub_le_sub_left (h.pObj_le_P _ _ hx) _).trans (le x hx)))

lemma sub_P_le_of_loss (le : ∀ x, D.Reg x → q'.loss x - p.loss x ≤ c) (t : ℝ) :
    D.P p t - D.P q' t ≤ c :=
  h.sub_P_le_of_pObj fun x hx ↦ by simpa only [pObj, sub_sub_sub_cancel_left] using le x hx

lemma abs_sub_P_le_of_pObj (le : ∀ x, D.Reg x → |D.pObj p t x - D.pObj q' s x| ≤ c) :
    |D.P p t - D.P q' s| ≤ c :=
  abs_sub_le_iff.mpr ⟨h.sub_P_le_of_pObj fun x hx ↦ (abs_sub_le_iff.mp (le x hx)).1,
    h.sub_P_le_of_pObj fun x hx ↦ (abs_sub_le_iff.mp (le x hx)).2⟩

lemma P_change (hp : p.Nonneg) (hw : p.w = q.w) (t : ℝ) :
    D.P q t - D.P p t ≤ ∑ i, p.w i * gap (q.tgt i) (p.tgt i) :=
  h.sub_P_le_of_loss (fun _ _ ↦ hp.loss_change hw _) t

lemma P_mono (hp : p.Nonneg) (hw : p.w = q.w) (ht : p.tgt ≤ q.tgt) (t : ℝ) :
    D.P p t ≤ D.P q t :=
  h.P_le_of_loss (fun _ _ ↦ hp.loss_ge hw ht _) t

lemma P_anti (hw : p.w ≤ q.w) (ht : p.tgt = q.tgt) (t : ℝ) :
    D.P q t ≤ D.P p t := by
  refine h.P_le_of_loss (fun x _ ↦ ?_) t
  rw [Pens.loss_eq, Pens.loss_eq, ht]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (gap_nonneg ..)

lemma P_append_le (p : Pens ι L) (hq : q'.Nonneg) (t : ℝ) :
    D.P (p.append q') t ≤ D.P p t :=
  h.P_le_of_loss (fun x _ ↦ by simp [hq.loss_nonneg]) t

lemma le_P_append (p : Pens ι L) (hq : q'.Nonneg) (t : ℝ) :
    D.P p (t - q'.mass) ≤ D.P (p.append q') t := by
  refine h.P_le_of_pObj fun x _ ↦ ?_
  have hl : q'.loss x ≤ q'.mass * len x := by
    simpa only [gap_of_ge bot_le, Pens.loss_bot, LenZero.len_bot, sub_zero] using
      hq.loss_sub_le x ⊥
  rw [pObj_append, pObj, pObj]
  linarith only [hl]

lemma P_le_H (hp : p.Nonneg) (t : ℝ) : D.P p t ≤ D.H (-t) := by
  rw [← P_empty]
  exact h.P_le_of_loss (fun x _ ↦ by simp [hp.loss_nonneg]) t

lemma H_le_P (hp : p.Nonneg) (t : ℝ) : D.H (p.mass - t) ≤ D.P p t := by
  simpa only [P_empty, neg_sub, P_append, penalize_empty] using h.le_P_append .empty hp t

variable {w : ℝ}

lemma P_push_le (p : Pens ι L) (hw : 0 ≤ w) (a : L) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P p t :=
  h.P_append_le p ((Pens.single_nonneg w a).mpr hw) t

lemma le_P_push (p : Pens ι L) (hw : 0 ≤ w) (a : L) (t : ℝ) :
    D.P p (t - w) ≤ D.P (p.push w a) t := by
  simpa only [Pens.mass_single, Pens.push] using h.le_P_append p ((Pens.single_nonneg w a).mpr hw) t

lemma P_push_change (p : Pens ι L) (hw : 0 ≤ w) (a b : L) (t : ℝ) :
    D.P (p.push w a) t - D.P (p.push w b) t ≤ w * gap a b := by
  refine h.sub_P_le_of_loss (fun x _ ↦ ?_) t
  rw [Pens.loss_push, Pens.loss_push, add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (gap_triangle ..)) hw

lemma P_push_mono (p : Pens ι L) (hw : 0 ≤ w) {a b : L} (hab : a ≤ b) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P (p.push w b) t := by
  simpa [gap_of_le hab] using h.P_push_change p hw a b t

lemma P_push_anti (p : Pens ι L) {v : ℝ} (hw : v ≤ w) (a : L) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P (p.push v a) t := by
  refine h.P_anti (p := p.push v a) (q := p.push w a) ?_ rfl t
  rintro (i|_)
  · exact le_rfl
  · exact hw

end Compare

section Restrict

variable {r r' : L → Prop}

lemma P_restrict_le (ne : ∃ x, D.Reg x ∧ r x) (p : Pens ι L) (t : ℝ) :
    (D.restrict r).P p t ≤ D.P p t :=
  (h.restrict ne).P_le_iff.mpr fun _ hx ↦ h.pObj_le_P _ _ hx.1

lemma P_restrict_mono (ne : ∃ x, D.Reg x ∧ r x)
    (le : ∀ x, D.Reg x → r x → r' x) (p : Pens ι L) (t : ℝ) :
    (D.restrict r).P p t ≤ (D.restrict r').P p t := by
  have g := h.restrict (r := r') (ne.imp fun _ hw ↦ ⟨hw.1, le _ hw.1 hw.2⟩)
  exact (h.restrict ne).P_le_iff.mpr fun _ hx ↦ g.pObj_le_P _ _ ⟨hx.1, le _ hx.1 hx.2⟩

lemma P_restrict_opt (hx : D.POpt p t x) (hr : r x) :
    (D.restrict r).P p t = D.P p t := by
  have ne : ∃ x, D.Reg x ∧ r x := ⟨x, hx.1, hr⟩
  apply (h.P_restrict_le ne p t).antisymm
  exact hx.2 ▸ (h.restrict ne).pObj_le_P p t ⟨hx.1, hr⟩

lemma pObj_le_P_restrict (p : Pens ι L) (t : ℝ) (hx : D.Reg x) (hr : r x) :
    D.pObj p t x ≤ (D.restrict r).P p t :=
  (h.restrict (r := r) ⟨x, hx, hr⟩).pObj_le_P p t ⟨hx, hr⟩

lemma P_restrict_le_iff (ne : ∃ x, D.Reg x ∧ r x) :
    (D.restrict r).P p t ≤ c ↔ ∀ x, D.Reg x → r x → D.pObj p t x ≤ c := by
  rw [(h.restrict ne).P_le_iff]
  exact forall_congr' fun _ ↦ and_imp

lemma lt_P_restrict_iff (ne : ∃ x, D.Reg x ∧ r x) :
    c < (D.restrict r).P p t ↔ ∃ x, D.Reg x ∧ r x ∧ c < D.pObj p t x := by
  simp [← not_le, h.P_restrict_le_iff ne]

end Restrict

lemma abs_P_sub_P_le {R : ℝ} (hR : ∀ x, D.Reg x → len x ≤ R)
    (p q : Pens ι L) (s t : ℝ) :
    |D.P p s - D.P q t| ≤
      |s - t| * R + ∑ i, (|p.w i| * d1 (p.tgt i) (q.tgt i) + |p.w i - q.w i| * R) := by
  refine h.abs_sub_P_le_of_pObj fun x hx ↦ ?_
  rw [pObj, pObj, sub_sub_sub_comm, add_sub_add_left_eq_sub, ← sub_mul]
  refine (abs_sub ..).trans (add_le_add ?_ (p.abs_loss_sub_le q x fun _ ↦
    (gap_le_len ..).trans (hR x hx)))
  rw [abs_mul, abs_of_nonneg (LenZero.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hR x hx) (abs_nonneg _)

variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L] {α : Type*}

lemma tendsto_P {l : Filter α} {f : α → Pens ι L} {g : α → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ D.P (f i) (g i)) l (𝓝 (D.P p t)) := by
  obtain ⟨u, hu⟩ := h.host
  let r : Pens ι L × ℝ → ℝ := fun z ↦
    |z.2 - t| * len u +
      ∑ i, (|z.1.w i| * d1 (z.1.tgt i) (p.tgt i) + |z.1.w i - p.w i| * len u)
  have hr : Continuous r := by unfold r; fun_prop
  have hz : r (p, t) = 0 := by simp [r]
  rw [tendsto_iff_dist_tendsto_zero]
  have tend : Tendsto (fun i ↦ r (f i, g i)) l (𝓝 0) := by
    rw [← hz]
    exact (hr.tendsto _).comp (hf.prodMk_nhds hg)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) tend
  rw [Real.dist_eq]
  exact h.abs_P_sub_P_le (fun _ hx ↦ len_mono (hu hx)) _ _ _ _

lemma continuous_P' [TopologicalSpace α] {f : α → Pens ι L} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i ↦ D.P (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i ↦ h.tendsto_P (hf.tendsto i) (hg.tendsto i)

end Feasible

variable [TopologicalSpace L]
namespace Good
variable (h : D.Good)
include h

lemma pObj_le_P (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    D.pObj p t x ≤ D.P p t := h.feasible.pObj_le_P p t hx

lemma P_le_iff : D.P p t ≤ c ↔ ∀ x, D.Reg x → D.pObj p t x ≤ c :=
  h.feasible.P_le_iff

lemma lt_P_iff : c < D.P p t ↔ ∃ x, D.Reg x ∧ c < D.pObj p t x :=
  h.feasible.lt_P_iff

lemma popt_iff : D.POpt p t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.pObj p t y ≤ D.pObj p t x :=
  h.feasible.popt_iff

lemma P_nonneg (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t := h.feasible.P_nonneg h.toLaw p t

lemma monotone_P (p : Pens ι L) : Monotone (D.P p) := h.feasible.monotone_P p

lemma convexOn_P (p : Pens ι L) : ConvexOn ℝ univ (D.P p) := h.feasible.convexOn_P p

lemma continuous_P (p : Pens ι L) : Continuous (D.P p) := h.feasible.continuous_P p

variable [ContinuousInf L] [ContinuousLen L] {α : Type*}

lemma tendsto_P {l : Filter α} {f : α → Pens ι L} {g : α → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ D.P (f i) (g i)) l (𝓝 (D.P p t)) := h.feasible.tendsto_P hf hg

lemma continuous_P' [TopologicalSpace α] {f : α → Pens ι L} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i ↦ D.P (f i) (g i)) := h.feasible.continuous_P' hf hg

omit [LenZero L] in
lemma closed_pObj :
    IsClosed {z : Pens ι L × ℝ × L × ℝ |
      D.Reg z.2.2.1 ∧ z.2.2.2 ≤ D.pObj z.1 z.2.1 z.2.2.1} := by
  have c : Continuous (fun z : Pens ι L × ℝ × L × ℝ ↦
      (z.2.2.1, z.2.2.2 + z.1.loss z.2.2.1 - z.2.1 * len z.2.2.1)) := by fun_prop
  simp only [pObj, le_sub_iff_add_le, ← sub_le_iff_le_add]
  exact h.closed.preimage c

omit [LenZero L] in
lemma usc_pObj {l : Filter α} [l.NeBot] {f : α → Pens ι L} {g : α → ℝ}
    {z : α → L} {v : α → ℝ}
    (tf : Tendsto f l (𝓝 p)) (tg : Tendsto g l (𝓝 t)) (tz : Tendsto z l (𝓝 x))
    (tv : Tendsto v l (𝓝 c))
    (hz : ∀ᶠ i in l, D.Reg (z i) ∧ v i ≤ D.pObj (f i) (g i) (z i)) :
    D.Reg x ∧ c ≤ D.pObj p t x :=
  h.closed_pObj.mem_of_tendsto
    (tf.prodMk_nhds (tg.prodMk_nhds (tz.prodMk_nhds tv))) hz

lemma isClosed_popt :
    IsClosed {z : Pens ι L × ℝ × L | D.POpt z.1 z.2.1 z.2.2} := by
  have c : Continuous (fun z : Pens ι L × ℝ × L ↦
      (z.1, z.2.1, z.2.2, D.P z.1 z.2.1)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
      (h.continuous_P' continuous_fst continuous_snd.fst)))
  convert h.closed_pObj.preimage c using 1
  ext z
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx ↦ (h.pObj_le_P _ _ hx).ge_iff_eq.symm

lemma popt_limit {l : Filter α} [l.NeBot] {f : α → Pens ι L} {g : α → ℝ}
    {z : α → L}
    (tf : Tendsto f l (𝓝 p)) (tg : Tendsto g l (𝓝 t)) (tz : Tendsto z l (𝓝 x))
    (hz : ∀ᶠ i in l, D.POpt (f i) (g i) (z i)) :
    D.POpt p t x :=
  h.isClosed_popt.mem_of_tendsto (tf.prodMk_nhds (tg.prodMk_nhds tz)) hz

end Good

lemma FullOn.lipschitz_P (h : D.FullOn u) (p : Pens ι L) :
    LipschitzWith (len u).toNNReal (D.P p) :=
  h.feasible.lipschitz_P p fun _ ↦ h.le

lemma Weak.P_nonneg (h : D.Weak) (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t :=
  h.feasible.P_nonneg h.toLaw p t

end OAI.NumberTheory.BSD.RADCOM.Deg
