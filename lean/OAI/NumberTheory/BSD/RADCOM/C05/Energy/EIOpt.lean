module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SystemClosed
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Blend

/-!
# Optimizer lemma for closed EI

Admissible charges. Even at a boundary test, side degree has no upward
jump at a matrix-admissible point. Its scalar optimizer is attained,
matrix-admissible, and direction bounds hold there, in particular for
all compatible pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
  {d : Deg L (Form v)} {e : Euler v}
  {ι : Type*} [Fintype ι]
  {f : ι → F L} {a b c z : Side v ι} {k : ℝ}
  {X Y : Form v} {x y : F L}

lemma EI.penalty_le (h : d.EI e) (hf : ∀ i, d.Adm (f i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : d.Adm x) {t : ℝ} (ht : 0 < t) :
    (d.side f a).penalty x t ≤
      (d.side f (a+b)).penalty x t - (d.side f b).fd x - d.cross e f a b / t := by
  have hi := h.charge_left hf ha hb hx ht.le
  rw [penalty, penalty]
  field_simp
  linarith

namespace EIGood

variable (h : d.EIGood e) (hf : ∀ i, d.Adm (f i))
include h hf

lemma penalty_limit (ha : 0 ≤ a) (hx : d.Adm x) :
    Tendsto ((d.side f a).penalty x) atTop (𝓝 ((d.side f a).fd x)) := by
  let b : Side v ι := (1, 0)
  have hb : 0 ≤ b := ⟨zero_le_one, le_rfl⟩
  have hc := h.sidePD f (a := a + b) (Form.pd_one.add' ha.1) (add_nonneg ha hb).2
  have ht := ((hc.tendsto_penalty (hx.side ..)).sub_const ((d.side f b).fd x)).sub
    (tendsto_const_nhds.div_atTop (a := d.cross e f a b) tendsto_id)
  rw [hx.fd_side_add, add_sub_cancel_right, sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun _ => (h.side f ha).fd_le_penalty (hx.side ..)
  · exact (eventually_gt_atTop 0).mono fun _ => h.penalty_le hf ha hb hx

lemma eventually_fd_side_lt (ha : 0 ≤ a) (hx : d.Adm x)
    {r} (hr : (d.side f a).fd x < r) :
    ∀ᶠ y in 𝓝 x, (d.side f a).Adm y → (d.side f a).fd y < r := by
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and
    ((h.penalty_limit hf ha hx).eventually (gt_mem_nhds hr))).exists
  exact (h.side f ha).eventually_fd_lt_of_penalty ht ht'

lemma le_fd_side_limit (ha : 0 ≤ a) (hx : d.Adm x)
    {J : Type*} {l : Filter J} [l.NeBot] {u : J → F L} {r}
    (hu : Tendsto u l (𝓝 x))
    (hadm : ∀ᶠ i in l, (d.side f a).Adm (u i))
    (ht : Tendsto (fun i => (d.side f a).fd (u i)) l (𝓝 r)) :
    r ≤ (d.side f a).fd x := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb =>
    le_of_tendsto ht ?_
  filter_upwards [hadm, hu.eventually (h.eventually_fd_side_lt hf ha hx hb)] with i hi he
  exact (he hi).le

lemma adm_opt (ha : 0 ≤ a) : d.Adm (d.side f a).opt := by
  let b : Side v ι := (1, 0)
  have hb : 0 ≤ b := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u, hu, ht, -, r, -, hfd⟩ := h.approx_direction ha hb
    (fun _ ht => h.ineq_ray hf (.pure ha hb) ht.le)
  apply (h.adm_sidePD (a := b) f Form.pd_one).mp
  exact ((h.sidePD f (a := b) Form.pd_one hb.2).fClosed.limit ht hfd
    (.of_forall fun i => ⟨(h.adm (hu i)).side .., le_rfl⟩)).1

lemma isOpt (ha : 0 ≤ a) : (d.side f a).IsOpt (d.side f a).opt := by
  obtain ⟨u,hu,ht,hfd⟩ := (h.side f ha).exists_approx
  have ha' := h.adm_opt hf ha
  apply (h.side f ha).isOpt_of_le (ha'.side ..)
  have hr := h.le_fd_side_limit hf ha ha' ht (.of_forall fun i =>
    (h.side f ha).adm (hu i)) hfd
  rw [obj, (h.side f ha).size_sq_opt]
  linarith

lemma fd_opt (ha : 0 ≤ a) : (d.side f a).fd (d.side f a).opt = 2 * (d.side f a).s :=
  ((h.side f ha).isOpt_opt_iff.mp (h.isOpt hf ha)).2

lemma le_of_direction (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ}
    (hr : ∀ t : ℝ, 0 < t → (d.side f a).s + t*r ≤ (d.side f (a+t•b)).s) :
    r ≤ (d.side f b).fd (d.side f a).opt := by
  obtain ⟨u, hu, ht, -, r', hr', hfd⟩ := h.approx_direction ha hb hr
  exact hr'.trans (h.le_fd_side_limit hf hb (h.adm_opt hf ha) ht
    (.of_forall fun i => (h.adm (hu i)).side ..) hfd)

lemma adjust_le (hc : Compatible a b z k) :
    d.adjust e f a b z k ≤ (d.side f b).fd (d.side f a).opt :=
  h.le_of_direction hf hc.left hc.right fun _ ht => h.ineq_ray hf hc ht.le

lemma cross_le (ha : 0 ≤ a) (hb : 0 ≤ b) :
    d.cross e f a b ≤ (d.side f b).fd (d.side f a).opt := by
  simpa only [adjust_pure] using h.adjust_le hf (.pure ha hb)

omit hf

lemma probeOpt : d.ProbeOpt e := by
  intro _ _ f hf p q a b z hz
  have hf' := fun i => h.adm (hf i)
  have hc := Compatible.mixed p q hz
  exact ⟨_, h.adm_opt hf' hc.left, h.isOpt hf' hc.left, h.adjust_le hf' hc⟩

include hf

lemma direction (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (d.side f a).s + t * (d.side f b).fd (d.side f a).opt ≤
      (d.side f (a+t•b)).s := by
  have hx := h.adm_opt hf ha
  have hle := (h.side f (add_nonneg ha (smul_nonneg ht hb))).obj_le (hx.side ..)
  rw [obj, hx.fd_side_add, fd_side_smul, h.fd_opt hf ha, (h.side f ha).size_sq_opt] at hle
  linarith

lemma direction_iff (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} :
    (∀ t : ℝ, 0 < t → (d.side f a).s + t*r ≤ (d.side f (a+t•b)).s) ↔
      r ≤ (d.side f b).fd (d.side f a).opt :=
  ⟨h.le_of_direction hf ha hb, fun hr _ ht =>
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr ht.le)).trans (h.direction hf ha hb ht.le)⟩

lemma fd_lower (ha : 0 ≤ a) (hY : 0 ≤ Y) :
    e a.1 Y + ∑ i, a.2 i * Y.dot (d.fd (f i)) ≤ Y.dot (d.fd (d.side f a).opt) := by
  have hr := h.cross_le hf ha (show 0 ≤ ((Y, 0) : Side v ι) from ⟨hY, le_rfl⟩)
  rwa [cross_test_right, side_test, (h.adm_opt hf ha).fd_test] at hr

omit hf

lemma adm_opt_test (hX : 0 ≤ X) : d.Adm (d.test X).opt := by
  simpa only [side_test] using h.adm_opt (f := (0 : Empty → F L)) (fun i => i.elim)
    (a := (X, 0)) ⟨hX, le_rfl⟩

lemma isOpt_test (hX : 0 ≤ X) : (d.test X).IsOpt (d.test X).opt := by
  simpa only [side_test] using h.isOpt (f := (0 : Empty → F L)) (fun i => i.elim)
    (a := (X, 0)) ⟨hX, le_rfl⟩

lemma fd_lower_test (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    e X Y ≤ Y.dot (d.fd (d.test X).opt) := by
  simpa [side_test] using h.fd_lower (f := (0 : Empty → F L)) (fun i => i.elim)
    (a := (X, 0)) ⟨hX, le_rfl⟩ hY

lemma eventually_fd_test_lt (hX : 0 ≤ X) (hx : d.Adm x) {r}
    (hr : (d.test X).fd x < r) :
    ∀ᶠ y in 𝓝 x, (d.test X).Adm y → (d.test X).fd y < r := by
  rw [← d.side_test (0 : Empty → F L)] at hr ⊢
  exact h.eventually_fd_side_lt (fun i => i.elim) (a := (X, 0)) ⟨hX, le_rfl⟩ hx hr

lemma eventually_dot_lt (hX : 0 ≤ X) (hx : d.Adm x) {r} (hr : X.dot (d.fd x) < r) :
    ∀ᶠ y in 𝓝 x, d.Adm y → X.dot (d.fd y) < r := by
  rw [← hx.fd_test] at hr
  filter_upwards [h.eventually_fd_test_lt hX hx hr] with y hy ha
  rw [← ha.fd_test]
  exact hy (ha.test _)

lemma upper_dot (hX : 0 ≤ X) :
    UpperSemicontinuousOn (fun x => X.dot (d.fd x)) {x | d.Adm x} :=
  fun _ hx _ hr => eventually_nhdsWithin_iff.mpr (h.eventually_dot_lt hX hx hr)

lemma usc_test (hX : 0 ≤ X) : UpperSemicontinuousOn (d.test X).deg {u | d.Reg u} := by
  intro U hu r hr
  have hd := h.test hX
  change (d.test X).deg U < r at hr
  rw [← hd.fd_indic] at hr
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(continuous_indic.tendsto U).eventually
    (h.eventually_fd_test_lt hX (h.adm_indic hu) hr)] with V hv hV
  simpa [hd.fd_indic] using hv (hd.adm_indic hV)

end EIGood

end OAI.NumberTheory.BSD.RADCOM.Deg
