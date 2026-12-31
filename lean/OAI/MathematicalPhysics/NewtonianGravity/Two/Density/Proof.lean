module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.ProbeProof
import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Chart
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Filter Metric Frm
open scoped Topology ContDiff FastNormed Pair PortCache FrameCache

variable {ι : Type*} {l : Filter ι}

/-! ### Retargeting lemma -/

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma path_lip {x : E} {f : ι → E → F} {g} (cv : CConv 1 l x f g)
    {u v} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) :
    ∃ C > 0, ∀ᶠ i in l, dist (f i (u i)) (f i (v i)) ≤ C * dist (u i) (v i) := by
  obtain ⟨C, hC, _, hr, lip⟩ := cv.lipschitz le_rfl
  refine ⟨C, hC, ?_⟩
  filter_upwards [lip, hu (ball_mem_nhds x hr), hv (ball_mem_nhds x hr)] with i b u v
  exact b _ u _ v

variable [FiniteDimensional ℝ E] [CompleteSpace F] [CompleteSpace G]

/-- Solve to attain prescribed values. If a reference solution (same prescribed
values but different input parameter) is known, we track it. -/
lemma target_path {x : E} {y : F} {f : ι → E × F → G} {g}
    (cv : CConv 1 l (x, y) f g)
    (inv : (fderiv ℝ (fun w => g (x, w)) y).IsInvertible)
    {u q} (hu : Tendsto u l (𝓝 x)) (hq : Tendsto q l (𝓝 (g (x, y)))) :
    ∃ v, Tendsto v l (𝓝 y) ∧ (∀ᶠ i in l, f i (u i, v i) = q i) ∧
      ∀ {a b}, Tendsto a l (𝓝 x) → Tendsto b l (𝓝 y) →
        (∀ᶠ i in l, f i (a i, b i) = q i) →
        ∃ C > 0, ∀ᶠ i in l, dist (v i) (b i) ≤ C * dist (u i) (a i) := by
  have ic := (cv.sub (cConv_const hq)).implicit le_rfl (sub_self _)
    (by rwa [fderiv_sub_const])
  have hu' := tendsto_id.prodMk hu
  have lim := ic.conv.tendsto.comp hu'
  rw [ic.center] at lim
  refine ⟨_, lim, (hu'.eventually ic.solves).mono fun _ => sub_eq_zero.mp, ?_⟩
  intro a b ha hb hit
  obtain ⟨C, hC, lip⟩ := path_lip ic.conv hu ha
  refine ⟨C, hC, ?_⟩
  filter_upwards [lip, hit, (tendsto_id.prodMk (ha.prodMk_nhds hb)).eventually ic.unique]
    with i hi eq uniq
  rw [uniq (sub_eq_zero.mpr eq)]
  exact hi

end

/-! ### Two inverse problems -/

namespace Calibration

variable {R : ℝ} {r q₀ : Frm} {J' : ℕ → Shot 8} {J : Shot 8}
    (h : Calibration R r q₀ J' J)
    {n : ι → ℕ} {u : ι → ℝ} {p p₀ q : ι → Frm} {e : ι → Dials 8}

include h

lemma good_iff (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 1))
    (hp : Tendsto p l (𝓝 r)) (he : Tendsto e l (𝓝 0)) :
    ∀ᶠ i in l, (J' (n i) (u i, p i, e i)).Good ↔ (p i).Good :=
  (hn.prodMk (hu.prodMk_nhds (hp.prodMk_nhds he))).eventually h.iff

lemma precursor (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 1))
    (hq : Tendsto q l (𝓝 q₀)) (qg : ∀ᶠ i in l, (q i).Good)
    (he : Tendsto e l (𝓝 0)) :
    ∃ p₀, Tendsto p₀ l (𝓝 r) ∧
      (∀ᶠ i in l, p₀ i ∈ ballSet R 2) ∧
      ∀ᶠ i in l, J' (n i) (u i, p₀ i, e i) = q i := by
  have i := cConv_id (k := 1) (l := l) (x := (((1 : ℝ), (0 : Dials 8)), r))
  have cv := (i.fst.fst.prodMk (i.snd.prodMk i.fst.snd)).post (h.conv.reindex hn)
  rw [← h.hit] at hq
  obtain ⟨p₀, hp, hit, _⟩ := target_path cv h.input (hu.prodMk_nhds he) hq
  refine ⟨p₀, hp, ?_, hit⟩
  filter_upwards [hp.eventually h.inside.eventually, h.good_iff hn hu hp he, hit, qg]
    with i inside iff eq good
  exact inside.mem (iff.mp (eq.symm ▸ good))

omit h in
lemma pad_cancel {r p q : Frm} (hr : r.Good) (hp : p.Good) (hq : q.Good)
    {s : Pair} (hs : ‖s‖ < 1) (eq : pad r (p, s) = pad r (q, 0)) : p = q := by
  simp only [pad, dilate_zero, after_neutral] at eq
  have h₁ := hp.after hr.undo
  have h₂ := h₁.undo.after (hq.after hr.undo)
  rw [← eq, ← after_assoc, h₁.undo_after, neutral_after] at h₂
  rw [dilate_cancel hs h₂, dilate_zero, after_neutral] at eq
  have eq' : (p ⊚ r.undo) ⊚ r = (q ⊚ r.undo) ⊚ r := by rw [eq]
  simpa only [after_assoc, hr.undo_after, after_neutral] using eq'

def padded (r : Frm) (J : Shot 8) (x : (ℝ × Frm) × (Dials 8 × Pair)) : Frm :=
  pad r (J (x.1.1, x.1.2, x.2.1), x.2.2)

lemma conv_padded :
    CConv 1 atTop ((1, r), 0) (fun n => padded r (J' n)) (padded r J) := by
  have i := cConv_id (k := 1) (l := (atTop : Filter ℕ))
    (x := (((1 : ℝ), r), (0 : Dials 8 × Pair)))
  have push := (i.fst.fst.prodMk (i.fst.snd.prodMk i.snd.fst)).post h.conv
  exact ((push.prodMk i.snd.snd).post (cConv_fixed (.of_forall fun _ =>
    (smooth_pad r).contDiffAt)) :)

/-- Change dials to compensate for a perturbed input frame. -/
lemma retarget (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 1))
    (hq : Tendsto q l (𝓝 q₀)) (qg : ∀ᶠ i in l, (q i).Good)
    (he : Tendsto e l (𝓝 0)) (hp₀ : Tendsto p₀ l (𝓝 r))
    (refHit : ∀ᶠ i in l, J' (n i) (u i, p₀ i, e i) = q i)
    (hp : Tendsto p l (𝓝 r)) (pg : ∀ᶠ i in l, (p i).Good) :
    ∃ d, Tendsto d l (𝓝 0) ∧
      (∀ᶠ i in l, J' (n i) (u i, p i, d i) = q i) ∧
      ∃ C > 0, ∀ᶠ i in l, dist (d i) (e i) ≤ C * dist (p i) (p₀ i) := by
  rw [← h.hit] at hq
  have pq := ((smooth_pad r).continuous.tendsto (J (1, r, 0), 0)).comp
    (hq.prodMk_nhds tendsto_const_nhds)
  obtain ⟨v, hv, hit, lip⟩ :=
    target_path (h.conv_padded.reindex hn) h.dial (hu.prodMk_nhds hp) pq
  refine ⟨fun i => (v i).1, hv.fst_nhds, ?_, ?_⟩
  · have small : Tendsto (fun i => ‖(v i).2‖) l (𝓝 ‖(0 : Pair)‖) := hv.snd_nhds.norm
    rw [norm_zero] at small
    filter_upwards [h.good_iff hn hu hp hv.fst_nhds, pg, qg,
      small.eventually (gt_mem_nhds zero_lt_one),
      hit] with i iff pi qi hs eq
    exact pad_cancel h.good (iff.mpr pi) qi hs eq
  · obtain ⟨C, hC, bd⟩ := lip (hu.prodMk_nhds hp₀) (he.prodMk_nhds tendsto_const_nhds)
      (refHit.mono fun _ eq => congrArg (fun y => pad r (y, 0)) eq)
    refine ⟨C, hC, ?_⟩
    filter_upwards [bd] with i b
    rw [Prod.dist_eq] at b
    have b' := (le_max_left _ _).trans b
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at b'

omit h in
lemma close_limit {E : Type*} [PseudoMetricSpace E] {f g : ι → E} {x : E}
    (hf : Tendsto f l (𝓝 x)) {d : ι → ℝ} (hd : Tendsto d l (𝓝 0))
    (close : ∀ᶠ i in l, dist (g i) (f i) ≤ d i) : Tendsto g l (𝓝 x) :=
  hf.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (close.mono fun _ hi => (dist_comm ..).trans_le hi) hd)

variable {δ a : ι → ℝ}

/-- Rounding a corrected hit. -/
lemma snapped (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 1))
    (hd : Tendsto δ l (𝓝[>] 0)) (ha : Tendsto a l (𝓝[>] 0))
    (hp : Tendsto p l (𝓝 r)) (he : Tendsto e l (𝓝 0))
    (hit : ∀ᶠ i in l, J' (n i) (u i, p i, e i) = q i)
    (near : ∀ᶠ i in l, dist (e i) (middle (a i)) ≤ 1 / 8 * a i) :
    ∃ d, Tendsto d l (𝓝 0) ∧
      (∀ᶠ i in l, curve (d i) ∈ grid 8) ∧
      (∀ᶠ i in l, RightWeight (a i) (curve (d i))) ∧
      ∀ᶠ i in l, dist (J' (n i) (u i, p i, d i)) (q i) ≤ (δ i)⁻¹ * a i ^ (5 / 2 : ℝ) := by
  have success := ((ha.eventually snap_success).and near).mono fun _ h => h.1 _ h.2
  obtain ⟨ds, payload⟩ := eventually_and.mp success
  obtain ⟨mesh, wt⟩ := eventually_and.mp payload
  have pow : Tendsto (fun i => a i ^ (5 / 2 : ℝ)) l (𝓝 0) := by
    rw [← Real.zero_rpow (show (5 / 2 : ℝ) ≠ 0 by norm_num)]
    exact (ha.mono_right nhdsWithin_le_nhds).rpow_const (.inr (by norm_num))
  have lim := close_limit he pow ds
  refine ⟨_, lim, mesh, wt, ?_⟩
  obtain ⟨C, hC, lip⟩ := path_lip (h.conv.reindex hn)
    (hu.prodMk_nhds (hp.prodMk_nhds lim)) (hu.prodMk_nhds (hp.prodMk_nhds he))
  filter_upwards [lip, ds, hit,
    (tendsto_inv_nhdsGT_zero.comp hd).eventually (eventually_ge_atTop C)]
    with i b d eq inv
  rw [← eq]
  refine b.trans ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, dist_self,
    max_eq_right dist_nonneg]
  exact mul_le_mul inv d dist_nonneg (hC.le.trans inv)

end Calibration

/-! ### Correction step, uniform also as spin decreases -/

lemma eventually_all_choice {X : Type*} [Nonempty X] {P R : ι → X → Prop}
    (live : ∀ᶠ i in l, ∃ x, P i x)
    (h : ∀ x : ι → X, (∀ᶠ i in l, P i (x i)) → ∀ᶠ i in l, R i (x i)) :
    ∀ᶠ i in l, ∀ x, P i x → R i x := by
  have aux (i : ι) : (∃ y, P i y) → ∃ x, P i x ∧ (R i x → ∀ y, P i y → R i y) := by
    rintro ⟨x, hx⟩
    by_cases good : ∀ y, P i y → R i y
    · exact ⟨x, hx, fun _ => good⟩
    · push Not at good
      obtain ⟨y, hy, no⟩ := good
      exact ⟨y, hy, fun h => (no h).elim⟩
  choose! x hx using aux
  filter_upwards [live, h x (live.mono fun i h => (hx i h).1)] with i hi h
  exact (hx i hi).2 h

/-- A correction with precision parameter δ. Jet bounds and the two-sided
transmission control are allowed a separate schedule of constants. -/
def Aim (T : Setup) (R : ℝ) (cost : ℕ → ℝ) (δ a u : ℝ) (q : Frm) : Prop :=
  ∃ p₀ ∈ ballSet R 2, ∀ p : Frm, p.Good ∧ dist p p₀ ≤ δ * a →
    ∃ F, Supply T cost δ a (u, p.pt 0) F ∧ dist ((F u).push p 0) q ≤ δ⁻¹ * a ^ (5 / 2 : ℝ)

variable {S : Station} {σs : ℕ → ℝ} {R : ℝ}

lemma Input.aim (h : Input S σs) (hR : 0 < R) {q₀ : Frm} (hq₀ : q₀.Good)
    {κ : ι → Costs} {δ a : ι → ℝ} {n u q}
    (hc : Tendsto κ l atTop) (hd : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 1)) (ha : Tendsto a l (𝓝[>] 0))
    (hq : Tendsto q l (𝓝 q₀)) (qg : ∀ᶠ i in l, (q i).Good) :
    ∀ᶠ i in l, Aim (S.setup (σs (n i)) R) R (κ i (n i)) (δ i) (a i) (u i) (q i) := by
  obtain ⟨r, G, F', F, chart, cal⟩ := h.calibrate hR hq₀
  obtain ⟨a_lim, a_pos⟩ := tendsto_nhdsWithin_iff.mp ha
  obtain ⟨d_lim, d_pos⟩ := tendsto_nhdsWithin_iff.mp hd
  have mid := middle_limit.comp a_lim
  obtain ⟨p₀, hp₀, inside, refHit⟩ := cal.precursor hn hu hq qg mid
  suffices ∀ᶠ i in l, ∀ p : Frm, p.Good ∧ dist p (p₀ i) ≤ δ i * a i →
      ∃ F, Supply (S.setup (σs (n i)) R) (κ i (n i)) (δ i) (a i) (u i, p.pt 0) F ∧
        dist ((F (u i)).push p 0) (q i) ≤ (δ i)⁻¹ * a i ^ (5 / 2 : ℝ) from
    (inside.and this).mono fun i h => ⟨p₀ i, h.1, h.2⟩
  refine eventually_all_choice ?_ ?_
  · filter_upwards [inside, d_pos, a_pos] with i hp (hd : 0 < δ i) (ha : 0 < a i)
    exact ⟨_, hp.1, (dist_self _).trans_le (mul_nonneg hd.le ha.le)⟩
  intro p hg
  obtain ⟨pg, close⟩ := eventually_and.mp hg
  have hp := Calibration.close_limit hp₀ (by simpa only [mul_zero] using d_lim.mul a_lim) close
  obtain ⟨e, he, hit, C, hC, lip⟩ := cal.retarget hn hu hq qg mid hp₀ refHit hp pg
  have near : ∀ᶠ i in l, dist (e i) (middle (a i)) ≤ 1 / 8 * a i := by
    have lt : C * 0 < 1 / 8 := by norm_num
    filter_upwards [lip, close, a_pos, (d_lim.const_mul C).eventually (gt_mem_nhds lt)]
      with i b c (ha : 0 < a i) (hd : C * δ i < 1 / 8)
    calc
      _ ≤ C * (δ i * a i) := b.trans (mul_le_mul_of_nonneg_left c hC.le)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd.le ha.le
  obtain ⟨d, dt, mesh, wt, err⟩ := cal.snapped hn hu hd ha hp he hit near
  have lim := (smooth_curve.continuous.tendsto _).comp dt
  rw [curve_zero] at lim
  have port : Tendsto (fun i => (u i, (p i).pt 0)) l (𝓝 (1, r.pt 0)) :=
    hu.prodMk_nhds ((hp.fst_nhds.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
  filter_upwards [chart.supply (R := R) hn lim port d_lim mesh wt hc, err] with i s b
    using ⟨_, s, b⟩

/-- Family of corrections over a range of small scales. -/
def Corrector (T : Setup) (R : ℝ) (cost : ℕ → ℝ) (δ A u : ℝ) : Prop :=
  ∀ a ∈ Set.Ioo 0 A, ∀ q ∈ ballSet R 2, Aim T R cost δ a u q

lemma Input.corrector (h : Input S σs) (hR : 0 < R) :
    ∃ κ : Costs, ∃ δ > 0, ∃ A > 0, ∀ᶠ z in atTop ×ˢ 𝓝 1,
      Corrector (S.setup (σs z.1) R) R (κ z.1) δ A z.2 := by
  let l₁ := (atTop : Filter Costs) ×ˢ 𝓝[>] (0 : ℝ)
  let l₂ := ((atTop : Filter ℕ) ×ˢ 𝓝 (1 : ℝ)) ×ˢ 𝓝[>] (0 : ℝ)
  have : CompactSpace (ballSet R 2) :=
    isCompact_iff_compactSpace.mp (isCompact_ballSet R 2)
  have ev : ∀ᶠ z in l₁ ×ˢ l₂, ∀ q : ballSet R 2, q ∈ Set.univ →
      Aim (S.setup (σs z.2.1.1) R) R (z.1.1 z.2.1.1) z.1.2 z.2.2 z.2.1.2 q := by
    refine eventual_compact isCompact_univ ?_
    intro q _
    have t : Tendsto Prod.fst ((l₁ ×ˢ l₂) ×ˢ 𝓝 q) (l₁ ×ˢ l₂) := tendsto_fst
    exact (h.aim hR q.property.1 t.fst.fst t.fst.snd t.snd.fst.fst t.snd.fst.snd t.snd.snd
      ((continuous_subtype_val.tendsto q).comp tendsto_snd)
      (.of_forall fun i => i.2.property.1) :)
  have pos : ∀ᶠ z in l₁, 0 < z.2 := tendsto_snd.eventually eventually_mem_nhdsWithin
  obtain ⟨⟨κ, δ⟩, hd, next⟩ := (pos.and ev.curry).exists
  obtain ⟨_, hz, _, ha, ok⟩ := eventually_prod_iff.mp next
  obtain ⟨A, hA, sub⟩ := (nhdsGT_basis 0).mem_iff.mp ha
  exact ⟨κ, δ, hd, A, hA, hz.mono fun _ hi _ ha q hq => ok hi (sub ha) ⟨q, hq⟩ (Set.mem_univ _)⟩

variable {T : Setup} {cost : ℕ → ℝ} {δ A u : ℝ}

/-- At fixed reference spin we can absorb costs by shrinking δ. -/
lemma macro_of_corrector (hd : 0 < δ) (hA : 0 < A)
    (h : ∀ᶠ u in 𝓝 1, Corrector T R cost δ A u) : Frame.Macro T R := by
  refine ⟨_, h, ?_⟩
  intro k
  obtain ⟨d, dp, sm, big⟩ : ∃ d > 0, d ≤ min δ A ∧ cost k ≤ d⁻¹ := by
    have near : ∀ᶠ d in 𝓝[>] 0, 0 < d ∧ d ≤ min δ A ∧ cost k ≤ d⁻¹ :=
      eventually_mem_nhdsWithin.and
        (((ge_mem_nhds (lt_min hd hA)).filter_mono nhdsWithin_le_nhds).and
          (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _)))
    exact near.exists
  obtain ⟨le, leA⟩ := le_min_iff.mp sm
  refine ⟨d, dp, ?_⟩
  intro u corr q qg a ha
  obtain ⟨p₀, inK, aim⟩ := corr a ⟨ha.1, ha.2.trans_le leA⟩ q qg
  refine ⟨p₀, inK, ?_⟩
  intro p pg near
  obtain ⟨F, s, err⟩ := aim p ⟨pg, near.trans (mul_le_mul_of_nonneg_right le ha.1.le)⟩
  have sub := closedBall_subset_closedBall (x := (u, p.pt 0)) le
  refine ⟨F, s.scaled.mono (nhdsSet_mono sub), ?_, ?_, ?_⟩
  · exact err.trans (mul_le_mul_of_nonneg_right (inv_anti₀ dp le) (Real.rpow_nonneg ha.1.le _))
  · exact fun z hz => (s.reserve z (sub hz) k _ big).1
  · intro z hz
    simpa only [inv_inv] using (s.reserve z (sub hz) k _ big).2

/-! ### Reachability at a fixed spin -/

/-- Exact hit. -/
def Strike (T : Setup) (u : ℝ) (p q : Frm) : Prop :=
  ∃ F, T.Scaled F (𝓝 (u, p.pt 0)) ∧ (F u).push p 0 = q

/-- Arbitrarily close hit. -/
def Reach (T : Setup) (u : ℝ) (p q : Frm) : Prop :=
  ∀ ⦃P : Frm → Prop⦄, (∀ᶠ x in 𝓝 q, P x) → ∃ x, Strike T u p x ∧ P x

variable {p q r : Frm}

/-- A shadow hits the neighborhood of its limiting frame. -/
lemma shadow_near {α : ι → ℝ} {j : ι → ℝ → ℝ}
    {F' : ι → ℝ → Cross 3} {F : ℝ → Cross 3}
    (h : Shadow S α j l (u, p.pt 0) F' F)
    {v b} (hv : Tendsto v l (𝓝 u)) (hb : Tendsto b l (𝓝 p)) :
    Tendsto (fun i => (F' i (v i)).push (b i) 0) l (𝓝 ((F u).push p 0)) ∧
      ∀ᶠ i in l, Genuine S (α i) (j i) (F' i) (𝓝 (v i, (b i).pt 0)) := by
  have lim := hv.prodMk_nhds
    ((hb.fst_nhds.prodMk_nhds (tendsto_const_nhds (x := (0 : Pair)))).prodMk_nhds
      (tendsto_const_nhds (x := (0 : Pair))))
  have both := tendsto_id.prodMk lim
  have val := h.conv.fst.fst.tendsto.comp both
  have block := ((h.conv.crossBlock (k' := ∞) (by simp)).clm FrmLin.restrict).tendsto.comp both
  exact ⟨(val.prodMk_nhds (block.mul hb.snd_nhds) :), both.eventually h.genuine⟩

lemma Strike.good (h : Strike T u p q) (hp : p.Good) : q.Good := by
  obtain ⟨F, hf, rfl⟩ := h
  exact hf.passes.push hp

lemma Strike.flex (h : Strike T u p q) {P : Frm → Prop} (hp : ∀ᶠ x in 𝓝 q, P x) :
    ∀ᶠ a in 𝓝 p, ∃ b, Strike T u a b ∧ P b := by
  obtain ⟨F, hf, rfl⟩ := h
  have sh := Shadow.fixed (S := T.toStation) (l := 𝓝 p) hf
  obtain ⟨lim, gen⟩ := shadow_near sh tendsto_const_nhds tendsto_id
  filter_upwards [gen, lim.eventually hp] with a g h using ⟨_, ⟨F, g, rfl⟩, h⟩

lemma Strike.chain (good : T.toStation.Good)
    (h : Strike T u p q) (k : Strike T u q r) : Reach T u p r := by
  obtain ⟨F, hf, rfl⟩ := h
  obtain ⟨G, hg, rfl⟩ := k
  have y := hf.passes
  have eq : ((F u).push p 0).pt 0 = ((F u (p.pt 0)).1, 0) :=
    Prod.ext (Prod.ext rfl (y.planarAt.self_of_nhds rfl).symm) rfl
  rw [eq] at hg
  have z := hg.passes
  have out : ((F u).dial (G u) 0).push p 0 = (G u).push ((F u).push p 0) 0 :=
    Cross.push_dial y.planarAt z.planarAt y.sympAt.diff z.sympAt.diff
  rw [← out]
  obtain ⟨H, sh⟩ := (Shadow.fixed (S := T.toStation) hf).join_seq (Shadow.fixed hg) good
  obtain ⟨lim, gen⟩ := shadow_near sh tendsto_const_nhds tendsto_const_nhds
  intro P hp
  obtain ⟨i, g, x⟩ := (gen.and (lim.eventually hp)).exists
  exact ⟨_, ⟨H i, g, rfl⟩, x⟩

lemma Reach.trans (good : T.toStation.Good)
    (h : Reach T u p q) (k : Reach T u q r) : Reach T u p r := by
  intro P hp
  obtain ⟨_, last, ev⟩ := k hp.eventually_nhds
  obtain ⟨_, first, _, finish, ev'⟩ := h (last.flex ev.eventually_nhds)
  exact first.chain good finish ev'

lemma Reach.right (h : Reach T u p q) (B : FrmLin) :
    Reach T u (p.1, p.2 * B) (q.1, q.2 * B) := by
  have cont : Continuous (fun a : Frm => (a.1, a.2 * B)) :=
    continuous_fst.prodMk (continuous_snd.mul continuous_const)
  intro P hp
  obtain ⟨_, ⟨F, hf, rfl⟩, hit⟩ := h ((cont.tendsto q).eventually hp)
  exact ⟨_, ⟨F, hf, Prod.ext rfl (mul_assoc _ p.2 B).symm⟩, hit⟩

lemma gen_near_pair (P : FrmLin → Prop) (prod : ∀ ⦃A B⦄, P A → P B → P (A * B))
    (near : ∀ᶠ A in 𝓝 1, A.Good → P A) {A : FrmLin} (h : A.Good) : P A := by
  have left : P (A.1, 1) := by
    refine gen_near (fun x => P (x, 1)) ?_ ?_ h.1
    · intro x y hx hy
      simpa only [Prod.mk_mul_mk, one_mul] using prod hx hy
    · exact ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually near).mono
        fun _ hi hx => hi ⟨hx, Pair.det_one⟩
  have right : P (1, A.2) := by
    refine gen_near (fun x => P (1, x)) ?_ ?_ h.2
    · intro x y hx hy
      simpa only [Prod.mk_mul_mk, one_mul] using prod hx hy
    · exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually near).mono
        fun _ hi hx => hi ⟨Pair.det_one, hx⟩
  simpa only [Prod.mk_mul_mk, one_mul, mul_one] using prod left right

def LocalReach (T : Setup) (R u : ℝ) : Prop :=
  ∀ p ∈ ballSet R 2, ∀ q ∈ ballSet R 2, Reach T u p q

lemma LocalReach.all (good : T.toStation.Good)
    (h : LocalReach T R u) (hp : p.Good) (sp : ‖p.1‖ ≤ R)
    (hq : q.Good) (sq : ‖q.1‖ ≤ R) : Reach T u p q := by
  have n : ‖(1 : FrmLin)‖ < 2 := by rw [norm_one]; norm_num
  have p₁ : (p.1, 1) ∈ ballSet R 2 := ⟨FrmLin.good_one, sp, n.le⟩
  have q₁ : (q.1, 1) ∈ ballSet R 2 := ⟨FrmLin.good_one, sq, n.le⟩
  have move : Reach T u (p.1, q.2) q := by
    simpa only [one_mul] using (h _ p₁ _ q₁).right q.2
  let P (A : FrmLin) := Reach T u (p.1, 1) (p.1, A)
  have mult {A B} (ha : P A) (hb : P B) : P (A * B) := by
    have ab := Reach.right ha B
    simp only [one_mul] at ab
    exact Reach.trans good hb ab
  have near : ∀ᶠ A in 𝓝 1, A.Good → P A := by
    filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds n)] with A b g
    exact h _ p₁ _ ⟨g, sp, b⟩
  have change := Reach.right (gen_near_pair P @mult near (hq.lin.mul hp.lin.adj)) p.2
  simp only [one_mul, mul_assoc, hp.lin.adj_mul, mul_one] at change
  exact change.trans good move

/-! ### Improving a coarse radius -/

def Coarse (T : Setup) (R u ε : ℝ) : Prop :=
  ∀ p ∈ ballSet R 2, ∀ q ∈ ballSet R 2, ∃ y, Strike T u p y ∧ dist y q < ε

lemma Coarse.improve {a ε : ℝ} (good : T.toStation.Good) (hd : 0 < δ)
    (corr : Corrector T R cost δ A u)
    (ha : a ∈ Set.Ioo 0 A) (he : δ⁻¹ * a ^ (5 / 2 : ℝ) < ε)
    (h : Coarse T R u (δ * a)) :
    Coarse T R u ε := by
  intro p hp q hq
  obtain ⟨p₀, hp₀, aim⟩ := corr a ha q hq
  obtain ⟨y, first, near⟩ := h p hp p₀ hp₀
  obtain ⟨F, s, err⟩ := aim y ⟨first.good hp.1, near.le⟩
  have last : Strike T u y ((F u).push y 0) :=
    ⟨F, s.scaled.mono (nhds_le_nhdsSet (mem_closedBall_self hd.le)), rfl⟩
  exact first.chain good last (isOpen_ball.mem_nhds (err.trans_lt he))

lemma bootstrap (hd : 0 < δ) (hA : 0 < A) :
    ∃ ε > 0, ∀ (T : Setup) (R u) (cost), T.toStation.Good →
      Corrector T R cost δ A u → Coarse T R u ε → LocalReach T R u := by
  have near : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      a ∈ Set.Ioo 0 A ∧ δ⁻¹ * a ^ (5 / 2 : ℝ) < δ * ((1 / 2) * a) := by
    have pos : 0 < δ * (δ * (1 / 2)) := by positivity
    filter_upwards [(nhdsGT_basis 0).mem_of_mem hA, eventually_round_cost pos] with a ha h
    rw [mul_assoc, mul_assoc] at h
    exact ⟨ha, (inv_mul_lt_iff₀ hd).mpr h⟩
  obtain ⟨b, hb, sub⟩ := (nhdsGT_basis 0).mem_iff.mp near
  obtain ⟨a, ha, hab⟩ := exists_between hb
  let w (n : ℕ) := (1 / 2 : ℝ) ^ n * a
  have small (n) : w n ∈ Set.Ioo 0 b := by
    refine ⟨mul_pos (by positivity) ha, lt_of_le_of_lt ?_ hab⟩
    exact mul_le_of_le_one_left ha.le (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨δ * w 0, mul_pos hd (small 0).1, ?_⟩
  intro T R u cost good corr coarse
  have all (n) : Coarse T R u (δ * w n) := by
    induction n with
    | zero => exact coarse
    | succ n ih =>
      rw [show w (n + 1) = 1 / 2 * w n by unfold w; rw [pow_succ', mul_assoc]]
      exact ih.improve good hd corr (sub (small n)).1 (sub (small n)).2
  have lim : Tendsto (fun n => δ * w n) atTop (𝓝 0) := by
    have pow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simpa only [zero_mul, mul_zero] using (pow.mul_const a).const_mul δ
  intro p hp q hq P ev
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp ev
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨y, s, d⟩ := all n p hp q hq
  exact ⟨y, s, sub (d.trans hn)⟩

/-! ### Coarse accuracy and assembly -/

lemma Input.coarse_near (h : Input S σs) {ε : ℝ} (he : 0 < ε)
    (hp : p.Good) (hq : q.Good)
    {n u b c} (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 1))
    (hb : Tendsto b l (𝓝 p)) (hc : Tendsto c l (𝓝 q)) :
    ∀ᶠ i in l, ∃ y, Strike (S.setup (σs (n i)) R) (u i) (b i) y ∧ dist y (c i) < ε := by
  have lim : Tendsto (fun x => x ⊚ p) (𝓝 (q ⊚ p.undo)) (𝓝 q) := by
    have t := Filter.Tendsto.frmAfter (continuous_id.tendsto (q ⊚ p.undo)) (tendsto_const_nhds (x := p))
    rwa [id_eq, after_assoc, hp.undo_after, after_neutral] at t
  obtain ⟨f, hf, hit⟩ := h.hit _ (hq.after hp.undo) (lim.eventually (ball_mem_nhds q he))
  obtain ⟨F', F, sh, a⟩ := hf.shadow (p.1, 0)
  obtain ⟨t, gen⟩ := shadow_near (p := p) (sh.reindex hn) hu hb
  rw [push_affine sh.diff (affine_center a)] at t
  filter_upwards [gen, (t.dist hc).eventually (gt_mem_nhds hit)] with i g near
    using ⟨_, ⟨F' (n i), g, rfl⟩, near⟩

lemma Input.coarse (h : Input S σs) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in atTop ×ˢ 𝓝 1, Coarse (S.setup (σs z.1) R) R z.2 ε := by
  have ev : ∀ᶠ z in atTop ×ˢ 𝓝 1, ∀ w ∈ ballSet R 2 ×ˢ ballSet R 2,
      ∃ y, Strike (S.setup (σs z.1) R) z.2 w.1 y ∧ dist y w.2 < ε := by
    have k := isCompact_ballSet R 2
    refine eventual_compact (k.prod k) fun w hw => ?_
    exact h.coarse_near he hw.1.1 hw.2.1 tendsto_fst.fst tendsto_fst.snd
      tendsto_snd.fst_nhds tendsto_snd.snd_nhds
  exact ev.mono fun _ hi p hp q hq => hi (p, q) ⟨hp, hq⟩

/-- Uniform corrections and arbitrary qualitative precision at finite spin. -/
theorem Input.frames (h : Input S σs) (hR : 0 < R) :
    ∀ᶠ n in atTop,
      Frame.Qual (S.setup (σs n) R) R ∧ Frame.Macro (S.setup (σs n) R) R := by
  obtain ⟨κ, δ, hd, A, hA, corr⟩ := h.corrector hR
  obtain ⟨ε, he, boot⟩ := bootstrap hd hA
  filter_upwards [corr.curry, (h.coarse (R := R) he).curry] with n corrections coarse
  refine ⟨?_, macro_of_corrector hd hA corrections⟩
  filter_upwards [corrections, coarse] with u cu coarse p hp sp q hq sq e pos
  have reach := (boot _ _ _ _ h.good cu coarse).all h.good hp sp hq sq
  obtain ⟨_, ⟨F, g, rfl⟩, hit⟩ := reach (ball_mem_nhds q pos)
  exact ⟨F, g, hit⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

public theorem proof : Spec :=
  fun h => ⟨h.twist, fun _ hR => h.frames hR, h.saddle⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density
