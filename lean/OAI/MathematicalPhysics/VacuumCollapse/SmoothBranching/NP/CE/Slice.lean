module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Calculus

/-!
# Normalized slices and commutation of wave equations

A normalized slice has spatial coordinates in a fixed compact domain Ω,
a ball at the vertex and an annulus at spatial infinity. We work out the commuted equation estimates
on a single normalized slice. The key trade uses tangency (null condition)
at the edge to control a two-derivative term by conormal derivatives of
the gradient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped TensorRing.Gen

open Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Chamber
variable (c : Chamber)

def low : Chamber → ℝ
  | .vertex => -1
  | .tail _ => 5/7

def high : Chamber → ℝ
  | .vertex => 1
  | .tail a => 1 / (0.4 - a)

def rim : Chamber → ℝ
  | .vertex => 1
  | .tail _ => 5/7

def Ω : Set (V 3) := rad ⁻¹' Icc c.low c.high

def U := c.slice c.sign

def X (x : V 3) := tx (c.sign + c.shift x) x

@[simp] lemma sp_X (x) : sp (c.X x) = x := sp_tx ..

@[simp] lemma X_zero (x) : c.X x 0 = c.sign + c.shift x := tx_zero ..

@[simp] lemma time_X (x) : c.time (c.X x) = c.sign := by simp [time]

lemma rim_pos : 0 < c.rim := by cases c <;> norm_num [rim]
lemma low_ne : c.low ≠ 0 := by cases c <;> norm_num [low]

variable {c} {a : ℝ} {x : V 3} {y : V 4}

lemma Valid.tail_pos (h : (tail a).Valid) : 0 < 0.4 - a := by linarith [h.2]

lemma Valid.low_high (hc : c.Valid) : c.low < c.high := by
  cases c with
  | vertex => norm_num [low, high]
  | tail a => exact (lt_div_iff₀ hc.tail_pos).mpr (by rw [low]; linarith [hc.1])

lemma Valid.rim_mem (h : c.Valid) : c.rim ∈ Icc c.low c.high := by
  cases c with
  | vertex => exact ⟨h.low_high.le, le_rfl⟩
  | tail _ => exact ⟨le_rfl, h.low_high.le⟩

lemma Valid.high_pos (h : c.Valid) : 0 < c.high := c.rim_pos.trans_le h.rim_mem.2

lemma depth_eq_one : c.depth y = 1 ↔ c.time y = c.sign := by
  rw [depth, ← c.sign_sq, sq, mul_right_inj' c.sign_ne]

lemma X_sp (hy : y ∈ c.U) : c.X (sp y) = y := by
  rw [X, ← hy.2, time, sub_add_cancel]
  exact tx_sp y

lemma X_mem (hc : c.Valid) : c.X x ∈ c.U ↔ x ∈ c.Ω := by
  simp only [U, slice, mem_inter_iff, mem_ofPred, time_X, and_true, Ω, mem_preimage, mem_Icc]
  cases c with
  | vertex =>
    simp [core, shift, sign, low, high, show -1 ≤ rad x by linarith [rad_nonneg x]]
  | tail a =>
    simp only [core, zone, mem_ofPred, sp_X, X_zero, shift, sign, low, high,
      le_div_iff₀ hc.tail_pos]
    rw [← sub_nonneg (b := -rad x), ← sub_nonneg (a := a * rad x),
      show -1 + 0.4 * rad x - -rad x = 1.4 * (rad x - 5/7) by ring,
      show a * rad x - (-1 + 0.4 * rad x) = 1 - rad x * (0.4 - a) by ring,
      mul_nonneg_iff_of_pos_left (by norm_num), sub_nonneg, sub_nonneg]
    exact and_iff_right_of_imp fun h => lt_of_lt_of_le (by norm_num) h.1

lemma sp_mem (hc : c.Valid) (hy : y ∈ c.U) : sp y ∈ c.Ω := by rw [← X_mem hc, X_sp hy]; exact hy

lemma edge_X (c : Chamber) (x) : c.edge (c.X x) = c.sign / c.rim * (c.rim - rad x) := by
  cases c <;> simp only [edge, X_zero, sp_X, sign, shift, rim] <;> ring

lemma edge_X_zero : c.edge (c.X x) = 0 ↔ rad x = c.rim := by
  rw [edge_X, mul_eq_zero, or_iff_right (div_ne_zero c.sign_ne c.rim_pos.ne'), sub_eq_zero, eq_comm]

lemma tail_nonzero (hx : x ∈ (tail a).Ω) : x ≠ 0 :=
  rad_pos_iff.mp ((by norm_num [low] : 0 < (tail a).low).trans_le hx.1)

lemma cd_shift (hx : x ∈ c.Ω) : ContDiffAt ℝ ∞ c.shift x := by
  cases c with
  | vertex => exact contDiffAt_const
  | tail a => exact contDiffAt_const.mul (contDiffAt_rad (tail_nonzero hx))

lemma cd_X (hx : x ∈ c.Ω) : ContDiffAt ℝ ∞ c.X x :=
  (contDiffAt_const.add (cd_shift hx)).tx contDiffAt_id

lemma diff_X (hx : x ∈ c.Ω) : DifferentiableAt ℝ c.X x := (cd_X hx).differentiableAt (by simp)

lemma cont_X (hx : x ∈ c.Ω) : ContinuousAt c.X x := (cd_X hx).continuousAt

lemma compact (c : Chamber) : IsCompact c.Ω :=
  (isCompact_closedBall 0 c.high).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun x hx => Metric.mem_closedBall.mpr ((dist_zero_right x).le.trans ((norm_le_rad x).trans hx.2)))

lemma meas (c : Chamber) : MeasurableSet c.Ω := c.compact.measurableSet

lemma Valid.compact_U (hc : c.Valid) : IsCompact c.U := by
  have he : c.U = c.X '' c.Ω := Set.Subset.antisymm
    (fun _ hy => ⟨_, sp_mem hc hy, X_sp hy⟩)
    (image_subset_iff.mpr fun _ hx => (X_mem hc).mpr hx)
  rw [he]
  exact c.compact.image_of_continuousOn (fun _ hx => (cont_X hx).continuousWithinAt)

lemma Valid.bound (hc : c.Valid) {y : Hy (V 4)} (hy : Ev (y ∈ c.U)) : ‖y‖ ≲ 1 := by
  obtain ⟨_, _, hn⟩ := hc.compact_U.exists_near hy
  exact hn.boundOne_norm

lemma depth_pos (hc : c.Valid) (hy : y ∈ c.core) : 0 < c.depth y := by
  cases c with
  | vertex => rw [vertex_depth]; exact hy.2
  | tail a => rw [tail_depth]; exact gap_pos (sub_pos.mp hc.tail_pos) hy

lemma core_smul {d : ℝ} (hd : 0 < d) (hy : y ∈ c.core) : d • y ∈ c.core := by
  cases c with
  | vertex =>
    simp only [core, mem_ofPred, sp_smul, rad_smul, abs_of_pos hd]
    exact ⟨mul_le_mul_of_nonneg_left hy.1 hd.le, mul_pos hd hy.2⟩
  | tail a => exact smul_mem_zone hd hy

lemma core_smul_iff {d : ℝ} (hd : 0 < d) : d • y ∈ c.core ↔ y ∈ c.core :=
  ⟨fun hy => inv_smul_smul₀ hd.ne' y ▸ core_smul (inv_pos.mpr hd) hy, core_smul hd⟩

lemma core_dense (hc : c.Valid) (hy : y ∈ c.core) : y ∈ closure (interior c.core) := by
  have h : ContinuousAt (fun t => tx t (sp y)) (y 0) :=
    (continuous_id.tx continuous_const).continuousAt
  have h₁ : Continuous (fun z : V 4 => z 0) := continuous_apply 0
  have h₂ : Continuous (fun z : V 4 => rad (sp z)) := continuous_rad.comp continuous_sp
  rw [← tx_sp y]
  cases c with
  | vertex =>
    have hc' : y 0 ∈ closure (Ioi (rad (sp y))) := by rw [closure_Ioi]; exact hy.1
    have he := mem_closure_image h hc'
    refine closure_mono ?_ he
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have o := isOpen_lt h₂ h₁
    refine mem_of_superset (o.mem_nhds (by simpa using ht)) fun z hz => ?_
    exact ⟨le_of_lt hz, (rad_nonneg _).trans_lt hz⟩
  | tail a =>
    have lt : -rad (sp y) < a * rad (sp y) :=
      (neg_neg_of_pos hy.1).trans (mul_pos hc.1 hy.1)
    have hc' : y 0 ∈ closure (Ioo (-rad (sp y)) (a * rad (sp y))) := by
      rw [closure_Ioo lt.ne]; exact hy.2
    have he := mem_closure_image h hc'
    refine closure_mono ?_ he
    rintro _ ⟨t, ht, rfl⟩
    have o : IsOpen {z : V 4 | 0 < rad (sp z) ∧ -rad (sp z) < z 0 ∧ z 0 < a * rad (sp z)} :=
      (isOpen_lt continuous_const h₂).inter ((isOpen_lt h₂.neg h₁).inter
        (isOpen_lt h₁ (continuous_const.mul h₂)))
    refine interior_maximal ?_ o ⟨by simpa using hy.1, by simpa using ht⟩
    exact fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩

lemma core_edge (hc : c.Valid) (hs : sp y ≠ 0) (he : c.edge y = 0) : y ∈ c.core := by
  have hp := rad_pos_iff.mpr hs
  cases c with
  | vertex =>
    simp [edge, sign, sub_eq_zero] at he
    exact ⟨he.ge, hp.trans_le he.ge⟩
  | tail a =>
    rw [edge, sign, neg_one_mul, sub_eq_zero] at he
    exact ⟨hp, he.ge, he.le.trans ((neg_neg_of_pos hp).trans (mul_pos hc.1 hp)).le⟩

end Chamber

namespace Run
open Chamber

variable {c : Chamber} {r : Run} {y : V 4}

/-- Approximate along a ray by points at interior times. -/
lemma ray (hc : c.Valid) (hr : r.lo < r.hi) (hy : y ∈ r.region c) :
    ∃ᶠ z in 𝓝 y, z ∈ r.region c ∧ c.time z ∈ Ioo r.lo r.hi ∧ (c.edge y = 0 → c.edge z = 0) := by
  have hn : c.time y ≠ 0 := right_ne_zero_of_mul (depth_pos hc hy.1).ne'
  have ht : Tendsto (· / c.time y) (𝓝 (c.time y)) (𝓝 1) := by
    simpa only [div_self hn] using (continuousAt_id' (y := c.time y)).tendsto.div_const (c.time y)
  have hs : Tendsto (fun t => (t / c.time y) • y) (𝓝 (c.time y)) (𝓝 y) := by
    simpa using ht.smul (tendsto_const_nhds (x := y))
  have hf : ∃ᶠ t in 𝓝 (c.time y), t ∈ Ioo r.lo r.hi := by
    rw [← mem_closure_iff_frequently, closure_Ioo hr.ne]; exact hy.2
  apply hs.frequently
  refine (hf.and_eventually (ht.eventually (lt_mem_nhds zero_lt_one))).mono ?_
  rintro t ⟨ht, hp⟩
  have hp : 0 < t / c.time y := hp
  rw [c.time_smul hp.le, div_mul_cancel₀ _ hn, c.edge_smul hp.le]
  refine ⟨⟨core_smul hp hy.1, ?_⟩, ht, fun he => by rw [he, mul_zero]⟩
  rw [mem_ofPred, c.time_smul hp.le, div_mul_cancel₀ _ hn]
  exact Ioo_subset_Icc_self ht

lemma near_time (hy : c.time y ∈ Ioo r.lo r.hi) :
    ∀ᶠ z in 𝓝 y, c.time z ∈ Icc r.lo r.hi :=
  (c.continuous_time.continuousAt.eventually (isOpen_Ioo.eventually_mem hy)).mono
    (fun _ h => Ioo_subset_Icc_self h)

lemma dense (hc : c.Valid) (hr : r.lo < r.hi) (hy : y ∈ r.region c) :
    y ∈ closure (interior (r.region c)) := by
  rw [← closure_closure, mem_closure_iff_frequently]
  refine (ray hc hr hy).mono fun z hz => ?_
  have ht := (near_time hz.2.1).eventually_nhds
  rw [mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp (core_dense hc hz.1.1)).and_eventually ht).mono
    fun w hw => mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp hw.1) hw.2)

/-- Smooth germ vanishing on the edge of the region. -/
def Vanishes (c : Chamber) (r : Run) (f : V 4 → ℝ) : Prop :=
  ∀ y ∈ r.region c, c.edge y = 0 → ContDiffAt ℝ ∞ f y ∧ f y = 0

variable {f : V 4 → ℝ}

lemma Vanishes.grad_eq (hc : c.Valid) (hr : r.lo < r.hi) (hy : y ∈ r.region c)
    (he : c.edge y = 0) (h : Vanishes c r f) :
    grad f y = pd 0 f y • grad c.edge y := by
  have hs := core_sp hy.1 he
  have hf := (h y hy he).1
  have hi : ∞ + 1 ≤ (∞ : ℕ∞ω) := le_rfl
  refine tendsto_nhds_unique_of_frequently_eq (hf.grad hi).continuousAt
    ((hf.pd 0 hi).continuousAt.smul ((c.cd_edge hs).grad hi).continuousAt) ?_
  refine (ray hc hr hy).mono fun z hz => ?_
  have he := hz.2.2 he
  have hs := core_sp hz.1.1 he
  apply grad_of_zero hs he ((h z hz.1 he).1.differentiableAt (by simp))
  filter_upwards [near_time hz.2.1, continuous_sp.continuousAt.eventually_ne hs] with w ht hs he
  exact (h w ⟨core_edge hc hs he, ht⟩ he).2

lemma Vanishes.z (hc : c.Valid) (hr : r.lo < r.hi) (h : Vanishes c r f) (a) :
    Vanishes c r (Z a f) := by
  intro y hy he
  refine ⟨cd_Z' (h y hy he).1 _, ?_⟩
  rw [Z, ← grad_dot, h.grad_eq hc hr hy he, smul_dotProduct, tangent (core_sp hy.1 he) he,
    smul_zero]

end Run

/-! ## Compatibility through all conormal fields -/

lemma pds_Z {y : V 4} {f : V 4 → ℝ} (hf : ContDiffAt ℝ ∞ f y) (a i l) :
    pds l (pd i (Z a f)) y = pds l (Z a (pd i f)) y +
      ∑ j, col a i j • pds l (pd j f) y := by
  let q j := col a i j • pd j f
  have hq (j) : ContDiffAt ℝ l.length (q j) y :=
    contDiffAt_const.smul ((hf.pd j (m := ∞) le_rfl).of_le top_le)
  have he : pd i (Z a f) =ᶠ[𝓝 y] Z a (pd i f) + ∑ j, q j := by
    filter_upwards [(hf.of_le (show 2 ≤ ∞ by decide)).eventually (by simp)] with z hz
    rw [pd_Z hz, Pi.add_apply, Finset.sum_apply]
    rfl
  have ht : ContDiffAt ℝ l.length (∑ j, q j) y := by
    rw [show (∑ j, q j) = fun z => ∑ j, q j z by ext; rw [Finset.sum_apply]]
    exact ContDiffAt.sum (fun j _ => hq j)
  rw [(he.pds l).self_of_nhds, pds_add
    ((cd_Z' (hf.pd i le_rfl) a).of_le top_le) ht,
    pds_sum (fun j _ => hq j)]
  simp only [q, pds_const_smul]

lemma pds_Z_congr {y : V 4} {f g : V 4 → ℝ} {a l}
    (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y)
    (he : ∀ k : List I, k.length = l.length → pds k f y = pds k g y)
    (hz : Z a (pds l f) y = Z a (pds l g) y) :
    pds l (Z a f) y = pds l (Z a g) y := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => exact hz
  | append_singleton l i ih =>
    have he' (j : I) (k : List I) (hk : k.length = l.length) :
        pds k (pd j f) y = pds k (pd j g) y := by
      simpa only [pds_append, pds_cons, pds_nil] using he (k ++ [j]) (by simp [hk])
    simp only [pds_append, pds_cons, pds_nil] at hz ⊢
    rw [pds_Z hf, pds_Z hg, ih (hf.pd i le_rfl) (hg.pd i le_rfl) (he' i) hz]
    simp only [he' _ _ rfl]

lemma cd_pds {y : V 4} {f : V 4 → ℝ} (hf : ContDiffAt ℝ ∞ f y) (l) :
    ContDiffAt ℝ ∞ (pds l f) y := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact ih.pd i le_rfl

lemma cd_slot {u : WField} {y} (hu : ContDiffAt ℝ ∞ u y) (i) :
    ContDiffAt ℝ ∞ (compSlot u i) y := contDiffAt_pi.mp hu i

namespace Run

variable {c : Chamber} {r : Run}

/-- Agreement of normal and lower derivatives through two translations on the edge. -/
def Match (c : Chamber) (r : Run) (f g : V 4 → ℝ) : Prop :=
  ∀ y ∈ r.region c, c.edge y = 0 → ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ g y ∧
    ∀ l : List I, l.length ≤ 2 → pds l f y = pds l g y

variable {f g : V 4 → ℝ}

lemma Match.vanishes (h : Match c r f g) {l : List I} (hl : l.length ≤ 2) :
    Vanishes c r (pds l f - pds l g) := by
  intro y hy he
  obtain ⟨hf, hg, hd⟩ := h y hy he
  exact ⟨(cd_pds hf _).sub (cd_pds hg _), sub_eq_zero.mpr (hd _ hl)⟩

lemma Match.z (h : Match c r f g) (hc : c.Valid) (hr : r.lo < r.hi) (a) :
    Match c r (Z a f) (Z a g) := by
  intro y hy he
  obtain ⟨hf, hg, hd⟩ := h y hy he
  refine ⟨cd_Z' hf _, cd_Z' hg _, fun l hl => pds_Z_congr hf hg
    (fun k hk => hd _ (hk.trans_le hl)) ?_⟩
  have hz := ((h.vanishes hl).z hc hr a y hy he).2
  rw [Z, fderiv_sub ((cd_pds hf l).differentiableAt (by simp))
    ((cd_pds hg l).differentiableAt (by simp))] at hz
  exact sub_eq_zero.mp hz

protected lemma Match.word (h : Match c r f g) (hc : c.Valid) (hr : r.lo < r.hi) (w) :
    Match c r (word w f) (word w g) := by
  induction w generalizing f g with
  | nil => exact h
  | cons a _ ih => exact ih (h.z hc hr a)

lemma Good.match_word (h : r.Good c) (hc : c.Valid) (hr : r.lo < r.hi) (i w) :
    Match c r (word w (compSlot r.u i)) (word w (compSlot r.v i)) := by
  refine Match.word ?_ hc hr w
  intro y hy he
  have hu := (h.smooth y hy).1
  obtain ⟨hv, ht⟩ := h.trace y hy he
  refine ⟨cd_slot hu _, cd_slot hv _, fun l hl => ?_⟩
  unfold compSlot
  rw [pds_apply (hu.of_le top_le), pds_apply (hv.of_le top_le), ht _ hl]

lemma word_tip (hf : ContDiffAt ℝ ∞ f 0) {n : ℕ}
    (hf' : ∀ l : List I, l.length = n → pds l f 0 = 0) (w : List Gen) :
    ∀ l : List I, l.length = n → pds l (word w f) 0 = 0 := by
  induction w generalizing f with
  | nil => exact hf'
  | cons a _ ih =>
    refine ih (cd_Z' hf a) ?_
    intro l hl
    have he (k : List I) (hk : k.length = l.length) :
        pds k f 0 = pds k 0 0 := by rw [hf' _ (hk.trans hl), pds_zero]
    have hz : Z a (0 : V 4 → ℝ) = 0 := by ext; simp [Z]
    rw [pds_Z_congr (g := 0) hf contDiffAt_const he, hz, pds_zero]
    simp only [Z, show vec a 0 = 0 from (vecL a).map_zero, map_zero]

lemma Vertex.word_tip (h : r.Vertex) (i : Slot) (w) (l : List I)
    (hl : l.length + (grade i).val < 4) :
    pds l (word w (compSlot r.u i)) 0 = 0 := by
  refine Run.word_tip (cd_slot h.1 i) ?_ w l rfl
  intro k hk
  unfold compSlot
  rw [pds_apply (h.1.of_le top_le)]
  exact h.2.2.2 _ _ (hk.symm ▸ hl)

end Run

/-! ## Division by the cone polynomial, estimated along one slice -/

namespace Chamber
variable {c : Chamber}

lemma direction (x : V 3) : ∃ v, rad v = 1 ∧ rad x • v = x := by
  by_cases h : x = 0
  · obtain ⟨y, hy⟩ := exists_ne (0 : V 3)
    exact ⟨_, rad_dir hy, by simp [h]⟩
  exact ⟨_, rad_dir h, rad_smul_dir x⟩

lemma radial {f : V 4 → ℝ} (hc : c.Valid)
    (hf : ∀ y ∈ c.U, DifferentiableAt ℝ f y)
    (hz : ∀ y ∈ c.U, c.edge y = 0 → f y = 0)
    {x : V 3} (hx : x ∈ c.Ω) :
    ∃ z v, z ∈ c.Ω ∧ rad v = 1 ∧
      f (c.X x) = (rad x - c.rim) * fderiv ℝ f (c.X z) (fderiv ℝ c.X z v) := by
  obtain ⟨v, hv, he⟩ := direction x
  let r (t : ℝ) := c.rim + (rad x - c.rim) * t
  let p t := r t • v
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ c.Ω := by
    have h : r t ∈ uIcc c.rim (rad x) := by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨t, ht, by simp [r, mul_comm]⟩
    have hr : 0 ≤ r t := (le_min c.rim_pos.le (rad_nonneg x)).trans h.1
    rw [Ω, mem_preimage, show rad (p t) = r t by unfold p; rw [rad_smul, hv, abs_of_nonneg hr, mul_one]]
    exact uIcc_subset_Icc hc.rim_mem hx h
  let g := f ∘ c.X ∘ p
  let D t := (rad x - c.rim) * fderiv ℝ f (c.X (p t)) (fderiv ℝ c.X (p t) v)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (D t) t := by
    have hr : HasDerivAt r (rad x - c.rim) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (rad x - c.rim)).const_add c.rim
    have h := (hf _ ((X_mem hc).mpr (hp t ht))).hasFDerivAt.comp_hasDerivAt t
      ((diff_X (hp t ht)).hasFDerivAt.comp_hasDerivAt t (hr.smul_const v))
    simpa using h
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope g D zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have gz : g 0 = 0 := hz _ ((X_mem hc).mpr (hp _ (left_mem_Icc.mpr zero_le_one)))
    (edge_X_zero.mpr (by simp [p, r, rad_smul, hv, c.rim_pos.le]))
  have ge : g 1 = f (c.X x) := by simp [g, p, r, he]
  rw [gz, ge, sub_zero, sub_zero, div_one] at h
  exact ⟨_, _, hp t (Ioo_subset_Icc_self ht), hv, h.symm⟩

variable {y : Hy (V 4)}

lemma radial_size (hc : c.Valid) (hy : Ev (y ∈ c.U)) : rad (sp y) - c.rim ≲ quad y := by
  obtain ⟨y₀, hy₀, hn⟩ := hc.compact_U.exists_near hy
  have cont : Continuous c.other :=
    ((continuous_apply _).add (continuous_const.mul (continuous_rad.comp continuous_sp))).neg
  have hs : 1 ≲ -(c.sign / c.rim) * c.other y :=
    (((Near.const _).mul (hn.map_nhds cont.continuousAt)).orderOne (mul_ne_zero
      (neg_ne_zero.mpr (div_ne_zero c.sign_ne c.rim_pos.ne')) (other_ne hc hy₀.1))).2
  refine ((Bound.refl (rad (sp y) - c.rim)).mul hs).congr (.of_forall (mul_one _)) ?_
  filter_upwards [hy] with _ hy
  have h := edge_X c (sp y)
  rw [X_sp hy] at h
  rw [c.quad_eq, h]
  ring

lemma division (hc : c.Valid) {f : Hy (V 4 → ℝ)} {s : Hy ℝ}
    (hf : Ev (∀ y ∈ c.U, DifferentiableAt ℝ f y))
    (hz : Ev (∀ y ∈ c.U, c.edge y = 0 → f y = 0))
    (hd : ∀ z : Hy (V 4), Ev (z ∈ c.U) → ∀ i, pd i f z ≲ s)
    (hy : Ev (y ∈ c.U)) :
    f y ≲ s * quad y := by
  have h : Ev (∃ z v, z ∈ c.Ω ∧ rad v = 1 ∧
      f y = (rad (sp y) - c.rim) * fderiv ℝ f (c.X z) (fderiv ℝ c.X z v)) := by
    filter_upwards [hf, hz, hy] with _ hf hz hy
    simpa only [X_sp hy] using radial hc hf hz (sp_mem hc hy)
  obtain ⟨z, h⟩ := ev_exists.mp h
  obtain ⟨v, h⟩ := ev_exists.mp h
  obtain ⟨hz, h⟩ := ev_and.mp h
  obtain ⟨hv, he⟩ := ev_and.mp h
  obtain ⟨z₀, hz₀, nz⟩ := c.compact.exists_near hz
  have bv : Ev (v ∈ Metric.closedBall 0 1) := by
    filter_upwards [hv] with _ hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad _).trans_eq hv
  obtain ⟨v₀, -, nv⟩ := (isCompact_closedBall _ _).exists_near bv
  have nw := (nz.map_nhds ((cd_X hz₀).continuousAt_fderiv (by simp))).clm_apply nv
  have hD : fderiv ℝ f (c.X z) (fderiv ℝ c.X z v) ≲ s := by
    simp only [← grad_dot, dotProduct]
    refine Bound.sum fun i _ => ?_
    simpa only [mul_one, grad] using
      (hd (c.X z) (hz.mono fun h => (X_mem hc).mpr h) i).mul (nw.apply i).boundOne
  exact ((radial_size hc hy).mul hD).congr (he.mono fun h => h.symm)
    (.of_forall (mul_comm _ _))

end Chamber

/-! ## Dilation of a run -/

def scaleFn (d : ℝ) (k : ℕ) (f : V 4 → ℝ) := d ^ k • zoom d f

lemma scaleFn_apply (d k f x) : scaleFn d k f x = d ^ k * f (d • x) := rfl

lemma Z_scale (a d k f) : Z a (scaleFn d k f) = scaleFn d k (Z a f) := by
  ext x
  rw [scaleFn_apply, Z, Z]
  unfold scaleFn zoom
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
    show vec a (d • x) = d • vec a x from (vecL a).map_smul d x, map_smul]
  rfl

lemma word_scale (w d k f) : word w (scaleFn d k f) = scaleFn d k (word w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons a _ ih => rw [word, word, Z_scale, ih]

lemma pd_scale (i d k f) : pd i (scaleFn d k f) = scaleFn d (k + 1) (pd i f) := by
  ext x
  rw [scaleFn_apply, pow_succ, mul_assoc]
  unfold scaleFn zoom
  rw [pd_const_smul, pd, fderiv_comp_smul]
  rfl

lemma pds_scale (l d k f) :
    pds l (scaleFn d k f) = scaleFn d (k+l.length) (pds l f) := by
  induction l with
  | nil => rfl
  | cons i _ ih => rw [pds_cons, pds_cons, ih, pd_scale]; rfl

lemma grad_scale (d k f x) :
    grad (scaleFn d k f) x = d ^ (k + 1) • grad f (d • x) := by
  ext i; rw [grad, pd_scale]; rfl

lemma slot_zoom (u i d) : compSlot (zoomW d u) i = scaleFn d (grade i).val (compSlot u i) :=
  rfl

lemma cd_zoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    {x} {d : ℝ} (hf : ContDiffAt ℝ ∞ f (d • x)) :
    ContDiffAt ℝ ∞ (zoom d f) x := hf.comp x ((contDiffAt_const (c := d)).smul (contDiffAt_id (x := x)))

lemma cd_zoomW {u : WField} {d : ℝ} {x} (hu : ContDiffAt ℝ ∞ u (d • x)) :
    ContDiffAt ℝ ∞ (zoomW d u) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_const.mul (cd_zoom (cd_slot hu i))

lemma pds_zoomW {u : WField} {d : ℝ} {x} (hu : ContDiffAt ℝ ∞ u (d • x)) (l i) :
    pds l (zoomW d u) x i = d ^ ((grade i).val + l.length) * pds l u (d • x) i := by
  rw [← pds_apply ((cd_zoomW hu).of_le top_le), ← pds_apply (hu.of_le top_le)]
  change pds _ (compSlot (zoomW d u) i) _ = _
  rw [slot_zoom, pds_scale]; rfl

namespace Run

def scale (r : Run) (d : ℝ) : Run where
  lo := r.lo / d
  hi := r.hi / d
  u := zoomW d r.u
  g := zoom d r.g
  v := zoomW d r.v

open Chamber

variable {c : Chamber} {r : Run} {d : ℝ} {x : V 4}

lemma scale_region (hd : 0 < d) : x ∈ (r.scale d).region c ↔ d • x ∈ r.region c := by
  simp only [region, scale, mem_inter_iff, mem_ofPred, core_smul_iff hd, c.time_smul hd.le,
    mem_Icc, div_le_iff₀ hd, le_div_iff₀ hd, mul_comm d]

protected lemma Good.scale (h : r.Good c) (hd : 0 < d) : (r.scale d).Good c where
  smooth x hx :=
    let hs := h.smooth _ ((scale_region hd).mp hx)
    ⟨cd_zoomW hs.1, cd_zoom hs.2⟩
  symm x := h.symm (d • x)
  sliced _ hx := h.sliced _ ((scale_region hd).mp hx)
  null x hx he := by
    have hn := h.null _ ((scale_region hd).mp hx) (by rw [c.edge_smul hd.le, he, mul_zero])
    rw [Matrix.mulVec_smul, bil_smul_left, bil_smul_right] at hn
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hd.ne')).resolve_left hd.ne'
  trace x hx he := by
    have hz := (scale_region hd).mp hx
    obtain ⟨hv, ht⟩ := h.trace _ hz (by rw [c.edge_smul hd.le, he, mul_zero])
    refine ⟨cd_zoomW hv, fun l hl => funext fun i => ?_⟩
    simp only [scale, pds_zoomW hv, pds_zoomW (h.smooth _ hz).1, ht l hl]

structure Normalized (r : Run) (c : Chamber) : Prop extends r.Good c where
  long : r.lo < r.hi
  level : c.sign ∈ Icc r.lo r.hi

lemma Normalized.mem (h : r.Normalized c) (hx : x ∈ c.U) : x ∈ r.region c :=
  ⟨hx.1, (show _ ∈ Icc _ _ from hx.2.symm ▸ h.level)⟩

def Time (r : Run) (c : Chamber) (d : ℝ) : Prop :=
  0 < d ∧ d * c.sign ∈ Icc r.lo r.hi

lemma Time.mem (hd : r.Time c d) (hx : x ∈ c.U) : d • x ∈ r.region c := by
  refine ⟨core_smul hd.1 hx.1, ?_⟩
  rw [mem_ofPred, c.time_smul hd.1.le, hx.2]
  exact hd.2

lemma Good.normalized (h : r.Good c) (hl : r.lo < r.hi) (hd : r.Time c d) :
    (r.scale d).Normalized c := by
  refine ⟨h.scale hd.1, (div_lt_div_iff_of_pos_right hd.1).mpr hl, ?_⟩
  simpa only [mem_Icc, Run.scale, div_le_iff₀ hd.1, le_div_iff₀ hd.1, mul_comm _ d] using hd.2

def principal (r : Run) (x : V 4) := (r.g x)⁻¹

end Run

open Chamber

/-- Input hypotheses in normalized coordinates at one scale, including
scaled equation profiles. -/
structure Batch (s : Scale) (r : Hy Run) : Prop where
  valid : s.c.Valid
  amp : Ev (0 < s.H)
  good : Ev (r.Normalized s.c)
  shadow (x : Hy (V 4)) : Ev (x ∈ s.c.U) →
    ∃ g, s.c.Hyperbolic g ∧ Near (𝓝 g) (r.g x)
  trace (x : Hy (V 4)) : Ev (x ∈ s.c.U) → Ev (s.c.edge x = 0) →
    AllJetAt .base s.force r.v x
  model (x : Hy (V 4)) : Ev (x ∈ s.c.U) →
    ∃ D : Hy (Set (V 4)), Ev (x ∈ closure (interior D)) ∧
      HasModel D r.u r.g x s.d s.force

lemma Batch.inflate {s : Scale} {r : Hy Run} (h : Batch s r)
    (R : Rent) (hp : Ev (0 < R.ρ)) : Batch (s.inflate R) r :=
  ⟨h.valid, (hp.and h.amp).mono fun h => mul_pos h.1 h.2,
    h.good, h.shadow, h.trace, h.model⟩

lemma point_iff {c : Chamber} {r : Hy Run} {d : Hy ℝ} {x : Hy (V 4)} :
    Point c r d x ↔ Ev (r.Time c d) ∧ Ev (x ∈ c.U) := by
  rw [← ev_and]
  constructor
  · intro h
    filter_upwards [h] with _ hd
    obtain ⟨hp, ⟨hm, ht⟩, he⟩ := hd
    rw [depth_eq_one] at he
    rw [mem_ofPred, c.time_smul hp.le, he] at ht
    exact ⟨⟨hp, ht⟩, (core_smul_iff hp).mp hm, he⟩
  · exact fun h => h.mono fun hx => ⟨hx.1.1, hx.1.mem hx.2, depth_eq_one.mpr hx.2.2⟩

lemma Input.batch {r : Hy Run} (s : Scale)
    (h : Input s.c r s.ε) (ha : Ev (0 < s.H))
    (hl : Ev (r.lo < r.hi)) (ht : Ev (r.Time s.c s.d)) :
    Batch s (r.scale s.d) := by
  have good : Ev ((r.scale s.d).Normalized s.c) := by
    filter_upwards [h.good, hl, ht] with _ hr hl ht using hr.normalized hl ht
  refine ⟨h.valid, ha, good, ?_, fun x hx => h.trace _ x (point_iff.mpr ⟨ht, hx⟩), ?_⟩
  · intro x hx
    exact h.shadow_g (s.d • x) ((ev_and.mpr ⟨ht, hx⟩).mono fun hx => hx.1.mem hx.2)
  · intro x hx
    refine ⟨_, ?_, h.model _ x (point_iff.mpr ⟨ht, hx⟩)⟩
    filter_upwards [good, s.pos, hx] with _ hg hp hx
    have he : (r.scale s.d).region s.c = {y | s.d • y ∈ r.region s.c} :=
      Set.ext (fun _ => Run.scale_region hp)
    rw [← he]
    exact Run.dense h.valid hg.long (hg.mem hx)

/-! ## Commutation identities -/

def A (a : Gen) : Mat 4 4 := Matrix.of fun i j => col a j i

def correction (a : Gen) (b : Mat 4 4) : Mat 4 4 :=
  (2 * factor a) • b - (A a * b + b * (A a)ᵀ)

def fixL (a : Gen) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  let L : Mat 4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := correction a
      map_add' := by intros; simp only [correction, mul_add, add_mul, smul_add]; abel
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply, correction, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
        rw [smul_comm _ r] }
  L.toContinuousLinearMap

/-- Adjusted Lie derivative. -/
def twist (a : Gen) (b : BField) (x : V 4) : Mat 4 4 :=
  Z a b x + correction a (b x)

lemma A_lorentz (a) : eta 4 * A a + (A a)ᵀ * eta 4 = (2 * factor a) • eta 4 := by
  ext i j
  have he (k l) : eta 4 k l = eta 4 l k := (isSymm_eta _).apply l k
  rcases a with _ | ⟨u, v⟩ <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      A, Matrix.of_apply, col, vec, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
      normal, Matrix.mulVec, dotProduct, factor] <;> tensor_ring! [he]

lemma correction_eta (a) : correction a (eta 4) = 0 := by
  have h := congrArg (fun m => eta 4 * m * eta 4) (A_lorentz a)
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h
  rw [← mul_assoc, eta_mul_eta, one_mul, mul_assoc, mul_assoc, eta_mul_eta, mul_one, one_mul] at h
  exact sub_eq_zero.mpr h.symm

lemma A_vec (a x) : A a *ᵥ x = vec a x := by
  have h : x = ∑ i, x i • Pi.single i 1 := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  ext j
  conv_rhs =>
    change vecL a x j
    rw [h, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma Z_normal (a x) :
    Z a normal x = (2 * factor a) • normal x - (A a)ᵀ *ᵥ normal x := by
  have h := congrArg (· *ᵥ x) (A_lorentz a)
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, A_vec, Matrix.smul_mulVec] at h
  rw [eq_sub_iff_add_eq, Z, show fderiv ℝ normal x = normalL from normalL.fderiv]
  exact h

def pair (b : BField) (h : I → I → V 4 → ℝ) (x : V 4) :=
  ∑ i, ∑ j, b x i j * h i j x

section
variable {b : BField} {x : V 4}

def entry (i j : I) := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma D_pair {h : I → I → V 4 → ℝ}
    (hb : DifferentiableAt ℝ b x) (hh : ∀ i j, DifferentiableAt ℝ (h i j) x) (v : V 4) :
    fderiv ℝ (pair b h) x v =
      ∑ i, ∑ j, ((fderiv ℝ b x v) i j * h i j x + b x i j * fderiv ℝ (h i j) x v) := by
  change fderiv ℝ (fun y => ∑ i, ∑ j, ((entry i j) ∘ b) y * h i j y) x v = _
  have hd i j := (entry i j).differentiableAt.comp x hb
  have hp i j := (hd i j).fun_mul (hh i j)
  rw [fderiv_fun_sum, sum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_sum (fun j _ => hp i j), sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_fun_mul (hd i j) (hh i j), fderiv_comp _ (entry i j).differentiableAt hb,
      (entry i j).fderiv, add_comm, add_apply,
      smul_apply, smul_eq_mul, mul_comm]
    rfl
  · exact fun i _ => DifferentiableAt.fun_sum (fun j _ => hp i j)

lemma Z_pair {h t : I → I → V 4 → ℝ} (hb : DifferentiableAt ℝ b x)
    (hh : ∀ i j, DifferentiableAt ℝ (h i j) x) (a)
    (rule : ∀ i j, Z a (h i j) x = t i j x -
      (∑ k, col a i k * h k j x) - ∑ k, col a j k * h i k x) :
    Z a (pair b h) x =
      pair b t x + pair (twist a b) h x - (2 * factor a) * pair b h x := by
  rw [Z, D_pair hb hh]
  unfold Z at rule
  simp only [Z, rule, pair, twist, correction, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, A, Matrix.of_apply]
  tensor_ring!

def H (f : V 4 → ℝ) (i j : I) := pd i (pd j f)

lemma box_eq (b f) : box b f = pair b (H f) := rfl

variable {f : V 4 → ℝ}
lemma diff_H (hf : ContDiffAt ℝ 3 f x) (i j) : DifferentiableAt ℝ (H f i j) x :=
  ((hf.pd j (m := 2) le_rfl).pd i (m := 1) le_rfl).differentiableAt one_ne_zero

lemma pd_H (hf : ContDiffAt ℝ 3 f x) (i j k) :
    pd k (H f i j) x = H (pd k f) i j x := by
  have he : pd k (pd j f) =ᶠ[𝓝 x] pd j (pd k f) :=
    ((hf.of_le (show 2 ≤ (3:ℕ∞ω) by decide)).eventually (by simp)).mono fun _ hy => pd_comm hy k j
  unfold H
  rw [pd_comm (hf.pd j le_rfl)]
  exact he.pd_eq

lemma pd_box (hf : ContDiffAt ℝ 3 f x) (hb : DifferentiableAt ℝ b x) (k) :
    pd k (box b f) x = box (pd k b) f x + box b (pd k f) x := by
  rw [box_eq, pd, D_pair hb (diff_H hf)]
  change ∑ i, ∑ j, (pd k b x i j * H f i j x + b x i j * pd k (H f i j) x) = _
  simp only [pd_H hf, Finset.sum_add_distrib]
  rfl

lemma Z_H (hf : ContDiffAt ℝ 3 f x) (a i j) :
    Z a (H f i j) x = H (Z a f) i j x -
      (∑ k, col a i k * H f k j x) - ∑ k, col a j k * H f i k x := by
  unfold H
  have he : pd j (Z a f) =ᶠ[𝓝 x] Z a (pd j f) + ∑ k, col a j k • pd k f := by
    filter_upwards [(hf.of_le (show 2 ≤ (3:ℕ∞ω) by decide)).eventually (by simp)] with y hy
    rw [pd_Z hy, Pi.add_apply, Finset.sum_apply]
    rfl
  have hf' j := hf.pd j (m := 2) le_rfl
  have hd := (cd_Z (hf' j) (m := 1) le_rfl a).differentiableAt one_ne_zero
  have hp k := ((hf' k).differentiableAt (by decide)).const_smul (col a j k)
  rw [he.pd_eq, pd_add hd (DifferentiableAt.sum (fun k _ => hp k)),
    pd_sum (fun k _ => hp k), pd_Z (hf' j)]
  simp only [pd_const_smul, smul_eq_mul]
  abel

lemma Z_box (hf : ContDiffAt ℝ 3 f x) (hb : DifferentiableAt ℝ b x) (a) :
    Z a (box b f) x =
      box b (Z a f) x + box (twist a b) f x - (2 * factor a) * box b f x :=
  Z_pair hb (diff_H hf) a (Z_H hf a)

def nn (i j : I) (y : V 4) := normal y i * normal y j

lemma cd_nn (i j) : ContDiff ℝ ∞ (nn i j) :=
  (contDiff_pi.mp cd_normal i).mul (contDiff_pi.mp cd_normal j)

lemma Z_nn (a i j) :
    Z a (nn i j) x = 4 * factor a * nn i j x -
      (∑ k, col a i k * nn k j x) - ∑ k, col a j k * nn i k x := by
  have hd : DifferentiableAt ℝ normal x := cd_normal.contDiffAt.differentiableAt (by simp)
  have h := differentiableAt_pi.mp hd
  unfold Z nn
  rw [fderiv_fun_mul (h i) (h j), fderiv_apply hd, fderiv_apply hd]
  change normal x i * Z a normal x j + normal x j * Z a normal x i = _
  rw [Z_normal]
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    A, Matrix.of_apply]
  tensor_ring

lemma pair_nn (b x) : pair b nn x = bil (b x) (normal x) (normal x) := by
  unfold bil pair nn Matrix.mulVec dotProduct
  tensor_ring

lemma twist_nn (hb : DifferentiableAt ℝ b x) (a) :
    pair (twist a b) nn x = Z a (pair b nn) x - (2 * factor a) * pair b nn x := by
  have hd i j : DifferentiableAt ℝ (nn i j) x :=
    (cd_nn i j).differentiable (by simp) x
  rw [Z_pair (t := fun i j y => 4 * factor a * nn i j y) hb hd a (Z_nn a)]
  unfold pair
  tensor_ring

structure Null (c : Chamber) (r : Run) (b : BField) : Prop where
  cd (x : V 4) : x ∈ r.region c → ContDiffAt ℝ ∞ b x
  zero (x : V 4) : x ∈ r.region c → c.edge x = 0 → pair b nn x = 0

protected lemma Null.twist {c : Chamber} {r : Run} (hc : c.Valid) (hl : r.lo < r.hi)
    (hb : Null c r b) (a) : Null c r (twist a b) where
  cd x hx := (cd_Z' (hb.cd x hx) _).add ((fixL a).contDiff.contDiffAt.comp x (hb.cd x hx))
  zero x hx he := by
    have hv : Run.Vanishes c r (pair b nn) := fun y hy he =>
      ⟨ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
        (((entry i j).contDiff.contDiffAt.comp y (hb.cd y hy))).mul
          (cd_nn i j).contDiffAt)), hb.zero y hy he⟩
    rw [twist_nn ((hb.cd x hx).differentiableAt (by simp)), hb.zero x hx he, mul_zero, sub_zero]
    exact (hv.z hc hl a x hx he).2

lemma Run.Good.null_principal {c : Chamber} {r : Run} (h : r.Good c) :
    Null c r r.principal where
  cd x hx := (h.smooth x hx).2.matrix_inv (h.sliced x hx).1.det_ne
  zero x hx he := (pair_nn ..).trans (h.null x hx he)

end

/-! ## The trade by null structure -/

section
variable {x : Hy (V 4)} {b : Hy BField} {f : Hy (V 4 → ℝ)} {s ν : Hy ℝ}

/-- Even if the uncontrolled second translation of `f` is very large, a
coefficient with controlled normal pair obeys the trade estimate. -/
lemma trade_value {y : V 4} (hy : y ≠ 0) (hx : Near (𝓝 y) x)
    (hb : ∀ i j, b x i j ≲ ν)
    (hn : pair b nn x ≲ ν * quad x)
    (hf : Sm f x) (hz : ∀ j a, Z a (pd j f) x ≲ s) :
    box b f x ≲ ν * s := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp (normal_ne hy)
  have ne i := (hx.map_nhds cd_normal.continuous.continuousAt).apply i
  have bn i := (ne i).boundOne
  have rot i j : normal x p * H f i j x - normal x i * H f p j x ≲ s := by
    simpa only [Z, vec, map_sub, map_smul, smul_eq_mul, H, pd] using hz j (some (p, i))
  have q : quad x * H f p p x ≲ s := by
    have h₁ : normal x p * Z none (pd p f) x ≲ s := by
      simpa using (bn p).mul (hz p none)
    have h₂ : (∑ i, x i * (normal x p * H f i p x - normal x i * H f p p x)) ≲ s := by
      refine Bound.sum fun i _ => ?_
      simpa using (hx.apply i).boundOne.mul (rot i p)
    refine (h₁.sub h₂).congr (.of_forall ?_) (.of_forall rfl)
    intro
    simp only [Z_sum, vec, H, quad, dotProduct]
    tensor_ring!
  have rem i j :
      normal x p ^ 2 * H f i j x - nn i j x * H f p p x ≲ s := by
    refine (((bn p).mul (rot i j)).add ((bn i).mul (rot j p))).congr ?_ (.of_forall (one_mul _))
    filter_upwards [hf 2] with _ hf
    rw [show H f j p x = H f p j x from pd_comm hf j p]
    unfold nn; ring
  have h₁ : (∑ i, ∑ j, b x i j *
      (normal x p ^ 2 * H f i j x - nn i j x * H f p p x)) ≲ ν * s :=
    Bound.sum fun i _ => Bound.sum fun j _ => (hb i j).mul (rem i j)
  have h₂ : pair b nn x * H f p p x ≲ ν * s :=
    (hn.mul .rfl).trans (by simp only [mul_assoc]; exact Bound.rfl.mul q)
  have h : normal x p ^ 2 * box b f x ≲ ν * s := by
    refine (h₁.add h₂).congr (.of_forall ?_) (.of_forall rfl)
    intro
    simp only [box_eq, pair]; tensor_ring
  simpa using ((((ne p).orderOne hp).2.pow 2).mul .rfl).trans h

variable {P : Pitch} {k m : ℕ}

lemma Cost.pair {g : Hy (I → I → V 4 → ℝ)} {j : ℕ}
    (hb : Cost P k m j ν b x) (hg : ∀ i l, Cost P k m j s (g i l) x) :
    Cost P k m j (ν*s) (pair b g) x :=
  Cost.sum _ fun i => Cost.sum _ fun l => (hb.clm (entry i l)).mul (hg i l)

structure Grad (P : Pitch) (k m : ℕ) (s : Hy ℝ) (f : Hy (V 4 → ℝ)) (x : Hy (V 4)) :
    Prop where
  sm : Sm f x
  cost (j) : Cost P k m 0 s (pd j f) x

lemma Cost.toGrad (hf : High P k s f x) : Grad P k 2 s f x :=
  ⟨hf.sm, hf.pd_free⟩

protected lemma Grad.pd (hf : Grad P k (m + 1) s f x) (i) :
    Grad P k m (s * P.p) (pd i f) x :=
  ⟨hf.sm.pd _, (hf.cost i).pd_pay⟩

/-- Translation commutation when the derivative of b is controlled
(even if b itself has a larger constant part). -/
lemma pd_error (hf : Grad P k (m + 1) s f x) (i)
    (hb : Sm b x) (hd : Cost P 0 m 0 ν (pd i b) x) :
    Cost P 0 m 0 (ν * s * P.p)
      (fun y => pd i (box b f) y - box b (pd i f) y) x := by
  simp only [mul_assoc]
  have h : Cost P 0 m 0 (ν * (s * P.p)) (box (pd i b) f) x :=
    hd.pair fun j l => ((hf.cost l).pd_pay j).plain
  apply h.congr
  filter_upwards [hb.diff, hf.sm.germ 3] with _ hb hf
  filter_upwards [hb, hf] with y hb hf
  exact sub_eq_of_eq_add (pd_box hf hb i)

lemma trade_bottom {y : V 4} (hy : y ≠ 0) (hx : Near (𝓝 y) x)
    (hb : High P 0 ν b x) (hn : pair b nn x ≲ ν * quad x)
    (hf : Grad P 1 m s f x) (hm : m ≤ 2) :
    Cost P 0 m 0 (ν*s) (box b f) x := by
  induction m using Nat.strong_induction_on generalizing s f with
  | h m ih =>
    refine .of_pd_base (hb.sm.box hf.sm) ?_ ?_
    · refine (trade_value hy hx (fun i j => ?_) hn hf.sm (fun j a => ?_)).abs
      · exact ((abs_same _).2.trans (hb.clm (entry i j)).val)
      · exact ((abs_same _).2.trans ((hf.cost j).z a).val)
    · rintro n rfl i
      have he := pd_error hf i hb.sm
        ((hb.pd_free i).weaken le_rfl (by omega) le_rfl)
      simp only [mul_assoc] at he
      simpa only [sub_add_cancel, Pitch.fee, Nat.sub_zero, pow_one, mul_assoc] using
        he.add (ih n (by omega) (hf.pd i) (by omega))

protected lemma Cost.twist (hb : High P (k + 1) ν b x) (a) :
    High P k ν (twist a b) x :=
  (hb.z a).add ((hb.lower (Nat.le_succ k)).clm (fixL a))

lemma Z_box_germ (hb : Sm b x) (hf : Sm f x) (a) :
    Ev (Z a (box b f) =ᶠ[𝓝 x]
      (fun y => box b (Z a f) y + box (twist a b) f y - (2 * factor a) * box b f y)) := by
  filter_upwards [hb.diff, hf.germ 3] with _ hb hf
  filter_upwards [hb, hf] with _ hb hf
  exact Z_box hf hb a

end

/-- Geometry and frequencies for the trade. -/
structure Arena where
  c : Chamber
  valid : c.Valid
  r : Hy Run
  normal : Ev (r.Normalized c)
  P : Hy (V 4) → Pitch

namespace Arena

def Here (A : Arena) (x : Hy (V 4)) := Ev (x ∈ A.c.U)

structure Small (A : Arena) (k : ℕ) (ν : Hy ℝ) (b : Hy BField) : Prop where
  null : Ev (Null A.c A.r b)
  cost {x : Hy (V 4)} : A.Here x → High (A.P x) k ν b x

variable {A : Arena} {k : ℕ} {ν s : Hy ℝ} {b : Hy BField}
  {x : Hy (V 4)} {f : Hy (V 4 → ℝ)}

protected lemma Small.twist (hb : A.Small (k + 1) ν b) (a) :
    A.Small k ν (twist a b) := by
  refine ⟨?_, fun hx => (hb.cost hx).twist a⟩
  filter_upwards [A.normal, hb.null] with _ hr hb using hb.twist A.valid hr.long a

lemma Small.pair_cost (hb : A.Small k ν b) (hx : A.Here x) :
    High (A.P x) k ν (pair b nn) x := by
  obtain ⟨_, _, hn⟩ := A.valid.compact_U.exists_near hx
  simpa only [mul_one] using (hb.cost hx).pair (g := nn)
    (fun i j => Cost.of_std (cd_nn i j).contDiffAt hn)

lemma Small.normal_pair (hb : A.Small k ν b) (hx : A.Here x) :
    pair b nn x ≲ ν * quad x := by
  refine division A.valid ?_ ?_ (fun y hy i =>
    (abs_same _).2.trans ((hb.pair_cost hy).pd_free i).val) hx
  · exact ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      (hb.pair_cost hy).sm.diff.mono fun h => h.self_of_nhds
  · filter_upwards [A.normal, hb.null] with _ hr hb y hy using hb.zero _ (hr.mem hy)

variable {t : Hy ℝ}

/-- Count conormal orders additively, even though at each trade there can
be two translations instead of one: it costs one extra conormal. -/
lemma trade (hx : A.Here x)
    (h : ∀ p q : ℕ, p + q ≤ k → ∃ ν s : Hy ℝ,
      A.Small p ν b ∧ High (A.P x) (q+1) s f x ∧ ν * s ≲ t) :
    Weak (A.P x) k t (box b f) x := by
  induction k generalizing b f with
  | zero =>
    obtain ⟨_, _, hb, hf, ht⟩ := h 0 0 le_rfl
    obtain ⟨y, hy, hn⟩ := A.valid.compact_U.exists_near hx
    exact (trade_bottom (core_ne hy.1) hn (hb.cost hx) (hb.normal_pair hx) hf.toGrad le_rfl).mono ht
  | succ k ih =>
    have weak := ih fun p q hp => h p q (by omega)
    refine weak.plain.of_z fun a => ?_
    have h₁ : Weak (A.P x) k t (box b (Z a f)) x :=
      ih fun p q hp =>
        let ⟨_, _, hb, hf, ht⟩ := h p (q+1) (by omega)
        ⟨_, _, hb, hf.z a, ht⟩
    have h₂ : Weak (A.P x) k t (box (twist a b) f) x :=
      ih fun p q hp =>
        let ⟨_, _, hb, hf, ht⟩ := h (p+1) q (by omega)
        ⟨_, _, hb.twist a, hf, ht⟩
    obtain ⟨_, _, hb, hf, _⟩ := h 0 0 (by omega)
    exact ((h₁.add h₂).sub (weak.const_smul (2 * factor a))).congr (Z_box_germ (hb.cost hx).sm hf.sm a)

/-- Principal coefficient satisfies null condition, controlled after
subtracting Minkowski part. -/
structure Principal (A : Arena) (k : ℕ) (ν : Hy ℝ) (b : Hy BField) : Prop where
  null : Ev (Null A.c A.r b)
  cost {x : Hy (V 4)} : A.Here x → High (A.P x) k ν (fun y => b y - eta 4) x

lemma Principal.sm (hb : A.Principal k ν b) (hx : A.Here x) : Sm b x := by
  apply Sm.of_inf
  filter_upwards [A.normal, hb.null, hx] with _ hr hb hx using hb.cd _ (hr.mem hx)

protected lemma Principal.twist (hb : A.Principal (k + 1) ν b) (a) :
    A.Small k ν (twist a b) := by
  refine ⟨?_, fun hx => ((hb.cost hx).twist a).congr (.of_forall ?_)⟩
  · filter_upwards [A.normal, hb.null] with _ hr hb using hb.twist A.valid hr.long a
  · exact Eventually.of_forall fun y => by
      unfold CE.twist Z
      rw [fderiv_sub_const]
      change _ + _ = _ + fixL a (b y - eta 4)
      rw [map_sub, show fixL a (eta 4) = 0 from correction_eta a, sub_zero]
      rfl

protected lemma Principal.pd (hb : A.Principal k ν b) (hx : A.Here x) (i) :
    Weak (A.P x) k ν (pd i b) x :=
  ((hb.cost hx).pd_free i).congr (.of_forall (Eventually.of_forall fun _ => by
    rw [pd, pd, fderiv_sub_const]))

lemma Principal.box_pd (hb : A.Principal k ν b) (hx : A.Here x)
    {m} (hm : m + 1 ≤ 2)
    (hf : Grad (A.P x) 0 (m + 1) s f x) (ht : ν * s ≲ t)
    (hw : Cost (A.P x) 0 (m + 1) 0 t (box b f) x) (i) :
    Cost (A.P x) 0 m 0 (t * (A.P x).p) (box b (pd i f)) x := by
  have he := (pd_error hf i (hb.sm hx)
    ((hb.pd hx i).plain.weaken le_rfl (by omega) le_rfl)).mono (ht.mul .rfl)
  simpa only [sub_sub_cancel] using (hw.pd_pay i).sub he

lemma estimate (hx : A.Here x)
    (h : ∀ p q : ℕ, p ≤ k → q ≤ k → p + q ≤ k + 1 →
      ∃ ν s : Hy ℝ, A.Principal p ν b ∧ High (A.P x) q s f x ∧ ν * s ≲ t)
    (hw : Weak (A.P x) k t (box b f) x)
    {w : List Gen} (hl : w.length ≤ k) (i j) :
    box b (pd i (pd j (word w f))) x ≲ t * (A.P x).p ^ 2 := by
  induction w generalizing k f with
  | nil =>
    obtain ⟨ν, s, hb, hf, ht⟩ := h 0 0 (by omega) (by omega) (by omega)
    have hg := hf.toGrad
    have hd := hb.box_pd hx le_rfl hg ht hw.plain j
    have ht' : ν * (s * (A.P x).p) ≲ t * (A.P x).p := by
      simpa only [← mul_assoc] using ht.mul (.refl (A.P x).p)
    have hd' := hb.box_pd hx (by decide : 0+1 ≤ 2) (hg.pd j) ht' hd i
    simpa only [word, sq, mul_assoc] using (abs_same _).2.trans hd'.val
  | cons a w ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have he : Weak (A.P x) k t (box (twist a b) f) x :=
        trade hx fun p q hp =>
          let ⟨_, _, hb, hf, ht⟩ := h (p+1) (q+1) (by omega) (by omega) (by omega)
          ⟨_, _, hb.twist a, hf, ht⟩
      have hz : Weak (A.P x) k t (box b (Z a f)) x := by
        refine (((hw.z a).add
          ((hw.lower (Nat.le_succ k)).const_smul (2 * factor a))).sub he).congr ?_
        obtain ⟨_, _, hb, hf, _⟩ := h 0 0 (by omega) (by omega) (by omega)
        exact (Z_box_germ (hb.sm hx) hf.sm a).mono fun h => h.mono fun y hy => by
          simp only [hy, smul_eq_mul, sub_add_cancel, add_sub_cancel_right]
      refine ih ?_ hz (by simpa using hl)
      intro p q hp hq hl
      obtain ⟨_, _, hb, hf, ht⟩ := h p (q+1) (by omega) (by omega) (by omega)
      exact ⟨_, _, hb, hf.z a, ht⟩

end Arena

/-! ## Consequences on a slice -/

/-- An internal field of frequencies. -/
structure Frequency where
  D : Hy (V 4 → ℝ)
  one : Ev (∀ x, 1 ≤ D x)

def Frequency.pitch (p : Frequency) (x : Hy (V 4)) : Pitch :=
  ⟨p.D x, p.one.mono fun h => h x⟩

def Controlled (s : Scale) (r : Hy Run) (k : ℕ) (p : Frequency) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ s.c.U) →
    ∀ i, High (p.pitch x) k (s.s i) (compSlot r.u i) x

variable {s : Scale} {r : Hy Run} {k : ℕ} {p : Frequency} {x : Hy (V 4)}

/-- Estimates used by the energy inequality at one scale. -/
structure Receipt (s : Scale) (r : Hy Run) (k : ℕ) (p : Frequency) : Prop where
  control : Controlled s r k p
  box_word {x : Hy (V 4)} (hx : Ev (x ∈ s.c.U)) (i) {w : List Gen} (hw : w.length ≤ k) (j m) :
    box r.principal (pd j (pd m (word w (compSlot r.u i)))) x ≲ s.cost i * p.D x ^ 2
  pd_principal {x : Hy (V 4)} (hx : Ev (x ∈ s.c.U)) (j) :
    ‖pd j r.principal x‖ ≲ s.dev

/-- The commutator can work with an expensive top order `k` starting from
`k = 2`: at `k = 1` two factors could both be top order. -/
lemma Batch.receipt (hb : Batch s r) (hs : s.Thin) (R : Rent)
    (hr : k = 1 → R.ρ ≲ 1)
    (lo : Controlled s r (k-1) p)
    (hi : Controlled (s.inflate R) r k p) :
    Receipt (s.inflate R) r k p := by
  let A : Arena := ⟨s.c, hb.valid, r, hb.good, p.pitch⟩
  have law (x : Hy (V 4)) (hx : A.Here x) :
      HighQ R (p.pitch x) k s.dev (fun y => r.principal y - eta 4) x ∧
      ∀ i, WeakQ R (p.pitch x) k (s.cost i) (box r.principal (compSlot r.u i)) x := by
    obtain ⟨_, hD, hm⟩ := hb.model x hx
    exact profile_cost hs hm hD (hb.valid.bound hx) fun i =>
      ⟨lo x hx i, by simpa only [Scale.s_inflate] using hi x hx i⟩
  refine ⟨hi, ?_, ?_⟩
  · intro x hx i w hw j m
    simp only [Scale.cost_inflate]
    have cheap : s.dev * s.s i ≲ s.cost i :=
      (Bound.rfl.mul (s.s_le i)).trans (s.dev_S_cost i)
    have null := hb.good.mono (fun h => h.toGood.null_principal)
    refine Arena.estimate (A := A) hx ?_ ((law x hx).2 i).full hw j m
    intro a b ha hb h
    by_cases ha' : a ≤ k-1
    · refine ⟨_, _, ⟨null, fun hx => (law _ hx).1.low.lower ha'⟩,
        (hi x hx i).lower hb, ?_⟩
      simp only [Scale.s_inflate]
      exact (Bound.of_ev_eq (.of_forall (mul_left_comm s.dev R.ρ (s.s i)))).trans (Bound.rfl.mul cheap)
    · have hf : High (p.pitch x) b (s.s i) (compSlot r.u i) x := by
        by_cases hb' : b ≤ k-1
        · exact (lo x hx i).lower hb'
        refine ((hi x hx i).lower hb).mono ?_
        simpa only [Scale.s_inflate, one_mul] using (hr (by omega)).mul (.refl (s.s i))
      exact ⟨_, _, ⟨null, fun hx => (law _ hx).1.full.lower ha⟩, hf,
        by simpa only [mul_assoc] using (Bound.refl R.ρ).mul cheap⟩
  · intro x hx j
    simpa only [pd, fderiv_sub_const] using! ((law x hx).1.low.pd_free j).val

lemma Controlled.receipt (h : Controlled s r k p) (hb : Batch s r) (hs : s.Thin) :
    Receipt s r k p := by
  let R : Rent := ⟨1, .rfl⟩
  have he : s.inflate R = s := by simp [Scale.inflate, R]
  exact he ▸ hb.receipt hs R (fun _ => .rfl)
    (fun x hx i => (h x hx i).pred) (by rw [he]; exact h)

lemma Batch.word_trace (hb : Batch s r) (hx : Ev (x ∈ s.c.U)) (he : Ev (s.c.edge x = 0))
    (i w l) :
    pds l (word w (compSlot r.v i)) x ≲ s.force := by
  let P : Pitch := ⟨1, .of_forall le_rfl⟩
  have hv : Cost P w.length l.length l.length s.force (compSlot r.v i) x :=
    (Cost.of_jet (hb.trace x hx he) (hb.valid.bound hx)).component i
  simpa using (abs_same _).2.trans (hv.bound w l le_rfl le_rfl)

lemma Batch.word_edge (hb : Batch s r) (hx : Ev (x ∈ s.c.U)) (he : Ev (s.c.edge x = 0))
    (i w) {l : List I} (hl : l.length ≤ 2) :
    pds l (word w (compSlot r.u i)) x ≲ s.force := by
  refine (Bound.of_ev_eq ?_).trans (hb.word_trace hx he i w l)
  filter_upwards [hb.good, hx, he] with _ h hx he
  exact (h.toGood.match_word hb.valid h.long i w x (h.mem hx) he).2.2 l hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE
