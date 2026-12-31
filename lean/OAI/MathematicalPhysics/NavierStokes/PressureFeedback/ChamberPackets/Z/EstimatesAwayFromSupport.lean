module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.ExactOperatorOnTuples


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## Shading

Masks with lane or vertical restrictions. Operations on seeds.
-/

section Shade

variable {k : ℕ} {A : ℝ} {η : R3 → ℝ}

theorem Seed.mask {m} (h : Seed c k m A) (hk : k ≤ 400)
    (hη : Ultra c 400 (blank η) (p.a 816)) :
    Seed c k (blank η • m) (p.a 817 * A) where
  ultra z := (((hη z).order hk).smul (h.ultra z)).weaken (by spend [h.nonneg])
  cyclic x _ _ ha := congrArg (η x • ·) (h.cyclic _ _ _ ha)
  wide := (zoned_blank _).smul h.wide
  lives := h.lives.smul' _

/-- Keep only one lane. -/
def isolate (d : Lane c) (η : R3 → ℝ) (x : R3) :=
  if lead c x = d then η x else 0

private theorem isolate_ultra (ok : c.Ok) (h : Ultra c 400 (blank η) A)
    (hs : support η ⊆ c.W 1000) (d : Lane c) :
    Ultra c 400 (blank (isolate d η)) A := by
  let g z : World → ℝ := if c.lane z = d then blank η else 0
  have hg z : Ultra c 400
    (g z) A := by unfold g; split; exact h; exact fun _ => QC.zero.weaken h.nonneg
  have eq z (x : World) (hx : x.1 ∈ strip p z) : blank (isolate d η) =ᶠ[𝓝 x] g z := by
    filter_upwards [continuous_fst.continuousAt.eventually (near_center hx)] with y hy
    by_cases he : η y.1 = 0
    · simp [isolate, he, g, blank, ite_apply]
    simp [isolate, lead_near ok (hs he) hy, g, blank, ite_apply]
  have sm : ContDiff ℝ ∞ (blank (isolate d η)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hg _).smooth.contDiffAt.congr_of_eventuallyEq (eq _ x (mem_strip_center p.V_pos x.1))
  exact fun z => ((hg z) z).congr sm (fun _ hx _ _ => eq _ _ hx)

/-! ### Bumps and ribbons -/

abbrev grain (p : CostBounds) := (p.a 814.5)⁻¹

section

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

def spot (p : CostBounds) (x : B) (i : ℝ) := cutBall x (i * grain p) ((i + 1) * grain p)

variable {i : ℝ} {x y : B}

private theorem radius_lt : i * grain p < (i + 1) * grain p :=
  mul_lt_mul_of_pos_right (lt_add_one _) (by spend [])

omit [InnerProductSpace ℝ B] in
private theorem spot_one (hy : dist y x ≤ i * grain p) : spot p x i y = 1 :=
  cutBall_one radius_lt hy

omit [InnerProductSpace ℝ B] in
private theorem spot_dist (hi : 0 ≤ i) (hy : spot p x i y ≠ 0) : dist y x ≤ (i + 1) * grain p :=
  le_of_not_gt fun h => hy (cutBall_zero (by spend [hi]) radius_lt h.le)

private theorem spot_sharp {L : R3 →L[ℝ] B} (hn : ‖L‖ ≤ 1) (hi : 0 ≤ i) :
    Sharp p 400 (spot p x i ∘ L) (p.a 815) ∧
    Sharp p 400 (fderiv ℝ (spot p x i ∘ L)) (p.a 815) := by
  let r := (p.a 814.6)⁻¹
  have j : JetBoundOn (400 + 1 + 1) 1 r (spot p x i ∘ L) univ 36 :=
    fun _ _ => ((jetAt_cutBall (by spend [hi]) radius_lt).lower 1).precomp L (by
      rw [add_mul, one_mul, add_sub_cancel_left]; push_cast; spend [hn])
  have hr : 0 < r := by spend []
  have hs : p.V⁻¹ ≤ r := by spend []
  have h := j.holder convex_univ (α := 1 / 2) (by constructor <;> norm_num) hr
  exact ⟨((h.order (by decide)).shrink (by norm_num) hs).weaken (by push_cast; spend []),
    ((h.fderiv hr).shrink (by norm_num) hs).weaken (by push_cast; spend [])⟩

end

def band (p : CostBounds) (z i : ℝ) : Set R3 := {x | |x 2 - z| ≤ i * grain p}

def ribbon (p : CostBounds) (z i : ℝ) (x : R3) := spot p z i (x 2)

variable {z i : ℝ}

theorem ribbon_one {x} (hx : x ∈ band p z i) : ribbon p z i x = 1 :=
  spot_one hx

theorem ribbon_support (hi : 0 ≤ i) : support (ribbon p z i) ⊆ band p z (i + 1) :=
  fun _ hx => spot_dist hi hx

theorem ribbon_ultra (c : Camera p) (hi : 0 ≤ i) :
    Ultra c 400 (blank (ribbon p z i)) (p.a 815) :=
  fun _ => (QC.of_spatial (f := spot p z i) (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ)
    (fun _ => Camera.gen_vertical _ _) contDiff_cutBall
    (spot_sharp (norm_euc_proj_le 2) hi).1).subset (subset_univ _) subset_rfl

theorem ribbon_strip {x} (hx : x ∈ strip p z) :
    ribbon p z 1 =ᶠ[𝓝 x] fun _ => 1 :=
  (near_center hx).mono (fun _ hy => ribbon_one (hy.trans (by rw [one_mul])))

end Shade

/-!
## Angular margins

A couple of partitions of unity cut at nearby angular levels;
each split by lane, plus an exterior remainder. Flags.
-/

section Margin

/-- Choice of angular margin. -/
structure Margin (c : Camera p) where
  ok : c.Ok
  nest : Nest
  valid : nest.Ok c
  base : ℝ
  range : base ∈ Icc (0 : ℝ) 200
  inner : c.A 0 ⊆ nest base
  outer : nest 1000 ⊆ c.W 1000

namespace Margin

variable (r : Margin c)

def target := r.base + p.tick + p.tick

def innerZone := r.nest r.base

def outerZone := r.nest (r.target + p.tick)

/-- End of an interaction. -/
inductive Side where
  | source
  | target

def level : Side → ℝ
  | .source => r.base
  | .target => r.target

def flag (q : Side) : Option (Lane c) → (R3 → ℝ)
  | none => 1 - r.nest.cut (r.level q)
  | some d => isolate d (r.nest.cut (r.level q))

omit [p.Ready] in
theorem flags (q) (x) : ∑ j, r.flag q j x = 1 := by
  simp [Fintype.sum_option, flag, isolate]

theorem high : r.target + p.tick ≤ 1000 := by
  rw [target]; linarith only [r.range.2, p.tick_le]

theorem bounds (q) : r.level q ∈ Icc r.base r.target := by
  have h : r.base ≤ r.target := by rw [target]; linarith only [p.tick_pos]
  cases q
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

theorem level_ok (q) : r.level q ∈ levels :=
  ⟨r.range.1.trans (r.bounds q).1, (r.bounds q).2.trans
    ((le_add_of_nonneg_right p.tick_pos.le).trans r.high)⟩

theorem active (q) : c.A 0 ⊆ r.nest (r.level q) :=
  r.inner.trans (r.valid.mono (r.bounds q).1)

theorem wide_in : r.innerZone ⊆ c.W 1000 :=
  (r.valid.mono (r.level_ok .source).2).trans r.outer

theorem wide_out : r.outerZone ⊆ c.W 1000 :=
  (r.valid.mono r.high).trans r.outer

theorem ultra_flag (q j) : Ultra c 400 (blank (r.flag q j)) (p.a 816) := by
  have h := r.valid.ultra (r.level_ok q)
  cases j with
  | none => exact fun z => ((QC.const 1).sub (h z)).weaken (by spend [])
  | some d => exact (isolate_ultra r.ok h ((r.valid.support (r.level_ok q)
      (add_le_add_left (r.bounds q).2 _)).trans r.wide_out) d).weaken (by spend [])

variable {q : Side} {x : R3} {d : Lane c}

theorem flag_some (hx : r.flag q (some d) x ≠ 0) :
    x ∈ r.nest (r.level q + p.tick) ∧ lead c x = d := by
  simp [flag, isolate] at hx
  exact ⟨r.valid.supp (r.level_ok q) hx.2, hx.1⟩

theorem flag_match {j} (hx : r.flag q j x ≠ 0) (hy : x ∈ r.nest (r.level q)) :
    j = some (lead c x) := by
  cases j with
  | none => exact (hx (sub_eq_zero.mpr (r.valid.one (r.level_ok q) hy).self_of_nhds.symm)).elim
  | some d => rw [(r.flag_some hx).2]

/-- If source d contributes at y, the flag must retain d near y. -/
theorem retain {j y} (hx : r.flag .target j x ≠ 0)
    (hy : r.flag .source (some d) y ≠ 0) (h : dist x y ≤ (p.a 814)⁻¹) :
    j = some d := by
  obtain ⟨hu, hl⟩ := r.flag_some hy
  have hb : r.base + p.tick ∈ levels := ⟨add_nonneg r.range.1 p.tick_pos.le,
    by linarith only [r.range.2, p.tick_le]⟩
  have hw := r.outer (r.valid.mono hb.2 hu)
  have lane : lead c x = lead c y := by
    rw [dist_eq_norm_sub] at h
    exact r.ok.lane hw ((PiLp.norm_apply_le (x - y) 2).trans h)
  rw [r.flag_match hx (r.valid.margin hb hu h), lane, hl]

variable (s : Scene c) (t : ℝ)

set_option backward.isDefEq.respectTransparency false in
theorem flag_old (j x) : r.flag .target j (s.oldPt t x) = r.flag .target j x.1 := by
  cases j <;>
    simp [flag, isolate, s.keep_cut t r.valid (r.level_ok .target)
      (r.active .target), lead, s.old_height]

theorem fixed_old {j} (hx : r.flag .target j x ≠ 0) {b b' : Angles c}
    (he : ∀ d, j = some d → b d = b' d) :
    s.oldPt t (x, b) = s.oldPt t (x, b') := by
  by_cases ha : x ∈ c.A 0
  · simp [Scene.oldPt, byHeight, he _ (r.flag_match hx (r.active .target ha))]
  rw [s.old_id t ha, s.old_id t ha]

end Margin

end Margin

/-!
## Far suppression by movement

For a source whose radiation depends on just one lane: realize
compensated derivatives on radiation angles **without moving
distant targets**, even targets from another tuple. Distance test:
flat labels at the scale `grain`. This gives QC for pure far
generators, hence radiation essentially insensitive to angle.
-/

section Far

def thin (p : CostBounds) : Gen → ℝ
  | .inl _ => (p.a 821)⁻¹ / p.rx
  | .inr _ => 1

/-- Simultaneous generators, using a smaller horizontal step. -/
def narrow (c : Camera p) (j : Gen) := thin p j • syncGen c j

private theorem narrow_far (d : Lane c) (j) :
    (0, (narrow c j).2 d) = c.farGen d j := by
  cases j with
  | inl i =>
    simp only [Camera.farGen, narrow, thin, syncGen, Camera.gen, Prod.smul_snd, Pi.smul_apply,
      ← Camera.phaseL_apply, smul_neg, ← map_smul, smul_smul, div_mul_cancel₀ _ p.rx_pos.ne']
  | inr _ => simp [narrow, thin, syncGen, Camera.gen, Camera.farGen]

private theorem narrow_norm (j) : ‖(narrow c j).1‖ ≤ (p.a 821)⁻¹ := by
  cases j with
  | inl i =>
    simp only [narrow, thin, syncGen, Prod.smul_fst, norm_smul]
    spend [c.gen_horiz (c.lane 0) (.inl i)]
  | inr _ =>
    rw [narrow, thin, one_smul]
    change ‖(0 : R3)‖ ≤ _
    rw [norm_zero]; spend []

variable {θ η σ : R3 → ℝ}

variable {k l : ℕ} {A i : ℝ} {d : Lane c}

open ContinuousLinearMap in
private theorem qc_of_narrow {f : World → E} (sf : ContDiff ℝ ∞ f)
    {S} (hs : IsOpen S) (ha : 0 ≤ A)
    (h : ∀ a, ∃ g, AtZero p l (narrow c) g A ∧
      ∀ x ∈ S, ∀ v, f (x, a + v.2 d) = g (x, v)) :
    QC p l p.T (c.farGen d) f S univ A := by
  let L : R3 × Multi c →L[ℝ] Ang := (proj d).comp ((snd ..).comp (snd ..))
  have sm a : ContDiff ℝ ∞ (fun z => (z.1, a + L z)) :=
    contDiff_fst.prodMk (contDiff_const.add L.contDiff)
  refine (qc_movement (g' := extra (narrow c)) sf _ (fun a _ => sm a) ?_ ?_).mpr ⟨ha, ?_⟩
  · intro a _ z j
    rw [(hasFDerivAt_fst.prodMk (L.hasFDerivAt.const_add a)).fderiv]
    exact narrow_far d j
  · intro a _ x
    exact Prod.ext rfl (add_zero _)
  · intro a _
    obtain ⟨g, hg, he⟩ := h a
    apply (hg.subset (subset_univ _) subset_rfl).congr (sf.comp (sm a))
    intro x hx v _
    filter_upwards [continuous_fst.continuousAt.eventually (hs.mem_nhds hx)] with z hz
    exact he _ hz _

namespace Scene

variable (s : Scene c) (t : ℝ)

/-- Separation of masked targets and source flat labels. -/
def Apart (p : CostBounds) (m : World → R3) (θ : R3 → ℝ) :=
  ∀ x, θ x ≠ 0 → ∀ y, dist y x ≤ 6 * grain p → ∀ a, m (y, a) = 0

-- Push a shield through chart at tuple b: one on a target, zero
-- on support of movement there. Thus targets computed even at
-- other tuples are unmoved, by Lipschitz bound and angular diameter.
private theorem shield (ht : Taper c (narrow c) η)
    {b β x} (hx : x ∈ c.C 900) (hs : ContDiff ℝ ∞ σ)
    (hd : Sharp p 400 (fderiv ℝ σ) (p.a 815))
    (hu : support σ ⊆ c.C 940)
    (h0 : ∀ x, η x ≠ 0 → σ x = 0) (h1 : σ (s.newPt t (x, b)) = 1) (v) :
    s.swing t b η (s.site t (x, β), v) = 0 := by
  let ρ := s.send t b σ
  have hd y : ‖fderiv ℝ ρ y‖ ≤ p.a 818.2 * s.R t := by
    by_cases hy : fderiv ℝ ρ y = 0
    · rw [hy, norm_zero]; spend [s.depth t]
    obtain ⟨z, hz, rfl⟩ := s.send_d_support t b hu hy
    rw [slice, s.send_d t b hs hz]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    spend [hd.norm_le (mem_univ z), s.chart_inverse t (x := (z, b)) hz, s.depth t]
  have small : ‖ρ (s.site t (x, β)) - ρ (s.site t (x, b))‖ < 1 :=
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => (s.send_smooth t b hs).differentiable (by simp) _)
      (fun _ _ => hd _) trivial trivial).trans_lt
      (by spend [s.site_angular t (s.ok.C.mono (by norm_num) hx) β b, s.depth t])
  have one : ρ (s.site t (x, b)) = 1 := by
    have hy : s.newPt t (x, b) ∈ c.C 960 :=
      (s.new_mem t (s.active_core (by norm_num))).mpr (s.ok.C.mono (by norm_num) hx)
    rw [← s.chart_new]
    exact (s.send_chart t b σ hy).trans h1
  by_contra hy
  obtain ⟨z, hz, e⟩ := s.swing_support t b ht v hy
  have zero : ρ (s.site t (x, β)) = 0 := by
    rw [← e]
    exact (s.send_chart t b σ (s.ok.C.mono (by norm_num) (ht.supp hz))).trans (h0 z hz)
  simp [one, zero] at small

variable {K : Op E} {m : World → R3}

private theorem old_close (y b) : dist (s.oldPt t (y, b)) y ≤ (p.a 820)⁻¹ := by
  rw [dist_eq_norm_sub]
  exact s.leave_close t _

private theorem spot_bounds (x : R3) {i} (hi : 0 ≤ i) :
    Sharp p 400 (spot p x i) (p.a 815) ∧ Sharp p 400 (fderiv ℝ (spot p x i)) (p.a 815) :=
  spot_sharp (L := .id ..) (by simp) hi

/-- If separated around one target x, realize narrow translations
by a taper with movement vanishing at targets sufficiently near x. -/
private theorem separate (h : Seed c k m A) {x} (hx : x ∈ c.C 810)
    (hz : ∀ y, dist y x ≤ 6 * grain p → ∀ a, m (y, a) = 0) :
    ∃ η, Taper c (narrow c) η ∧
      (∀ b, Buffer p η (support (slice (s.sheet t m) b))) ∧
      (∀ b β w, dist w x ≤ 2 * p.V⁻¹ →
        ∀ v, s.swing t b η (s.site t (w, β), v) = 0) := by
  have lev : (900 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩
  have near {y} (hy : dist y x ≤ (2 + 1) * grain p) : y ∈ c.C 900 :=
    s.ok.C.mono (by linarith only [p.tick_le]) (s.ok.C.margin
      (by constructor <;> norm_num) hx (hy.trans (by spend [])))
  let bubble := spot p x 2
  let η := c.C.cut 900 - bubble

  have ht : Taper c (narrow c) η := by
    obtain ⟨sh, sd⟩ := spot_bounds (p := p) x (show (0 : ℝ) ≤ 2 by norm_num)
    have sc := cut_smooth s.ok.C lev
    have sb : ContDiff ℝ ∞ bubble := contDiff_cutBall
    refine ⟨fun y => abs_sub_le_of_nonneg_of_le (s.ok.C.mem lev y).1 (s.ok.C.mem lev y).2
      cutBall_nonneg cutBall_le_one, sc.sub sb,
      ((cut_sharp s.ok.C lev).sub sh).weaken (by spend []), ?_, ?_, ?_, ?_⟩
    · rw [show fderiv ℝ η = fderiv ℝ (c.C.cut 900) - fderiv ℝ bubble from funext fun y =>
        fderiv_sub (sc.differentiable (by simp) y) (sb.differentiable (by simp) y)]
      exact (((s.ok.C.grad lev).sharp p.V_pos 0).sub sd).weaken (by spend [])
    · exact (support_sub ..).trans (union_subset
        (s.ok.C.support lev (by linarith only [p.tick_le]))
        (fun _ hb => s.ok.C.mono (by norm_num) (near (spot_dist (by norm_num) hb))))
    · exact fun j => ⟨thin p j, by cases j; dsimp [thin]; spend []; simp [thin], rfl⟩
    · exact .inr fun _ hv =>
        (hv.map (ContinuousLinearMap.fst ..) (by spend []) narrow_norm).trans (by spend [])
  refine ⟨η, ht, ?_, ?_⟩

  -- Bubble avoids the buffer around focused source support.
  · intro b y hy z hd
    have hb : bubble z = 0 := by
      by_contra hn
      rw [dist_comm] at hd
      have md := (dist_triangle4 (s.oldPt t (y, b)) y z x).trans
        (add_le_add (add_le_add (s.old_close t y b) hd) (spot_dist (by norm_num) hn))
      exact hy (hz _ (md.trans (by
        rw [← le_sub_iff_add_le, ← sub_mul]; norm_num; spend [])) _)
    rw [show η z = c.C.cut 900 z - bubble z from rfl, hb, sub_zero]
    exact buffer_cut s.ok.C (by constructor <;> norm_num) lev
      (by linarith only [p.tick_le]) y (s.sheet_supp t h b hy) z hd
  -- Second bump fits in bubble's plateau (off taper).
  · intro b β w hd
    have hw := near (hd.trans (by spend []))
    refine s.shield t ht (σ := spot p x 1) hw contDiff_cutBall
      (spot_bounds x zero_le_one).2 ?_ ?_ ?_
    · exact fun y hy => s.ok.C.mono (by norm_num)
        (near ((spot_dist zero_le_one hy).trans (by spend [])))
    · intro y hy
      by_contra he
      have close : dist y x ≤ 2 *
        grain p := by simpa [one_add_one_eq_two] using spot_dist zero_le_one he
      have core := s.ok.C.one lev (near (close.trans (by spend [])))
      exact hy (sub_eq_zero.mpr (core.self_of_nhds.trans (spot_one close).symm))
    · have md := s.old_close t (s.newPt t (w, b)) b
      rw [s.old_new, dist_comm] at md
      exact spot_one ((dist_triangle _ w x).trans ((add_le_add md hd).trans (by spend [])))

/-- For a lane d source: angular insensitivity of radiation at
targets from any other (fixed) tuple. Locally near any target
separated in flat labels.
-/
theorem radiation_soft [CompleteSpace E] (hK : Kernel p k l K) (h : Seed c k m A)
    (d : Lane c)
    (hj : ∀ {b b'}, b d = b' d → ∀ y, s.radiate t K m (y, b) = s.radiate t K m (y, b'))
    {x} (hx : x ∈ c.C 810) (hz : ∀ y, dist y x ≤ 6 * grain p → ∀ a, m (y, a) = 0)
    (β b b' : Angles c) :
    EOn p l
      (fun w => s.radiate t K m (s.site t (w, β), b) - s.radiate t K m (s.site t (w, β), b'))
      (ball x (2 * p.V⁻¹)) (A / p.x 195) := by
  obtain ⟨η, ht, hu, fixed⟩ := s.separate t h hx hz
  let f := s.radiate t K m
  have dyn : s.Dynamic t (narrow c) η l f _ :=
    s.dynamic_kernel t hK (s.family_source t h)
      (s.source_dynamic t h (hK.lower.trans (by decide)) ht hu)
  let u (z : World) := f (s.site t (z.1, β), sync c z.2)
  have yr := s.site_route t β
  have hl := hK.upper
  have qc : QC p l p.T (c.farGen d) u (ball x (2 * p.V⁻¹)) univ (p.a 880.84 * A) := by
    refine qc_of_narrow (dyn.smooth.comp
      ((yr.smooth.comp contDiff_fst).prodMk ((sync_smooth c).comp contDiff_snd)))
      isOpen_ball (by spend [h.nonneg]) ?_
    -- Variation along far generators = variation via movement,
    -- because radiation depends only on lane d and targets stay fixed.
    intro a
    refine ⟨_, (qc_watch yr.smooth (by spend []) (fun j => yr.comp (by omega) j)
      (dyn.qc (sync c a))).weaken (by spend [h.nonneg]), ?_⟩
    intro w hw v
    change u _ = f (s.site t (w, β) + s.swing t _ η (s.site t (w, β), v), sync c a + v.2)
    rw [fixed _ _ w (mem_ball.mp hw).le v, add_zero]
    exact hj (b := sync c (a + v.2 d)) (b' := sync c a + v.2) rfl _
  have cy : Cyclic u := fun _ a a' ha =>
    s.loop_radiate t h _ (sync c a) (sync c a') (fun _ => ha)
  -- Sample in d.
  have eq w a : s.radiate t K m (s.site t (w, β), a) = u (w, a d) :=
    hj (b := a) (b' := sync c (a d)) rfl _
  simp_rw [eq]
  exact (qc.far s.ok.toFlatOk (by omega) cy _ _).weaken (by spend [h.nonneg])

/-- Masked insensitivity statement. -/
abbrev Soft (k : ℕ) (f : Multi c → E) (θ : R3 → ℝ) (b b' : Angles c) (A : ℝ) : Prop :=
  Sharp p k (θ • slice f b - θ • slice f b') A

/-- Queries agree at targets. -/
def Same (θ : R3 → ℝ) (b b' : Angles c) : Prop :=
  ∀ x, x ∈ c.C 810 → θ x ≠ 0 → s.site t (x, b) = s.site t (x, b')

/-- If radiated output only depends on lane `j` (or none), its
contribution at masked targets is almost insensitive to changing
the tuple. We assume the physical target *locations* don't change,
and (if the angle on which radiation can depend does change) that targets are
far from the seed. -/
theorem suppressed [CompleteSpace E] (hi : window i) (hK : Kernel p k l K)
    (h : Seed c k m A) (j : Option (Lane c))
    (hj : ∀ {b b'}, (∀ d, j = some d → b d = b' d) →
      ∀ x, s.radiate t K m (x, b) = s.radiate t K m (x, b'))
    (hθ : Ultra c 400 (blank θ) (p.a 816))
    {b b'} (he : s.Same t θ b b')
    (hs : ∀ d, j = some d → b d ≠ b' d → Apart p m θ) :
    Soft l (s.echo t K i m) θ b b' (A / p.x 190) := by
  let f := s.radiate t K m
  let y := slice (s.site t) b
  let χ := c.C.cut i
  have eq : θ • slice (s.echo t K i m) b - θ • slice (s.echo t K i m) b' =
      fun x => θ x • χ x • (f (y x, b) - f (y x, b')) := by
    funext x
    change θ x • χ x • f (y x, b) - θ x • χ x • f (s.site t (x, b'), b') = _
    by_cases hx : θ x = 0
    · simp [hx]
    by_cases hc : χ x = 0
    · simp [hc]
    rw [← he x (hi.support s.ok hc) hx, ← smul_sub, ← smul_sub]; rfl
  rw [Soft, eq]
  by_cases same : ∀ d, j = some d → b d = b' d
  · simp only [f, hj same, sub_self, smul_zero]
    exact HolderJetOn.zero.weaken (by spend [h.nonneg])
  push Not at same
  obtain ⟨d, rfl, ne⟩ := same
  rw [← mul_div_cancel₀ (A / _) two_ne_zero]
  refine HolderJetOn.glue (by norm_num) (by spend []) ?_
  intro r _
  by_cases zero : ∀ x ∈ ball r p.V⁻¹, θ x = 0 ∨ χ x = 0
  · apply (HolderJetOn.zero.weaken (by spend [h.nonneg])).congr
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds hx.2] with w hw
    rcases zero w hw with h0 | h0 <;> simp [h0]
  push Not at zero
  obtain ⟨x, hx, ht, hc⟩ := zero
  have soft := s.radiation_soft t hK h d
    (fun h => hj (by rintro _ ⟨⟩; exact h))
    (hi.support s.ok hc) (hs d rfl ne x ht) b b b'
  have hl := hK.upper
  refine ((((hθ.sharp p.V_pos 0).order (by omega)).subset (subset_univ _)).smul
    ((((cut_sharp s.ok.C hi.level).order (by omega)).subset (subset_univ _)).smul
      (soft.subset ?_))).weaken (by spend [h.nonneg])
  intro w hw
  rw [mem_ball, two_mul]
  exact (dist_triangle_right w x r).trans_lt (add_lt_add (mem_ball.mp hw.2) (mem_ball.mp hx))

end Scene

end Far

/-!
## Separating lane sources

Consequences of far suppression:
* insensitivity to nonretained lanes on targets masked by flags;
* insensitivity to probe on a strip away from seed.

Now test separation just in flat labels.
-/

section Solo

variable {k l : ℕ} {A B i : ℝ} {K : Op E} {m : World → R3}

omit [p.Ready] in
theorem Seed.sub (h : Seed c k m A) {g} (h' : Seed c k g B) :
    Seed c k (m - g) (A + B) where
  ultra z := (h.ultra z).sub (h'.ultra z)
  cyclic := h.cyclic.sub h'.cyclic
  wide := h.wide.sub h'.wide
  lives := h.lives.sub h'.lives

namespace Scene

variable (s : Scene c) (t : ℝ) (r : Margin c)
variable {b b' : Angles c}

private def mark (r : Margin c) (m : World → R3) (j) (x : World) := r.flag .source j x.1 • m x

omit [p.Ready] in
private theorem mark_active {j x a} (hx : mark r m j (x, a) ≠ 0) : r.flag .source j x ≠ 0 :=
  fun h => hx (by simp [mark, h])

private theorem site_mask {q} {j}
    (hkeep : ∀ d, j = some d → b d = b' d) {x} (hx : r.flag q j x ≠ 0) :
    s.site t (x, b) = s.site t (x, b') := by
  by_cases ha : x ∈ c.A 0
  · simp [site, byHeight, hkeep _ (r.flag_match hx (r.active q ha))]
  exact s.look.flat_zoned t x ha _ _

variable [CompleteSpace E]
variable (hi : window i) (hK : Kernel p k l K)
  (h : Seed c k m A) (hz : Zoned m r.innerZone)

include hi hK h hz

/-- Split into lane-marked sources and apply suppression separately. -/
private theorem mask_soft {θ} (hθ : Ultra c 400 (blank θ) (p.a 816))
    (he : s.Same t θ b b')
    (hsep : ∀ d, b d ≠ b' d → Apart p (mark r m (some d)) θ) :
    Soft l (s.echo t K i m) θ b b' (A / p.x 178) := by
  have seed j : Seed c k (mark r m j) (p.a 817 * A) :=
    h.mask (hK.lower.trans (by decide)) (r.ultra_flag .source j)
  let diff g := θ • slice (s.echo t K i g) b - θ • slice (s.echo t K i g) b'
  have est j : Sharp p l (diff (mark r m j)) (p.a 817 * A / p.x 190) := by
    refine s.suppressed t hi hK (seed j) j ?_ hθ he (by rintro d rfl; exact hsep d)
    intro β β' hkeep
    refine s.radiate_same t (seed j) ?_
      (fun x hx => s.site_mask t r hkeep (mark_active r hx))
    intro x
    by_cases ha : r.flag .source j x = 0
    · simp [byHeight, mark, ha]
    by_cases hx : x ∈ r.innerZone
    · simp [byHeight, hkeep _ (r.flag_match ha hx)]
    exact ((zoned_blank (r.flag .source j)).smul hz) x hx _ _
  have sum : ∑ j, mark r m j = m := by
    funext x
    simp [mark, ← Finset.sum_smul, r.flags]
  have eq : diff m = fun x => ∑ j, diff (mark r m j) x := by
    conv => lhs; rw [← sum]
    unfold diff
    rw [s.echo_sum t hK i _ seed]
    funext x
    simp [slice, Finset.sum_sub_distrib, Finset.smul_sum]
  change Sharp _ _ (diff m) _
  rw [eq]
  exact (HolderJetOn.sum (fun j _ => est j)).weaken (by
    simp [Lane]; spend [h.nonneg, s.ok.lanes])

/-- At targets masked to optionally retain lane j, one may
change all other angles for an exponentially small charge.
-/
theorem flag_soft {j} (hkeep : ∀ d, j = some d → b d = b' d) :
    Soft l (s.echo t K i m) (r.flag .target j) b b' (A / p.x 178) := by
  apply s.mask_soft t r hi hK h hz (r.ultra_flag .target j)
  · exact fun x _ hx => s.site_mask t r hkeep hx
  intro d hd x hx y hy a
  by_contra hm
  rw [dist_comm] at hy
  exact hd (hkeep d (r.retain hx (mark_active r hm) (hy.trans (by spend []))))

/-- Probe insensitivity in a strip when seed vanishes nearby. -/
theorem probe_soft {z}
    (hu : ∀ x ∈ band p z 10, ∀ a, m (x, a) = 0)
    (a v) :
    EOn p l
      (slice (s.raw t K i m) (a + Pi.single probe v) - slice (s.raw t K i m) a)
      (strip p z) (A / p.x 178) := by
  have sep d : Apart p (mark r m (some d)) (ribbon p z 1) := by
    intro x hx y hy a
    rw [dist_eq_norm_sub] at hy
    have hb : y ∈ band p z 10 :=
      (abs_sub_le _ (x 2) _).trans ((add_le_add ((PiLp.norm_apply_le (y - x) 2).trans hy)
        (ribbon_support zero_le_one hx)).trans (by ring_nf; spend []))
    simp [mark, hu _ hb]
  have he : s.Same t (ribbon p z 1) (sync c (a + Pi.single probe v)) (sync c a) := by
    intro x hx _
    have hy : x ∈ c.C 960 := s.ok.C.mono (by norm_num) hx
    rw [← s.multiY_core t hy, ← s.multiY_core t hy]
    exact s.look.quiet t v (c.e x, a)
  apply ((s.mask_soft t r hi hK h hz
    ((ribbon_ultra c zero_le_one).weaken
      (by spend [])) he (fun d _ => sep d)).subset (subset_univ _)).congr
  intro x hx
  filter_upwards [ribbon_strip hx] with y hy
  simp [hy, raw, slice, diag]

end Scene

end Solo

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
