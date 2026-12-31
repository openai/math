module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.MovingOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SamplingAndHorizontalDerivatives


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
## Static scene and relabeling

Probe-free label geometry, single-angle. The static relabeling into
flattened coordinates is a spatial diffeomorphism at each angle, horizontal
and confined to the active zone. Here we establish smoothness and
ordinary E bounds. Later we transfer QC.
-/

section Geometry

theorem static_sharp {g : World → E} (h : Super c 400 g (p.a 878.3)) (b) :
    Sharp p 400 (slice g b) (2 * p.a 878.3) :=
  sharp_of_strips p.V_pos (fun z => (h z).eOn trivial)

/-- Inversion at E scale with a spare derivative. -/
private theorem inverse_est {f g : R3 → R3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : RightInverse g f)
    (hi : ∀ x, (fderiv ℝ f x).IsInvertible)
    (hd : Sharp p 398 (fderiv ℝ f) (p.a 879))
    (hb : ∀ x, ‖(fderiv ℝ f x).inverse‖ ≤ p.a 818.01) :
    Sharp p 397 (fderiv ℝ g) (p.a 880) := by
  have j : JetBoundOn 398 1 (p.V⁻¹ / p.a 879.2) (fderiv ℝ g) univ (p.a 879.21) := by
    intro x _
    have fj : jetSeminorm 399 1 p.V⁻¹ f (g x) ≤ p.V⁻¹ * p.a 879 := by
      refine jetSeminorm_le_fderiv.trans ?_
      rw [max_eq_right (by spend [])]
      exact mul_le_mul_of_nonneg_left (hd.jetOn _ trivial).le (by spend [])
    have cg := ((hg.of_le (nat_le_infty 399)).contDiffAt (x := x))
    have gj : jetSeminorm 399 1 (p.V⁻¹ / p.a 879.2) g x ≤ p.V⁻¹ / p.a 879.1 :=
      jetSeminorm_rightInverse (hf.of_le (nat_le_infty _)).contDiffAt cg
        (Eventually.of_forall h) fj (hi _).inverse_apply_self (hb _)
        (by spend []) (by spend []) (by spend []) (by spend [])
    refine ⟨((hg.fderiv_right (by simp)).of_le (nat_le_infty _)).contDiffAt,
      (jetNorm_fderiv_h cg (by spend [])).trans ?_⟩
    rw [max_self, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left gj (by spend [])).trans (by spend [])
  have j' := j.scale (show 1 ≤ p.a 879.2 by spend [])
  rw [mul_div_cancel₀ _ (by spend [])] at j'
  exact (j'.holder convex_univ (by constructor <;> norm_num) (by spend [])).weaken
    (by push_cast; spend [])

/-- A probe-free geometry, the context for the packet projection theorem. -/
structure Scene (c : Camera p) where
  f : Staff
  ok : c.Ok
  look : Staff.Look f c

namespace Scene

variable (s : Scene c) (t : ℝ)

abbrev u := s.f.u t
abbrev Y := s.f.o.Y t
abbrev y := s.f.o.y t
abbrev R := s.f.R t

omit [p.Ready] in
theorem depth : 0 < s.R t := s.look.depth t

/-- Relabel flat label into the new coordinates. -/
def enter (x : World) := x.1 + s.u t x

def leave (x : World) := invFun (slice (s.enter t) x.2) x.1

/-- The same, retaining the angle. -/
def into (x : World) : World := (s.enter t x, x.2)
def back (x : World) : World := (s.leave t x, x.2)

include s

section

omit [p.Ready]

theorem active_core {i} (hi : 0 ≤ i) : c.A 0 ⊆ c.C i :=
  (s.ok.A.mono (by norm_num)).trans (s.ok.AC.trans (s.ok.C.mono hi))

theorem active_wide {i} (hi : 0 ≤ i) : c.A 0 ⊆ c.W i :=
  (s.ok.A.mono (by norm_num)).trans (s.ok.AW.trans (s.ok.W.mono hi))

theorem smooth_y : ContDiff ℝ ∞ (s.y t) := (s.look.qc_y t 0).smooth
theorem smooth_u : ContDiff ℝ ∞ (s.u t) := (s.look.qc_u t 0).smooth
theorem smooth_enter : ContDiff ℝ ∞ (s.enter t) := contDiff_fst.add (s.smooth_u t)
theorem smooth_into : ContDiff ℝ ∞ (s.into t) := (s.smooth_enter t).prodMk contDiff_snd

theorem jac_enter (x) : jac (s.enter t) x = 1 + jac (s.u t) x :=
  ((hasFDerivAt_id _).add (((smooth_slice (s.smooth_u t) _).differentiable (by simp) _)
    |>.hasFDerivAt)).fderiv

theorem enter_height (x) : s.enter t x 2 = x.1 2 := by
  simp [enter, u, s.look.horizontal]

theorem enter_id {x} (hx : x.1 ∉ c.A 0) : s.enter t x = x.1 := by
  rw [enter, u, show s.f.u t x = 0 from s.look.lives t _ hx _, add_zero]

theorem jac_enter_id {x} (hx : x.1 ∉ c.A 0) : jac (s.enter t) x = 1 := by
  rw [s.jac_enter, show jac (s.u t) x = 0 from
    (s.look.lives t).deriv_spatial (s.ok.A.closed _) _ hx _, add_zero]

end

theorem u_norm (x) : ‖s.u t x‖ ≤ (p.a 820)⁻¹ := by
  by_cases hx : x.1 ∈ c.A 0
  · exact (s.look.static t (s.active_core (by norm_num) hx)).gauge
  rw [show s.u t x = 0 from s.look.lives t _ hx _, norm_zero]; spend []

theorem jac_enter_det (x) : 1 / 2 ≤ (jac (s.enter t) x).det := by
  by_cases hx : x.1 ∈ c.A 0
  · rw [s.jac_enter]
    have h := (s.look.static t (x := x) (s.active_core (by norm_num) hx)).det.trans
      (show _ ≤ 1 / 2 by spend [])
    linarith only [(abs_le.mp h).1]
  rw [s.jac_enter_id t hx, mat_det_one]
  norm_num

theorem jac_enter_norm (x) : ‖jac (s.enter t) x‖ ≤ p.a 818.001 := by
  by_cases hx : x.1 ∈ c.A 0
  · rw [s.jac_enter]
    apply (norm_add_le ..).trans
    rw [norm_one]
    spend [(s.look.static t (x := x) (s.active_core (by norm_num) hx)).gauge_jac]
  rw [s.jac_enter_id t hx, norm_one]; spend []

theorem jac_enter_inv_norm (x) : ‖(jac (s.enter t) x).inverse‖ ≤ p.a 818.01 := by
  apply (norm_inverse₃_le _).trans
  spend [s.jac_enter_det t x, s.jac_enter_norm t x]

omit [p.Ready] in
private theorem good_enter : Good (fun _ => s.enter t) :=
  .of_contDiff (s.smooth_enter t)

omit [p.Ready] in
private theorem outer_enter : ∃ r, ∀ _ : ℝ, ∀ x b, r < ‖x‖ → s.enter t (x, b) = x := by
  obtain ⟨r, hr⟩ := s.ok.compact.exists_bound_of_continuousOn continuousOn_id
  exact ⟨r, fun _ x b hx => s.enter_id t (fun hm =>
    hx.not_ge (hr _ (s.active_core (by norm_num) hm)))⟩

private theorem mv (b) : Moves (fun _ => slice (s.enter t) b) :=
  Moves.slice (s.good_enter t) (s.outer_enter t)
    ⟨_, by norm_num, fun _ _ _ => s.jac_enter_det t (_, _)⟩ b

theorem smooth_leave : ContDiff ℝ ∞ (s.leave t) :=
  ((s.good_enter t).inv_joint (s.outer_enter t)
    ⟨_, by norm_num, fun _ _ _ => s.jac_enter_det t (_, _)⟩).smooth 0

theorem smooth_back : ContDiff ℝ ∞ (s.back t) :=
  (s.smooth_leave t).prodMk contDiff_snd

@[simp] theorem enter_leave (x) : s.enter t (s.back t x) = x.1 :=
  (s.mv t x.2).right 0 x.1

@[simp] theorem leave_enter (x) : s.leave t (s.into t x) = x.1 :=
  (s.mv t x.2).left 0 x.1

@[simp] theorem into_back (x) : s.into t (s.back t x) = x :=
  Prod.ext (s.enter_leave t x) rfl

@[simp] theorem back_into (x) : s.back t (s.into t x) = x :=
  Prod.ext (s.leave_enter t x) rfl

theorem leave_height (x) : s.leave t x 2 = x.1 2 := by
  simpa using! (s.enter_height t (s.back t x)).symm

theorem leave_id {x} (hx : x.1 ∉ c.A 0) : s.leave t x = x.1 :=
  (s.mv t x.2).inv_eq (t := 0) (s.enter_id t hx)

theorem enter_mem {x : World} {S} (h : c.A 0 ⊆ S) : s.enter t x ∈ S ↔ x.1 ∈ S := by
  constructor
  · contrapose!
    intro hx; rw [s.enter_id t (fun ha => hx (h ha))]; exact hx
  · intro hx; by_contra hh
    have eq := s.leave_id t (x := s.into t x) (fun ha => hh (h ha))
    rw [s.leave_enter] at eq
    change x.1 = s.enter t x at eq
    exact hh (eq ▸ hx)

theorem leave_mem {x : World} {S} (h : c.A 0 ⊆ S) : s.leave t x ∈ S ↔ x.1 ∈ S := by
  simpa using! (s.enter_mem t (x := s.back t x) h).symm

omit [p.Ready] in
theorem zoned_enter : Zoned (s.enter t) (c.A 0) :=
  fun x hx _ b => (s.enter_id t hx).trans (s.enter_id t (x := (x, b)) hx).symm

theorem zoned_leave : Zoned (s.leave t) (c.A 0) :=
  fun x hx _ b => (s.leave_id t hx).trans (s.leave_id t (x := (x, b)) hx).symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zoned_back {m : World → E} {S} (h : c.A 0 ⊆ S) (z : Zoned m S) :
    Zoned (m ∘ s.back t) S := by
  intro x hx b b'
  have eq a := s.leave_id t (x := (x, a)) (fun ha => hx (h ha))
  simp only [comp_apply, back, eq]
  exact z _ hx _ _

theorem jac_leave (x) :
    jac (s.leave t) x = (jac (s.enter t) (s.back t x)).inverse :=
  (s.mv t x.2).fderiv_inv 0 x.1

theorem sharp_enter (b) :
    Sharp p 400 (fderiv ℝ (slice (s.enter t) b)) (p.a 879) := by
  have eq : fderiv ℝ (slice (s.enter t) b) = fun x => 1 + jac (s.u t) (x, b) :=
    funext fun x => s.jac_enter t (x, b)
  rw [eq]
  exact ((HolderJetOn.const (1 : Mat 3 3)).add (static_sharp (s.look.qc_jac t) b)).weaken
    (by rw [norm_one]; spend [])

theorem sharp_leave (b) :
    Sharp p 397 (fderiv ℝ (slice (s.leave t) b)) (p.a 880) :=
  inverse_est (smooth_slice (s.smooth_enter t) b) (smooth_slice (s.smooth_leave t) b)
    ((s.mv t b).right 0) ((s.mv t b).isInvertible 0)
    ((s.sharp_enter t b).order (by decide)) (fun _ => s.jac_enter_inv_norm t (_, _))

theorem route_enter (b) : Route p (slice (s.enter t) b) :=
  ⟨smooth_slice (s.smooth_enter t) b, ((s.sharp_enter t b).order (by decide)).weaken (by spend [])⟩

theorem route_leave (b) : Route p (slice (s.leave t) b) :=
  ⟨smooth_slice (s.smooth_leave t) b, (s.sharp_leave t b).weaken (by spend [])⟩

end Scene

end Geometry

/-!
## Horizontal generators under relabeling

Given static tests for tiny **differences** along generator steps,
directional interpolation makes higher derivatives tiny in sup;
we obtain tiny QC of first derivatives at microscopic scale. Two applications: gauge and position.
-/

section Tiny

section

variable {ι B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem reach_resize {g : ι → B} {R} (hR : 0 < R) {x d} (h : Reach (R • g) x d) :
    Reach g x (d * R) := by
  induction h with
  | zero hd => exact .zero (mul_nonneg hd hR.le)
  | step _ i t ht ih =>
    rw [Pi.smul_apply, smul_smul]
    apply ih.step
    rw [abs_mul, abs_of_pos hR, ← add_mul]
    exact mul_le_mul_of_nonneg_right ht hR.le

end

/-- Slight generator enlargement for QC interpolation at base generator. -/
abbrev Boost (p : CostBounds) := p.a 700.0001

def Rate (p : CostBounds) (r : ℝ) : Prop := r ∈ Icc (1 : ℝ) (Boost p)
theorem rate_one : Rate p 1 := ⟨le_rfl, by spend []⟩
theorem rate_boost : Rate p (Boost p) := ⟨by spend [], le_rfl⟩
omit [p.Ready] in
theorem Rate.pos {r} (h : Rate p r) : 0 < r := zero_lt_one.trans_le h.1

section
variable {m : World → E} {g : Gen → World} {S U : Set R3} {A r : ℝ}

local notation "N" => (8 * p.T)
local notation "q" => p.a 700.0002

private theorem room : N ≤ p.T ^ 4 := by
  exact_mod_cast (by spend [] : (8 : ℝ) * p.T ≤ (p.T : ℝ) ^ 4)

private theorem tap_delta
    (hr : Rate p r)
    (h : QC p 400 N (q • r • g) m S univ (p.a 879))
    (hs : Stable g S) (ha : (p.a 703)⁻¹ ≤ A)
    {x} (hx : x.1 ∈ S)
    (hd : ∀ z, Reach g z (p.a 700.001) → ‖m (x + z) - m x‖ ≤ A)
    (l : List Gen) (hl : 2 * l.length ≤ N) (hne : l ≠ []) :
    ‖gdirs (r • g) l m x‖ ≤ A := by
  have qp : 0 < q := by spend []
  have ql := pow_pos qp l.length
  have hc := h.add (QC.const (-m x))
  have gap : Gap N (p.a 879 + ‖-m x‖) A := p.gap (by omega) room (by spend [ha])
    (by spend [ha, (h.eOn (mem_univ x.2)).norm_le hx, show ‖slice m x.2 x.1‖ = ‖m x‖ from rfl])
  simp only [sub_eq_add_neg] at hd
  have ht := hc.tap_value gap x
    (fun z hz => by rw [add_comm]; exact ⟨((hs.scale r).scale q).reach hz hx, trivial⟩)
    (fun z hz => hd z ((reach_resize hr.pos (reach_resize qp hz)).mono (by spend [hr.1, hr.2]))) l hl
  rw [gdirs_add _ _ h.smooth contDiff_const, gdirs_const _ _ hne,
    gdirs_scale _ _ _ h.smooth] at ht
  simp only [add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ql] at ht
  apply le_of_mul_le_mul_left _ ql
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (dirCost_pos gap.large).le (by
      have fee := p.fee_top room (Nat.zero_le _)
      simp [tapFee] at fee
      exact fee.trans (by spend [])) _) gap.base)

/-- Tiny generator derivatives in microscopic QC on a target set.
It suffices to test differences about each target point. -/
theorem tiny_deriv (hr : Rate p r)
    (h : QC p 400 (p.T ^ 4) ((p.a 700.01) • g) m S univ (p.a 879))
    (hs : Stable g S) (hu : U ⊆ S) (ha : (p.a 703)⁻¹ ≤ A)
    (hd : ∀ x, x.1 ∈ U → ∀ z, Reach g z (p.a 700.001) → ‖m (x + z) - m x‖ ≤ A)
    (i : Gen) :
    QC (micro p) 400 (2 * p.T) (r • g) (gdir (g i) m) U univ (2 * A) := by
  have hbig : QC p 400 N (q • r • g) m S univ (p.a 879) := by
    rw [smul_smul]
    exact (h.depth room).rescale (by spend [hr.pos]) (by spend [hr.1, hr.2])
  have hmid := h.rescale hr.pos (by spend [hr.1, hr.2])
  have ht := p.four_T
  have hc := ((hmid.depth (show 2 * p.T + 1 ≤ _ from le_trans (by omega) room)).deriv i).subset
    hu subset_rfl
  suffices hm : QC (micro p) 400 (2 * p.T) (r • g) (gdir ((r • g) i) m) U univ (2 * A) by
    have he : gdir (g i) m = fun x => r⁻¹ • gdir ((r • g) i) m x := by
      ext; simp [gdir, hr.pos.ne']
    rw [he]; exact (hm.const_smul _).weaken (by spend [hr.1, ha])
  refine ⟨by spend [ha], hc.smooth, fun l hl b hb => ?_⟩
  rw [mul_left_comm]
  have hf : (1 : ℝ) ≤ l.length.factorial := by exact_mod_cast Nat.factorial_pos _
  refine micro_gain ((hc.bound l hl b hb).weaken (by push_cast; spend [hf, ha])) ?_
  intro x hx
  have hsup := tap_delta hr hbig hs ha (x := (x, b)) (hu hx) (hd _ hx)
    (l ++ [i]) (by simp; omega) (by simp)
  rw [gdirs_append] at hsup
  exact hsup.trans (by spend [ha, hf])

end

theorem reach_neg {ι : Type} {g : ι → E} {x d} (h : Reach g x d) :
    Reach g (-x) d := by
  induction h with
  | zero hd => rw [neg_zero]; exact .zero hd
  | step _ i t ht ih =>
    rw [neg_add, ← neg_smul]
    exact ih.step _ _ (by simpa)

abbrev gens (c : Camera p) (z) := c.gen (c.lane z)

theorem vertical {x x' : World} {d r} (h : Reach (c.gen d) (x' - x) r) :
    x'.1 2 = x.1 2 :=
  sub_eq_zero.mp h.flat.1

theorem step {x x' : World} (h : Reach (gens c (x.1 2)) (x' - x) (p.a 700.001)) :
    c.Step x x' :=
  ⟨vertical h, h.flat.2.1, h.flat.2.2⟩

namespace Scene

variable (s : Scene c) (t : ℝ)

variable {x x' : World} {z : ℝ}

include s

theorem active_lane {y : R3} (hy : y ∈ c.A 0) (hz : y ∈ strip p z) :
    c.lane z = c.lane (y 2) :=
  s.ok.lane (s.active_wide (by norm_num) hy) (by rw [abs_sub_comm]; exact hz.trans (by spend []))

private theorem y_delta (hx : x.1 ∈ c.C 950) (hz : x.1 ∈ strip p z)
    (h : Reach (gens c z) (x' - x) (p.a 700.001)) :
    ‖s.y t x' - s.y t x‖ ≤ (p.a 703)⁻¹ := by
  have he := vertical h
  have st := s.look.static t (x := x) hx
  by_cases hx' : x'.1 ∈ c.A 0
  · have hl := s.active_lane hx' (by change |x'.1 2 - z| ≤ _; rw [he]; exact hz)
    rw [he] at hl
    exact st.position (step (by simpa only [gens, hl] using h))
  let b := x.2 - c.phase (c.lane (x.1 2)) (x'.1 - x.1)
  rw [show s.y t x' = s.y t (x'.1, b) from s.look.flat_zoned t _ hx' _ _]
  refine st.position (x' := (x'.1, b)) ⟨he, h.flat.2.1, fun i => ?_⟩
  simp [b]
  spend []

/-- Tiny horizontal QC of position derivatives. -/
theorem tiny_y (z i) :
    QC (micro p) 400 (2 * p.T) (gens c z) (gdir (gens c z i) (s.y t))
      (strip p z ∩ c.C 950) univ (2 * (p.a 703)⁻¹) := by
  nth_rw 1 [← one_smul ℝ (gens c z)]
  exact tiny_deriv rate_one ((s.look.qc_y t z).weaken (by spend []))
    (Camera.stable _ _) inter_subset_left le_rfl
    (fun x hx v hv => s.y_delta t hx.2 hx.1 (by simpa)) i

def gauge (x : World) : World := (s.u t x, 0)

omit [p.Ready] in
theorem smooth_gauge : ContDiff ℝ ∞ (s.gauge t) :=
  (s.smooth_u t).prodMk contDiff_const

/-- A generator-frame coordinate of the relabeling perturbation. -/
def relabel (z : ℝ) (j : Gen) : World → ℝ := c.coord (c.lane z) j ∘ (s.gauge t)

/-- Perturbation of the pushforward of generator `i` (component `j`). -/
def drift (z i j) := gdir (gens c z i) (s.relabel t z j)

private theorem d_active (hz : x.1 ∈ strip p z) (hx : x.1 ∈ c.A 0)
    (h : Reach (gens c z) (x' - x) (p.a 700.001)) (j) :
    ‖s.relabel t z j x' - s.relabel t z j x‖ ≤ (p.a 701)⁻¹ := by
  have hl := s.active_lane hx hz
  have hp := (s.look.static t (x := x) (s.active_core (by norm_num) hx)).phase
    (x' := x') (step (by simpa only [gens, hl] using h))
  simp only [relabel, comp_apply, ← map_sub, hl, gauge,
    Prod.mk_sub_mk, sub_zero]
  cases j with
  | inl j =>
    rw [Camera.coord_inl, norm_div]
    spend [PiLp.norm_apply_le (s.u t x' - s.u t x) j.castSucc, s.u_norm t x, s.u_norm t x']
  | inr i =>
    rw [Camera.coord_inr, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (p.ra_pos i).ne')).mpr
      (by simpa [Real.norm_eq_abs, abs_of_pos (p.ra_pos i)] using! hp i)

private theorem rel_delta (hz : x.1 ∈ strip p z)
    (h : Reach (gens c z) (x' - x) (p.a 700.001)) (j) :
    ‖s.relabel t z j x' - s.relabel t z j x‖ ≤ (p.a 701)⁻¹ := by
  by_cases hx : x.1 ∈ c.A 0
  · exact s.d_active t hz hx h j
  by_cases hx' : x'.1 ∈ c.A 0
  · have hz' : x'.1 ∈ strip p z := by
      change |x'.1 2 - z| ≤ _
      rw [vertical h]
      exact hz
    rw [norm_sub_rev]
    exact s.d_active t hz' hx' (by simpa using reach_neg h) j
  simp only [relabel, comp_apply, gauge,
    show s.u t x = 0 from s.look.lives t _ hx _,
    show s.u t x' = 0 from s.look.lives t _ hx' _, sub_self, norm_zero]
  spend []

open ContinuousLinearMap in
/-- Tiny coefficient of generator motion, at microscopic scale. -/
theorem drift_qc {r} (hr : Rate p r) (z i j) :
    QC (micro p) 400 (2 * p.T) (r • gens c z) (s.drift t z i j)
      (strip p z) univ (2 * (p.a 701)⁻¹) := by
  refine tiny_deriv hr ?_ (Camera.stable _ _) subset_rfl (by spend [])
    (fun x hx v hv => s.rel_delta t hx (by simpa) j) i
  exact (((s.look.qc_u t z).map (inl ℝ R3 Ang)).map (c.coord (c.lane z) j)).weaken
    (by spend [show ‖inl ℝ R3 Ang‖ ≤ 1 from norm_inl_le_one .., s.ok.coord_norm (c.lane z) j])

end Scene

end Tiny

/-!
## Relabel and un-relabel in QC

Tiny drift allows us to switch coordinates at fixed time, in either
direction, at no cost in orders or generator rates. This argument takes
place in **single-angle** coordinates.
-/

section Relabel

namespace Scene

variable (s : Scene c) (t : ℝ)

variable {k n : ℕ} {r A z : ℝ} {m : World → E}

open ContinuousLinearMap in
private theorem split_drift (z i x) :
    gdir (gens c z i) (s.gauge t) x =
      ∑ j, s.drift t z i j x • gens c z j := by
  let d := fderiv ℝ (s.gauge t) x
  have hd : HasFDerivAt (s.gauge t) d x :=
    ((s.smooth_gauge t).differentiable (by simp) x).hasFDerivAt
  let w := d (gens c z i)
  have he (j) : s.drift t z i j x = c.coord (c.lane z) j w :=
    DFunLike.congr_fun (((c.coord (c.lane z) j).hasFDerivAt.comp x hd).fderiv) _
  have hw : w.1 2 = 0 := by
    let v : World →L[ℝ] ℝ := (EuclideanSpace.proj 2).comp (fst ..)
    have h := (v.hasFDerivAt.comp x hd).fderiv
    rw [show v ∘ s.gauge t = fun _ => 0 from funext (s.look.horizontal t), fderiv_fun_const] at h
    exact DFunLike.congr_fun h.symm (gens c z i)
  simp_rw [he]
  exact (c.coord_sum _ hw).symm

private theorem pushed (r : ℝ) (z i x) :
    gdir (r • gens c z i) (s.into t) x =
      r • gens c z i + ∑ j, s.drift t z i j x • r • gens c z j := by
  have eq : s.into t = id + s.gauge t :=
    funext (fun _ => Prod.ext rfl (add_zero _).symm)
  have hd := ((hasFDerivAt_id x).add
    ((s.smooth_gauge t).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [eq, gdir, hd, add_apply, map_smul (fderiv ..), ← gdir, s.split_drift, Finset.smul_sum]
  simp_rw [smul_comm r (s.drift t z i _ x)]
  rfl

private theorem pull (hk : k ≤ 397) (hn : n ≤ 2 * p.T) (hr : Rate p r) (z) :
    NearPull (micro p) k n (r • gens c z) (r • gens c z)
      (s.into t) (strip p z) univ (s.drift t z) (2 * (p.a 701)⁻¹) where
  smooth := s.smooth_into t
  push := s.pushed t r z
  qc i j := ((s.drift_qc t hr z i j).depth (by omega)).order (by omega)
  nonneg := by spend []
  small := by
    norm_num [Gen, AngIdx]
    spend [show (n : ℝ) ≤ 2 * p.T by exact_mod_cast hn, Nat.cast_nonneg (α := ℝ) n]

theorem into_qc (hk : k ≤ 397) (hn : n ≤ 2 * p.T) (hr : Rate p r)
    (hm : QC p k n (r • gens c z) m (strip p z) univ A) :
    QC p k n (r • gens c z) (m ∘ s.into t) (strip p z) univ (p.a 880.81 * A) := by
  refine (qc_from_micro (by omega)
    (QC.compose (s.pull t hk hn hr z) (by spend [] : 0 ≤ p.a 880.401) ?_ (qc_micro hm))).weaken
      (by spend [hm.nonneg])
  intro u C _ _ h b hb
  exact (s.route_enter t b).on
    (fun _ hx => by change |s.enter t _ 2 - z| ≤ _; rw [s.enter_height]; exact hx)
    hk valid_micro.pos (by rw [micro_eq]; spend []) (h b hb)

theorem back_qc (hk : k ≤ 397) (hn : n ≤ 2 * p.T) (hr : Rate p r)
    (hm : QC p k n (r • gens c z) m (strip p z) univ A) :
    QC p k n (r • gens c z) (m ∘ s.back t) (strip p z) univ (p.a 880.81 * A) := by
  have hh : QC (micro p) k n (r • gens c z) ((m ∘ s.back t) ∘ s.into t) (strip p z) univ A := by
    rw [show (m ∘ s.back t) ∘ s.into t = m by ext; simp]
    exact qc_micro hm
  refine (qc_from_micro (by omega)
    (QC.uncompose (s.pull t hk hn hr z) (by spend [] : 0 ≤ p.a 880.401) ?_
      (hm.smooth.comp (s.smooth_back t)) hh)).weaken (by spend [hm.nonneg])
  intro u C _ _ h b hb
  have e : slice u b = slice (u ∘ s.into t) b ∘ slice (s.leave t) b :=
    funext fun x => (congrArg u (s.into_back t (x, b))).symm
  rw [e]
  exact (s.route_leave t b).on
    (fun _ hx => by change |s.leave t _ 2 - z| ≤ _; rw [s.leave_height]; exact hx)
    hk valid_micro.pos (by rw [micro_eq]; spend []) (h b hb)

/-- Flatten a field. -/
theorem flatten (hk : k ≤ 397) (hm : Ultra c k m A) :
    Ultra c k (m ∘ s.back t) (p.a 880.81 * A) := by
  intro z
  rw [← one_smul ℝ (c.gen _)]
  exact s.back_qc t hk (by omega) rate_one (by rw [one_smul]; exact hm z)

/-- Restore a field after flattening. -/
theorem unflatten (hk : k ≤ 397) (hm : Ultra c k (m ∘ s.back t) A) :
    Ultra c k m (p.a 880.81 * A) := by
  intro z
  rw [← one_smul ℝ (c.gen _), ← show (m ∘ s.back t) ∘ s.into t = m by ext; simp]
  exact s.into_qc t hk (by omega) rate_one (by rw [one_smul]; exact hm z)

private theorem step_of_into {x x' : World}
    (h : Reach (gens c (x.1 2)) (s.into t x' - s.into t x) (Boost p)) :
    c.Step x x' := by
  have he : x'.1 2 = x.1 2 := by
    rw [← s.enter_height t x', ← s.enter_height t x]
    exact vertical h
  let z := x.1 2
  let w := fun i => c.coord (c.lane z) i (x' - x)
  have hb : Reach (gens c z) (x' - x) (21 * ‖w‖) :=
    Reach.of_coord (sub_eq_zero.mpr he) (fun i => norm_le_pi_norm w i)
  -- The drift bound along a path given by hb says the step in the
  -- `w` coordinates is distorted by at most half.
  have hb' : ‖w‖ ≤ Boost p + ‖w‖ / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by spend [])).mpr
    intro i
    have hd : ‖s.relabel t z i x' - s.relabel t z i x‖ ≤ ‖w‖ / 2 := by
      have hs : ContDiff ℝ ∞ (s.relabel t z i) := (c.coord _ _).contDiff.comp (s.smooth_gauge t)
      have hi := hb.value (Camera.stable _ _) hs (by spend [])
        (fun j y hy => ((s.drift_qc t rate_one z j i).eOn (mem_univ y.2)).norm_le hy)
        (x := x) (mem_strip_center p.V_pos x.1)
      rw [sub_add_cancel, dist_eq_norm] at hi
      exact hi.trans (by spend [])
    have eq : s.into t x' - s.into t x = x' - x + (s.gauge t x' - s.gauge t x) := by
      ext <;> simp [into, enter, gauge]
      abel
    have hi := h.coord i
    rw [eq, map_add, map_sub _ (s.gauge t x')] at hi
    have ht := norm_le_insert (w i + (s.relabel t z i x' - s.relabel t z i x)) (w i)
    rw [add_sub_cancel_left] at ht
    exact ht.trans (add_le_add hi hd)
  have hw : ‖w‖ ≤ 2 * Boost p := by linarith only [hb']
  exact step (hb.mono (by spend [hw]))

/-- Steps in new coordinates come from steps (with the larger allowance)
in old coordinates. -/
theorem step_back {x x' : World} (h : Reach (gens c (x.1 2)) (x' - x) (Boost p)) :
    c.Step (s.back t x) (s.back t x') := by
  apply s.step_of_into
  rw [s.into_back, s.into_back, show (s.back t x).1 2 = _ from s.leave_height t x]
  exact h

end Scene

end Relabel

/-!
## Flattened core map

The physical position in new coordinates has high QC, and even the
*differential* changes relatively little under generator steps.
-/

section Focus

namespace Scene

variable (s : Scene c) (t : ℝ)

variable {x x' : World}

/-- Flattened map on single angle. -/
def focus : World → R3 := s.y t ∘ s.back t

theorem zoned_focus : Zoned (s.focus t) (c.A 0) :=
  s.zoned_back t subset_rfl (s.look.flat_zoned t)

theorem qc_focus (z) : QC p 397 (2 * p.T) (Boost p • gens c z)
    (s.focus t) (strip p z) univ (p.a 880.82) := by
  have h := (s.look.qc_y t z).rescale (rate_boost (p := p)).pos (by spend [])
  exact (s.back_qc t le_rfl le_rfl rate_boost
    ((h.depth p.double_T).order (by decide))).weaken (by spend [])

/-- Also direct E in the larger units, needed to apply micro squeezing. -/
theorem sharp_focus (b) : Sharp p 397 (slice (s.focus t) b) (p.a 880.41) :=
  ((s.route_leave t b).comp le_rfl ((static_sharp (s.look.qc_y t) b).order (by decide))).weaken
    (by spend [])

private theorem jac_focus (x) :
    jac (s.focus t) x = jac (s.y t) (s.back t x) * jac (s.leave t) x :=
  fderiv_comp x.1 ((smooth_slice (s.smooth_y t) x.2).differentiable (by simp) _)
    ((smooth_slice (s.smooth_leave t) x.2).differentiable (by simp) x.1)

theorem sharp_d_focus (b) : Sharp p 397 (fderiv ℝ (slice (s.focus t) b)) (p.a 880.41) := by
  have eq : fderiv ℝ (slice (s.focus t) b) = fun x =>
      s.f.o.F t (s.back t (x, b)) * jac (s.leave t) (x, b) :=
    funext fun x => s.jac_focus t (x, b)
  rw [eq]
  exact (((s.route_leave t b).comp le_rfl
    ((static_sharp (s.look.qc_F t) b).order (by decide))).mul
      (s.sharp_leave t b)).weaken (by spend [])

private theorem jac_focus_eq (x) : jac (s.focus t) x = s.f.focusJac t (s.back t x) := by
  rw [s.jac_focus, s.jac_leave, s.jac_enter]
  rfl

private theorem static_back (hx : x.1 ∈ c.C 940) : Staff.Static s.f c t (s.back t x) :=
  s.look.static t ((s.leave_mem t (s.active_core (by norm_num))).mpr
    (s.ok.C.mono (by norm_num) hx))

theorem focus_inverse (hx : x.1 ∈ c.C 940) :
    ‖(jac (s.focus t) x).inverse‖ ≤ p.a 818.1 * s.R t := by
  rw [s.jac_focus, s.jac_leave, mat_inverse_mul_rev,
    (mat_isInvertible.mpr
      ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le (s.jac_enter_det t _)).ne').inverse_inverse]
  spend [s.jac_enter_norm t (s.back t x),
    show ‖(jac (s.y t) (s.back t x)).inverse‖ ≤ p.a 818 * s.R t from (s.static_back t hx).inv,
    s.depth t]

variable (hx : x.1 ∈ c.C 940) (h : Reach (gens c (x.1 2)) (x' - x) (Boost p))

include hx h

theorem relative :
    ‖(jac (s.focus t) x' - jac (s.focus t) x) * (jac (s.focus t) x).inverse‖ ≤ (p.a 701)⁻¹ := by
  rw [s.jac_focus_eq, s.jac_focus_eq]
  exact (s.static_back t hx).relative (s.step_back t h)

theorem taper {l} (hl : l ∈ Icc (80 : ℝ) 920) :
    ‖s.focus t x' - s.focus t x‖ *
      ‖(fderiv ℝ (c.C.cut l) x.1).comp (jac (s.focus t) x).inverse‖ ≤ (p.a 701)⁻¹ := by
  by_cases ha : x.1 ∈ c.A 0
  · have hp := (show (0 : ℝ) ≤ 80 by norm_num).trans hl.1
    rw [(s.ok.C.one ⟨hp, hl.2.trans (by norm_num)⟩ (s.active_core hp ha)).fderiv_eq,
      fderiv_fun_const]
    simp; spend []
  have eq : (s.back t x).1 = x.1 := s.leave_id t ha
  have hb : (s.back t x).1 ∉ c.A 0 := eq ▸ ha
  rw [s.jac_focus, s.jac_leave, s.jac_enter_id t hb, mat_inverse_one, mul_one, ← eq]
  exact (s.static_back t hx).taper (s.step_back t h) l hl

omit h hx

private theorem old_short {a a' : R3} (ha : a ∈ c.C 940)
    (hv : a' 2 = a 2) (hb : ‖a' - a‖ ≤ (p.a 819.9)⁻¹) (b) :
    ‖s.y t (a', b) - s.y t (a, b)‖ ≤ (p.a 819.5 * s.R t)⁻¹ := by
  apply norm_sub_along_segment (f := slice (s.y t) b)
    (fun z _ => (smooth_slice (s.smooth_y t) b).differentiable (by simp) z)
  intro z hz
  have hl : z ∈ c.C 950 := by
    apply s.ok.C.mono (show 940 + p.tick ≤ 950 by linarith only [p.tick_le])
    apply s.ok.C.margin (by constructor <;> norm_num) ha
    refine (convex_closedBall _ _).segment_subset (mem_closedBall_self (by spend [])) ?_ hz
    rw [mem_closedBall, dist_eq_norm]; spend [hb]
  apply ((s.look.static t (x := (z, b)) hl).hor (a' - a) (sub_eq_zero.mpr hv)).trans
  spend [hb, s.depth t]

theorem leave_close (x) : ‖s.leave t x - x.1‖ ≤ (p.a 820)⁻¹ := by
  rw [← s.enter_leave t x, enter,
    show (s.back t x).1 = s.leave t x from rfl, sub_add_cancel_left, norm_neg]
  exact s.u_norm t _

include hx

/-- Even with a change of angle, a very short horizontal step
costs less than the (time-dependent) horizontal scale. For later
localization and far suppression. -/
theorem short (hv : x'.1 2 = x.1 2) (hb : ‖x'.1 - x.1‖ ≤ (p.a 820)⁻¹) :
    ‖s.focus t x' - s.focus t x‖ ≤ (p.a 819 * s.R t)⁻¹ := by
  have hz : s.leave t x' 2 = s.leave t x 2 := by rw [s.leave_height, s.leave_height, hv]
  have hn : ‖s.leave t x' - s.leave t x‖ ≤ (p.a 819.9)⁻¹ := by
    rw [show s.leave t x' - s.leave t x =
      (s.leave t x' - x'.1) + (x'.1 - x.1) - (s.leave t x - x.1) by abel]
    spend [s.leave_close t x, s.leave_close t x', hb]
  have ha := (s.leave_mem t (s.active_core (by norm_num))).mpr hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ (s.y t (s.leave t x, x'.2)) _).trans
    ((add_le_add (s.old_short t ha hz hn _) ((s.static_back t hx).angular _)).trans
      (by spend [s.depth t]))

end Scene

end Focus

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
