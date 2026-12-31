module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes.Scene

/-!
# Wide targets: leading spectral approximation and corrections

We localize on a finite point eigenspace described by spokes. In
the broad-width case the first matrix correction is diagonal on
this basis (only radial entries can even contribute). In
the outer-width case we prepare a condition on a matrix pencil
and prove the diagonal property for one coefficient of this pencil.

including ADS locators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Static.OTame ZoomCalc.KGrow KArith
open Pack ZoomCalc Point
open scoped ComplexConjugate

variable [Zoom]

open scoped Truss Static.Backing Point.Stage

section
variable {x y : K} {z w : KC} {r : ℝ} {c : ℂ}

theorem tiny_of_zero (h : Shadows x 0) : x ≺ₖ 1 := by
  by_contra n
  have p : x ≠ 0 := by kgrow [n]
  obtain ⟨_, j⟩ := limited_iff.mpr (show x⁻¹ ≲ₖ 1 by kgrow [n])
  have := h.mul j
  rw [mul_inv_cancel₀ p, zero_mul] at this
  exact zero_ne_one (this.uniq .one)

theorem zero_of_tiny (h : x ≺ₖ 1) : Shadows x 0 := by
  obtain ⟨a, b⟩ := limited_iff.mpr h.bound
  by_cases p : a = 0
  · exact p ▸ b
  · exfalso
    kgrow [b.ne_zero p, h, limited_iff.mp (b.inv p).limited]

theorem shadow_like (h : Shadows x r) (j : y-x ≺ₖ 1) : Shadows y r := by
  simpa using (zero_of_tiny j).add h

theorem shadow_real (h : Shadows x r) : Like x (K.real r) :=
  ⟨tiny_of_zero (by simpa using h.sub (.real r)), KBound.real _⟩

theorem zero_of_small (h : z.abs ≺ₖ 1) : Shadows z 0 :=
  shadows_norm_zero_iff.mp (zero_of_tiny h)

theorem small_of_zero (h : Shadows z 0) : z.abs ≺ₖ 1 :=
  tiny_of_zero (shadows_norm_zero_iff.mpr h)

theorem shadow_shift (h : Shadows z c) (j : (w-z).abs ≺ₖ 1) : Shadows w c := by
  simpa using (zero_of_small j).add h

end

/-! ## Perturbation from the point operator -/

variable [Truss]

namespace Scene

variable (S : Scene) {b : Bool} {s e : K} {x y : Orbital}

/-- Point-operator normalization of energy. -/
def level (s e : K) := e - K.log s - offset

/-- Perturbation. -/
def patch (b : Bool) (s : K) (x : Orbital) :=
  S.V b s x - K.log s • x - H x

theorem soft_patch (b) (ps : 0 < s) (ax : SoftZ x) : SoftZ (S.patch b s x) :=
  Static.soft_sub (Static.soft_sub (S.V_soft b ps ax) (Static.soft_real ax _))
    (Kernel.soft_H ax)

theorem patch_diff (t : S.Wide b s) (ax : Smooth x) :
    knorm2 (S.patch b s x - S.flat.patch b s x) ≺ₖ[haze] 1 := by
  rw [patch, patch, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    ← sob_zero (Static.soft_sub (S.V_soft b t.pos ax.soft) (S.flat.V_soft b t.pos ax.soft))]
  otame [S.perturb t ax.soft 0, ax.sob 0, tol_haze]

theorem kip_patch_diff (t : S.Wide b s) (ax : Smooth x) (ay : Smooth y) :
    (kip2 y (S.patch b s x) - kip2 y (S.flat.patch b s x)).abs ≺ₖ[haze] 1 := by
  rw [← kip2_sub_right]
  otame [S.patch_diff t ax, S.soft_patch b t.pos ax.soft, S.flat.soft_patch b t.pos ax.soft,
    ay.soft, ay.norm]

theorem flat_small (t : S.Wide b s) (ax : Smooth x) :
    knorm2 (S.flat.patch b s x) ≺ₖ 1 := by
  obtain ⟨_, f⟩ : ∃ a, Static.Far S.flat.P S.flat.p b s a := by
    rcases t.flat with ⟨rfl, g⟩ | t
    · exact ⟨_, S.flat.stage.broad_far g.pos g.size⟩
    · exact ⟨_, S.flat.stage.outer_far t.ord _ t.pos t.size⟩
  apply (S.pool.far_norm f S.flat.ψ ax.soft).trans_strict
  otame [ax.norm, f.tiny]

theorem small (t : S.Wide b s) (ax : Smooth x) :
    knorm2 (S.patch b s x) ≺ₖ 1 := by
  rw [← sub_add_cancel (S.patch b s x) (S.flat.patch b s x)]
  otame [S.flat_small t ax, S.patch_diff t ax, S.soft_patch b t.pos ax.soft,
    S.flat.soft_patch b t.pos ax.soft]

theorem flat_expand (t : S.Wide b s) (ax : Smooth x) (y) :
    kip2 y (S.flat.patch b s x) =
      ∑ i ∈ S.opp b, S.flat.p.m i 0 •
        kip2 y (Static.shade s (S.flat.W i) (S.flat.state i) (S.flat.state i) x) := by
  have h : S.flat.patch b s x = _ := S.pool.far_eq t.pos t.price ax.soft
  rw [h, kip2_sum_right]
  exact Finset.sum_congr rfl fun i _ => kip2_real_right ..

namespace Probe
variable {S} (px : S.Probe b s e x)
include px

omit [Truss] in
theorem patch_eq :
    S.patch b s x = -Point.residual (level s e) x := by
  rw [patch, px.eigen, level, ← residual_center, neg_sub, sub_smul]

theorem pitch (a : Spoke) :
    kip2 a.state (S.patch b s x) = (level s e - a.E) • cue x a := by
  rw [px.patch_eq, kip2_neg_right, ← cue, cue_residual _ px.smooth.soft,
    ← neg_sub (level s e), neg_smul, neg_neg]

theorem away (t : S.Wide b s) {r : ℝ} (h : Shadows (level s e) r) :
    knorm2 (Point.away (cluster r) x) ≺ₖ 1 := by
  refine tiny_of_zero (localize px.smooth fun y ay => zero_of_small ?_)
  have p : Point.residual (K.real r) x =
      (level s e - K.real r) • x - S.patch b s x := by
    rw [px.patch_eq, sub_neg_eq_add,
      show level s e = K.real r + (level s e - K.real r) by karith,
      add_sub_cancel_left, Point.residual_add, add_sub_cancel]
  rw [p, kip2_sub_right, kip2_real_right]
  otame [ay.kip px.smooth, (shadow_real h).diff, S.small t px.smooth,
    S.soft_patch b t.pos px.smooth.soft, ay.soft, ay.norm]

theorem hit (t : S.Wide b s) {r : ℝ} (h : Shadows (level s e) r) :
    ∃ a : Spoke, a.e = r ∧ 1 ≲ₖ (cue x a).abs := by
  by_contra! n
  have f : knorm2 x ^ 2 ≺ₖ 1 := by
    rw [norm_split (cluster r) px.smooth.soft]
    refine .add (by otame [px.away t h]) ((KLittle.sum ?_).strict one_ne_zero)
    intro a m
    otame [n a (mem_cluster.mp m)]
  otame [px.norm, f]

theorem find (t : S.Wide b s) (h : e - K.log s ≲ₖ 1) :
    ∃ a : Spoke, Shadows (level s e) a.e ∧ 1 ≲ₖ (cue x a).abs := by
  obtain ⟨r, g⟩ := limited_iff.mpr (show level s e ≲ₖ 1 from h.sub offset_bound)
  obtain ⟨a, rfl, k⟩ := px.hit t g
  exact ⟨a, g, k⟩

theorem sees (t : S.Wide b s) {a : Spoke} (h : 1 ≲ₖ (cue x a).abs) :
    Shadows (level s e) a.e := by
  have g : (kip2 a.state (S.patch b s x)).abs ≺ₖ 1 := by
    otame [a.regular.norm, a.soft, S.soft_patch b t.pos px.smooth.soft, S.small t px.smooth]
  rw [px.pitch] at g
  apply shadow_like (.real _)
  change level s e - a.E ≺ₖ 1
  otame [h, g]

end Probe

/-- Carrier with seed spoke. -/
structure Sail (b : Bool) (s e : K) (x : Orbital) (a : Spoke) : Prop where
  probe : S.Probe b s e x
  wide : S.Wide b s
  diff : knorm2 (x - cue x a • a.state) ≺ₖ 1

theorem sail_carrier {i} (hi : i ∈ present S.P) (w : S.Wide i.side (S.W i))
    {c} (ht : i.template = seed c) :
    S.Sail i.side (S.W i) (S.cost i) (S.state i) (pick c) := by
  refine ⟨S.carrier hi, w, ?_⟩
  obtain ⟨z, -, k⟩ := seed_tuned c
  have h := (S.good hi).approx 0
  rw [ht, k] at h
  generalize pick c = a at *
  have ax := (S.carrier hi).smooth.soft
  have b : (cue (S.state i) a - z).abs ≺ₖ 1 := by
    rw [cue, ← show kip2 a.state (z • a.state) = z by rw [kip2_smul_right, a.unit, mul_one],
      ← kip2_sub_right]
    otame [a.soft, a.regular.norm, h]
  rw [← sub_sub_sub_cancel_right _ _ (z • a.state), ← sub_smul]
  otame [a.soft, a.regular.norm, h, b]

theorem sail :
    S.Sail true (S.W .broad) (S.cost .broad) (S.state .broad) (pick false) :=
  S.sail_carrier S.B S.broad.wide rfl

theorem sail_outer (p : S.P = false) (o) :
    S.Sail o.1 (S.W (.outer o)) (S.cost (.outer o)) (S.state (.outer o)) (pick o.2) :=
  S.sail_carrier (S.O p o) ((S.outer p o).wide _) rfl

namespace Sail
variable {S} {a : Spoke} (q : S.Sail b s e x a)
include q

theorem hit : 1 ≲ₖ (cue x a).abs := by
  have h := q.probe.norm
  rw [← sub_add_cancel x (cue x a • a.state)] at h
  otame [h, q.diff, q.probe.smooth.soft, a.soft, a.regular.norm]

theorem sees : Shadows (level s e) a.e := q.probe.sees q.wide q.hit

theorem like : Like (level s e) a.E := shadow_real q.sees

theorem lim : e - K.log s ≲ₖ 1 := by
  have := q.like.left
  unfold level at this
  otame [this, offset_bound]

theorem overlap (ay : Smooth y) (g : 1 ≲ₖ (cue y a).abs) : 1 ≲ₖ (kip2 x y).abs := by
  rw [← sub_add_cancel x (cue x a • a.state), kip2_add_left, kip2_smul_left, ← cue]
  have f : (kip2 (x - cue x a • a.state) y).abs ≺ₖ 1 := by
    otame [q.diff, q.probe.smooth.soft, a.soft, ay.soft, ay.norm]
  kgrow [f, q.hit, g]

end Sail

theorem Probe.overlap_broad {S : Scene} (px : S.Probe true s e x) (t : S.Broad s)
    (h : level s e - (pick false).E ≺ₖ 1) :
    1 ≲ₖ (kip2 (S.state .broad) x).abs := by
  obtain ⟨a, d, k⟩ := px.hit t.wide (shadow_like (.real (pick false).e) h)
  have e : a = pick false := by
    by_contra ne
    have f := gap_g a ne
    rw [Spoke.E, Spoke.E, d] at f
    karith [f]
  exact S.sail.overlap px.smooth (e ▸ k)

end Scene

/-! ## Broad tests -/

open Point.Flare

/-- Matrix element of the uniform trap after removing its point term. -/
def hazeForm (s t : K) (w v x y : Orbital) :=
  kip2 y (Static.shade s t w v x)

theorem haze_bound {s t} {w v x y : Orbital} (aw : SoftZ w) (av : SoftZ v)
    (ax : SoftZ x) (ay : SoftZ y) (ps : 0 < s) (pt : 0 < t) :
    (hazeForm s t w v x y).abs ≲ₖ
      qFee (t/s) * sob 4 w * sob 4 v * knorm2 x * knorm2 y := by
  have h := Static.sob_shade aw av ax ps.ne' pt.ne' Even.zero
  simp only [zero_le, max_eq_right] at h
  unfold hazeForm
  otame [h, Static.soft_shade aw av ax ps.ne' pt.ne']

theorem haze_cost {s t} {w v x y : Orbital} (aw : Smooth w) (av : Smooth v)
    (ax : Smooth x) (ay : Smooth y) (ps : 0 < s) (pt : 0 < t) :
    (hazeForm s t w v x y).abs ≲ₖ qFee (t/s) :=
  (haze_bound aw.soft av.soft ax.soft ay.soft ps pt).trans
    (by otame [aw.sob 4, av.sob 4, ax.norm, ay.norm])

variable {s t : K} {w v x y : Orbital}

theorem haze_avg (aw : SoftZ w) (av : SoftZ v) (ax : SoftZ x) (ay : SoftZ y)
    (ps : 0 < s) (pt : 0 < t) :
    hazeForm s t w v x y = avg (fun z => qError [] s t (z/2) w v x y) :=
  Static.kip2_shade aw av ax ps.ne' pt.ne' ay

theorem lifts_error (aw : Band 0 w) (av : Band 0 v) (ax : Band 0 x) (ay : Band 0 y)
    (ps : 0 < s) (pt : 0 < t) (p : Price 0 (s/t)) :
    Lifts (fun z => qError [] s t (z/2) w v x y) := by
  simp only [qError, ↓reduceIte, logTrapβ_nil]
  exact LiftsOn.sub
    ((ClearOn.const ay).ip (.trap0 le_rfl (.const aw) (.const av) (.const ax)
      (.const _) (.const _) Scene.lifts_half (fun _ _ => ps.ne')
      (fun _ _ => pt.ne') (fun _ _ => p)))
    (.mul (.const _) (.add (ClearOn.lifts_qTest (.const ax) (.const ay)
      Scene.lifts_half) (.const _)))

theorem error_swap (aw : SoftZ w) (av : SoftZ v) (ax : SoftZ x) (ay : SoftZ y)
    (ps : 0 < s) (pt : 0 < t) (θ) :
    qError [] s t θ w v x y = tap θ (qCPot t s θ x y) w v := by
  rw [qError, kip2_logTrapβ_swap aw av ax ps.ne' pt.ne' ay, tap,
    ← qCenterβ_nil ax ay aw pt.ne' ps.ne', qCenterβ, kip2_sub_right, kip2_smul_right,
    mul_comm (kip2 v w)]
  rfl

theorem lifts_spark (ax : Band 0 x) :
    Lifts (fun z => spark (z/2) x x) := by
  have h := liftsOn_qRot (u := fun _ => x) Scene.lifts_half.neg
    (ClearOn.const ax).lifts (fun _ _ => ax)
  have k := h.comp (U := Set.univ) (LiftsOn.id.pair (.const 0)) (fun _ _ => ⟨trivial, trivial⟩)
  exact .smul (.mul (.const _) (aspect_lifts.div (.const _) (fun _ _ => two_ne_zero)))
    (k.conj.mul k)

theorem hue_lim (ax : Smooth x) : hue x ≲ₖ 1 := by
  obtain ⟨z, h⟩ := avg_someC (lifts_spark ax.band)
  rw [avg, spark_diag, spark, qCross] at h
  kgrow [h, PreludeQ.ratio_lim (z/2), ax.value (-(z/2)) 0]

theorem tiny_value (ax : Smooth x) (h : knorm2 x ≺ₖ 1) (θ) :
    (qRot θ x 0).abs ≺ₖ 1 := by
  apply (abs_sob (soft_qRot ax.soft θ) _).trans_strict
  rw [sob_qRot ax.soft]
  have g := sob_interp ax.soft 0 2 1
  rw [sob_zero ax.soft] at g
  rw [zero_add] at g
  norm_num only [Nat.reduceAdd] at g
  otame [g, sob_nonneg 2 x, ax.sob 3, h]

theorem stack_center (a : Spoke) (z : a.m = 0) (c) (θ) :
    qRot θ (stack (cluster a.e) c) 0 = c a * qRot θ a.state 0 := by
  rw [stack, ← qRotLinear_apply, map_sum, Finset.sum_apply]
  simp only [map_smul, qRotLinear_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_single_of_mem _ (mem_cluster.mpr rfl) fun b m ne => ?_
  have p : b.m ≠ 0 := fun q => ne (Spoke.ext (q.trans z.symm)
    (mem_cluster.mp m) ((b.radial q).trans (a.radial z).symm))
  rw [dark p, mul_zero]

theorem spark_near (ax : Smooth x) (a : Spoke)
    (h : knorm2 (away (cluster a.e) x) ≺ₖ 1) (θ) :
    (spark θ x a.state - cue x a * spark θ a.state a.state).abs ≺ₖ 1 := by
  simp only [spark, qCross, ← smul_mul_assoc]
  by_cases z : a.m = 0
  · have f := tiny_value (regular_away _ ax) h (-θ)
    rw [away, ← qRotLinear_apply, map_sub, qRotLinear_apply, qRotLinear_apply, Pi.sub_apply,
      stack_center a z] at f
    rw [mul_left_comm (cue x a), ← mul_sub]
    kgrow [f, a.regular.value (-θ) 0, PreludeQ.ratio_lim θ]
  · rw [dark z]
    kgrow []

omit [Truss] in
theorem avg_mulC (c : KC) (f : K → KC) : avg (fun z => c * f z) = c * avg f :=
  avg_map f (LinearMap.mulLeft K c)

theorem spark_avg (ax : Smooth x) (a : Spoke) (h : knorm2 (away (cluster a.e) x) ≺ₖ 1)
    (aw : Smooth w) (tw : QTwin w w) (c : sob 2 (w-squeezed) ≺ₖ 1)
    (ps : 0 < s) (pt : 0 < t) (p : Price 0 (s/t)) (r : t / s ≺ₖ 1) :
    (hazeForm s t w w x a.state - ((t/s)^2 * hue a.state) • cue x a).abs ≺ₖ (t/s)^2 := by
  have l := lifts_error aw.band aw.band ax.band a.regular.band ps pt p
  obtain ⟨z, k⟩ := avg_someC (l.sub ((LiftsOn.const ((t/s)^2)).smul
    ((LiftsOn.const (cue x a)).mul (lifts_spark a.regular.band))))
  rw [avg_sub, ← haze_avg aw.soft aw.soft ax.soft a.soft ps pt, avg_smul, avg_mulC,
    avg, spark_diag, mul_comm (cue x a) (KC.ofK _), ← KC.smul_def, smul_smul,
    error_swap aw.soft aw.soft ax.soft a.soft ps pt] at k
  apply k.trans_strict
  rw [← sub_add_sub_cancel _ ((t/s)^2 • spark (z/2) x a.state) _, ← smul_sub]
  kgrow [spark_approx ax a.regular aw tw c pt.ne' ps.ne' r (z/2),
    spark_near ax a h (z/2)]

namespace Scene

variable (S : Scene) {e : K} {a : Spoke}

def ink := (S.d (S.flat.W .narrow))^2

omit [Truss] in
theorem ink_scale : S.ink ≐ₖ S.p.ratio^2 := by
  have := S.flat.narrow_d
  unfold ink d at *
  kgrow [this, S.flat_screen, S.flat_ratio]

omit [Truss] in
theorem ink_mist : S.ink ≐ₖ[mist] 1 := by kgrow [S.ink_scale, S.sound.ratio_mist]

omit [Truss] in
theorem ink_tiny : S.ink ≺ₖ 1 := by kgrow [S.ink_scale, S.sound.ratio_tiny]

omit [Truss] in
theorem Broad.ν {S} (w : Broad S s) : S.ν s ≐ₖ 1 := by
  unfold Scene.ν; kgrow [w.d]

omit [Truss] in
theorem ink_width (s) : (S.flat.W .narrow / s)^2 = S.ink * S.ν s := by
  rw [ink, ν, ← div_eq_mul_inv, ← div_pow, d, d,
    div_div_div_cancel_right₀ S.screen_pos.ne']

def stroke (s : K) (x y : Orbital) (i : Species) :=
  S.flat.p.m i 0 • hazeForm s (S.flat.W i) (S.flat.state i) (S.flat.state i) x y

theorem strokes {b} (t : S.Wide b s) (ax : Smooth x) (y) :
    kip2 y (S.flat.patch b s x) = ∑ i ∈ S.opp b, S.stroke s x y i :=
  S.flat_expand t ax y

theorem light_stroke (t : S.Broad s) (ax : Smooth x) (ay : Smooth y)
    (p : S.P = false) (o) :
    (S.stroke s x y (.outer o)).abs ≺ₖ S.ink := by
  have ls : K.log s ≲ₖ 1 := log_lim t.pos (t.size.trans (S.screen_unit p))
  have aw := (S.flat.carrier (S.flat.O p o)).smooth
  have pt := (S.flat.outer p o).pos
  have lt : K.log (S.flat.W (.outer o)) ≲ₖ[mist] 1 :=
    S.flat.stage.log_rad (by rw [show S.flat.P = false from p];exact outer_active o)
  unfold stroke
  otame [S.flat.sound.mass_outer o 0 p, S.ink_mist, Static.mu_mist,
    haze_cost aw aw ax ay t.pos pt, Static.fee_mist pt t.pos lt ls.up]

theorem dark_stroke (t : S.Broad s) (ax : Smooth x) (ay : Smooth y) :
    (kip2 y (S.patch true s x) - S.stroke s x y .narrow).abs ≺ₖ S.ink := by
  have j : (kip2 y (S.flat.patch true s x) - S.stroke s x y .narrow).abs ≺ₖ₀ S.ink := by
    rw [S.strokes t.wide ax,
      ← Finset.add_sum_erase _ _ (show Species.narrow ∈ S.opp true from
        Finset.mem_filter.mpr ⟨narrow_active _, by decide⟩), add_sub_cancel_left]
    refine sum_abs_little fun i m => ?_
    obtain ⟨ne, hi⟩ := Finset.mem_erase.mp m
    rcases Static.opp_cases hi with rfl | ⟨p, o, rfl⟩
    · exact (ne rfl).elim
    exact (S.light_stroke t ax ay p _).little
  rw [← sub_add_sub_cancel _ (kip2 y (S.flat.patch true s x)) _]
  kgrow [S.kip_patch_diff t.wide ax ay, j, S.ink_mist, mist_le_haze]

theorem ink_stroke (t : S.Broad s) (ax : Smooth x) (h : knorm2 (away (cluster a.e) x) ≺ₖ 1) :
    (S.stroke s x a.state .narrow -
      (S.ink * S.ν s * hue a.state) • cue x a).abs ≺ₖ S.ink := by
  have g := S.flat.good S.flat.N
  have f := Static.center_match g.centered
  have r := S.ink_width s
  have b := spark_avg ax a h (S.flat.carrier S.flat.N).smooth (f.twin f)
    (g.approx _) t.pos S.flat.narrow.pos
    (by rw [← inv_div]; kgrow [r, t.ν, S.ink_mist, mist_le_haze])
    (by otame [r, t.ν, S.ink_tiny])
  rw [r] at b
  have l : S.flat.p.m .narrow 0 - 1 ≺ₖ 1 :=
    (S.flat.sound.mass_main false 0).trans_strict mu_tiny
  rw [stroke, show S.flat.p.m .narrow 0 = (S.flat.p.m .narrow 0-1)+1 by karith,
    add_smul, one_smul, add_sub_assoc]
  kgrow [b, l, ax.cue a, hue_lim a.regular, t.ν]

theorem Probe.ink {S : Scene} (px : S.Probe true s e x) (t : S.Broad s) (hit : 1 ≲ₖ (cue x a).abs) :
    level s e - a.E - S.ink * S.ν s * hue a.state ≺ₖ S.ink := by
  have h := px.away t.wide (px.sees t.wide hit)
  have f : ((level s e - a.E - S.ink * S.ν s * hue a.state) • cue x a).abs ≺ₖ S.ink := by
    rw [sub_smul, ← px.pitch, ← sub_add_sub_cancel _ (S.stroke s x a.state .narrow) _]
    kgrow [S.dark_stroke t px.smooth a.regular, S.ink_stroke t px.smooth h]
  kgrow [f, hit]

end Scene

/-- Point-energy jump for multiplication of frequency by n. -/
def stepUp (n : ℕ) := Real.log n / 2

omit [Truss] in
theorem step_real (n) : K.real (stepUp n) = K.log n / 2 := by
  rw [stepUp, map_div₀, map_ofNat, ← K.log_real, map_natCast]

omit [Truss] in
theorem step_width {n : ℕ} {z : K} (hn : 0 < n) (p : 0 < z) :
    K.real (stepUp n) = K.log z - K.log (z / K.sqrt n) := by
  have h : 0 < (n : K) := by exact_mod_cast hn
  have s := K.sqrt_pos.mpr h
  rw [step_real, K.log_div p.ne' s.ne', sub_sub_cancel]
  have g := K.log_pow (K.sqrt n) 2
  rw [K.sq_sqrt h.le] at g
  rw [g]; karith

omit [Truss] [Zoom] in
theorem step_pos {n} (h : 2 ≤ n) : 0 < stepUp n :=
  half_pos (Real.log_pos (by exact_mod_cast (show 1 < n from h)))

omit [Truss] [Zoom] in
theorem step_two : stepUp 2 < 0.495 := by
  rw [stepUp, ← Real.log_sqrt (by positivity), Nat.cast_ofNat]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans_lt
  rw [sub_lt_iff_lt_add]
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem step_high (a : Spoke) {n} (h : 2 ≤ n)
    (e : a.e = (pick false).e + stepUp n) : 3 ≤ n := by
  rcases h.eq_or_lt with j|j
  · exfalso
    have ne : a ≠ pick false := by intro i; rw [i] at e; linarith [step_pos h]
    have g := gap_g a ne
    rw [Spoke.E, Spoke.E, e, map_add, add_le_add_iff_left, ← j] at g
    exact g.not_gt (by
      have := K.real_strictMono step_two
      norm_num [map_ofNat] at this ⊢
      exact this)
  · exact j

namespace Scene

/-- Perturbative frequency multiplication, with energy unchanged
modulo a small order. -/
structure Multiple (n : ℕ) (t d s e δ : K) : Prop where
  high : 2 ≤ n
  width : s - t / K.sqrt n ≺ₖ t * δ
  energy : e - d ≺ₖ δ

namespace Multiple
omit [Truss]
variable {n : ℕ} {t d s e δ : K} (h : Multiple n t d s e δ)

theorem root (p : 0 < n) : 0 < K.sqrt n ∧ K.sqrt n ≐ₖ 1 := by
  have k : (1 : K) ≤ n := by exact_mod_cast p
  exact ⟨K.sqrt_pos.mpr (by karith [k]), by kgrow [k]⟩

include h

theorem pos : 0 < n := Nat.lt_of_lt_of_le (by decide) h.high

theorem shift (k : δ ≲ₖ 1) (pt : 0 < t) (ps : 0 < s) :
    level s e - (level t d + K.real (stepUp n)) ≺ₖ δ := by
  rw [step_width h.pos pt, level, level, show _ - (_ + (K.log t - K.log (t / K.sqrt n))) =
    (e - d) - (K.log s - K.log (t / K.sqrt n)) by karith]
  obtain ⟨p, l⟩ := root h.pos
  have f := log_diff_bound ps (div_pos pt p) (by kgrow [h.width, l, k, pt])
  kgrow [f, h.energy, h.width, l, pt]

theorem ν {S : Scene} (k : δ ≲ₖ 1) (w : S.Broad t) :
    S.ν s - n * S.ν t ≺ₖ 1 := by
  obtain ⟨p, l⟩ := root h.pos
  have b : Like (S.d s) (S.d t / K.sqrt n) := by
    refine ⟨?_, by kgrow [w.d, l]⟩
    rw [Scene.d, Scene.d, div_right_comm t, ← sub_div]
    kgrow [w.size, h.width, k]
  have a := ((b.pow 2).inv (by kgrow [w.d, l])).diff
  rw [div_pow, K.sq_sqrt (by positivity), inv_div, div_eq_mul_inv] at a
  exact a

end Multiple

variable {S : Scene} {b : Bool} {s e t d δ : K} {n : ℕ}

theorem Sail.harmonic {a} (q : S.Sail b t d y a)
    (px : S.Probe b s e x) (w : S.Wide b s)
    (m : Multiple n t d s e δ) (k : δ ≲ₖ 1) :
    Shadows (level s e) (a.e + stepUp n) ∧
    ∃ a' : Spoke, a'.e = a.e + stepUp n ∧ 1 ≲ₖ (cue x a').abs := by
  have h := shadow_like (q.sees.add (.real (stepUp n)))
    ((m.shift k q.wide.pos w.pos).trans_bound k)
  exact ⟨h, px.hit w h⟩

omit [Truss] in
theorem harmonic_level (m : Multiple n t d s e δ) (k : δ ≲ₖ 1)
    (pt : 0 < t) (ps : 0 < s) (r : ℝ) :
    (level s e - K.real (r + stepUp n)) - (level t d - K.real r) ≺ₖ δ := by
  rw [map_add]
  convert m.shift k pt ps using 1
  karith

theorem Probe.no_broad (px : S.Probe true s e x) (w : S.Broad s)
    (m : Multiple n (S.W .broad) (S.cost .broad) s e S.ink) : False := by
  have k := S.ink_tiny.bound
  obtain ⟨-, a, j, l⟩ := S.sail.harmonic px w.wide m k
  have high : (3 : K) ≤ n := by exact_mod_cast step_high a m.high j
  have gap := hue_gap a high
  have f := (harmonic_level m k S.broad.pos w.pos (pick false).e)
  have g := px.ink w l
  rw [Spoke.E, j] at g
  have c := S.sail.probe.ink S.broad S.sail.hit
  rw [Spoke.E, ← ground_eq] at c
  have h : S.ink * S.ν (S.W .broad) * (n * hue a.state - hue ground) ≺ₖ S.ink := by
    have r : S.ink * (S.ν s - n * S.ν (S.W .broad)) * hue a.state ≺ₖ S.ink := by
      otame [m.ν k S.broad, hue_lim a.regular, S.ink_mist]
    convert ((f.sub g).add c).sub r using 1
    karith
  otame [h, gap, S.broad.ν]

end Scene

/-! ## Outer tests

We compute to order `mu`. The potentially accidental leading
clusters could be multiple. Our analysis tracks a full compressed
system in their basis of spokes.
-/

section

variable (aw : SoftZ w) (av : SoftZ v) (ax : SoftZ x) (ay : SoftZ y)
    (ps : 0 < s) (pt : 0 < t)

include aw av ax ps pt

theorem haze_ratio :
    hazeForm s t w v x y = hazeForm (s/t) 1 w v x y := by
  have e : t * (s/t) = s := mul_div_cancel₀ _ pt.ne'
  conv_lhs => rw [← e, show hazeForm _ t = hazeForm (t * (s/t)) (t*1) by rw [mul_one]]
  rw [hazeForm, hazeForm, Static.shade, Static.shade,
    avgTrap_rescale aw av ax (div_pos ps pt).ne' one_ne_zero pt.ne',
    K.log_mul pt.ne' (div_pos ps pt).ne', add_smul, add_left_comm (H x), smul_add,
    smul_comm (K.log t), add_comm _ (_ • _ • x), add_sub_add_left_eq_sub]

include ay

theorem haze_adj :
    hazeForm s t w v x y = kip2 (Static.shade s t v w y) x := by
  rw [hazeForm, Static.shade, Static.shade, kip2_sub_right, kip2_sub_left,
    kip2_avgTrap_adj aw av ax ps.ne' pt.ne' ay,
    kip2_smul_right, kip2_smul_left, kip2_conj_symm,
    kip2_add_right, kip2_add_left, kip2_real_right, kip2_real_left, Kernel.adj_H ay ax]

end

/-- Positive, unit scale. -/
structure Size (x : K) : Prop where
  pos : 0 < x
  unit : x ≐ₖ 1

omit [Truss] in
theorem Size.div (h : Size s) (k : Size t) : Size (s/t) :=
  ⟨div_pos h.pos k.pos, by kgrow [h.unit, k.unit]⟩

section
variable (aw : Smooth w) (av : Smooth v) (ax : Smooth x) (ay : Smooth y)
include aw av ax ay

theorem haze_lim (hs : Size s) (ht : Size t) :
    (hazeForm s t w v x y).abs ≲ₖ 1 :=
  (haze_cost aw av ax ay hs.pos ht.pos).trans (by otame [qFee_sqrt (t/s), ht.unit, hs.unit])

theorem error_lip (hs : Size s) (ht : Size t) (θ) :
    (qError [] s 1 θ w v x y - qError [] t 1 θ w v x y).abs ≲ₖ s-t := by
  have p := Strike.lip aw av ax ay ht.pos zero_lt_one
    (by rw [div_one];kgrow [ht.unit]) hs.pos (hs.unit.trans ht.unit.symm) θ
  simp only [qError, ↓reduceIte, logTrapβ_nil]
  rw [← Strike.form, ← Strike.form]
  rw [sub_sub_sub_comm, ← mul_sub, add_sub_add_left_eq_sub, ← sub_smul]
  kgrow [p, log_diff_bound hs.pos ht.pos (hs.unit.trans ht.unit.symm),
    ht.unit, av.kip aw, ay.kip ax]

theorem haze_lip (hs : Size s) (ht : Size t) :
    (hazeForm s 1 w v x y - hazeForm t 1 w v x y).abs ≲ₖ s-t := by
  have l {r} (h : Size r) :=
    lifts_error aw.band av.band ax.band ay.band h.pos zero_lt_one (by kgrow [h.unit])
  obtain ⟨z, g⟩ := avg_someC ((l hs).sub (l ht))
  have i {s t} := haze_avg (s := s) (t := t) aw.soft av.soft ax.soft ay.soft
  rw [avg_sub, ← i hs.pos zero_lt_one, ← i ht.pos zero_lt_one] at g
  exact g.trans (error_lip aw av ax ay hs ht _)

theorem haze_source (hs : Size s) (ht : Size t) (h : sob 4 (w-v) ≺ₖ 1) :
    (hazeForm s t w w x y - hazeForm s t v v x y).abs ≺ₖ 1 := by
  rw [← sub_add_sub_cancel _ (hazeForm s t v w x y) _]
  simp only [hazeForm]
  rw [← kip2_sub_right, ← Static.shade_sub_w,
      ← kip2_sub_right, ← Static.shade_sub_v,
      ← hazeForm, ← hazeForm]
  have d := (aw.sub av).soft
  kgrow [haze_bound d aw.soft ax.soft ay.soft hs.pos ht.pos,
    haze_bound av.soft d ax.soft ay.soft hs.pos ht.pos,
    h, aw.sob 4, av.sob 4, ax.norm, ay.norm, qFee_sqrt (t/s), hs.unit, ht.unit]

end

/-- Contribution of one opposite outer mark. -/
def splash (s t : K) (o : Bool) := hazeForm s t (seed o) (seed o)

/-- The compressed perturbation form at an outer width. -/
def sheet (k : Kit) (b : Bool) (z : K) (x y : Orbital) :=
  ∑ o : Bool, k.b (!b, o) • splash z (k.α (!b, o)) o x y

omit [Truss] in
theorem size_kit {k : Kit} (h : k.Plain) (o) : Size (k.α o) :=
  ⟨h.scale_pos o, h.scale o⟩

theorem splash_bound (hs : Size s) (ht : Size t) (o)
    (ax : SoftZ x) (ay : SoftZ y) :
    (splash s t o x y).abs ≲ₖ knorm2 x * knorm2 y :=
  let a := (seed_tuned o).regular
  (haze_bound a.soft a.soft ax ay hs.pos ht.pos).trans
    (by otame [a.sob 4, qFee_sqrt (t/s), hs.unit, ht.unit])

theorem splash_lim (hs : Size s) (ht : Size t) (o) (a d : Spoke) :
    (splash s t o a.state d.state).abs ≲ₖ 1 :=
  (splash_bound hs ht o a.soft d.soft).trans (by otame [a.one, d.one])

section

variable {k : Kit} (h : k.Plain) (b : Bool) (hs : Size s)
include h hs

theorem sheet_bound (ax : SoftZ x) (ay : SoftZ y) :
    (sheet k b s x y).abs ≲ₖ knorm2 x * knorm2 y :=
  sum_abs fun o _ => by
    otame [h.weight (!b, o), splash_bound hs (size_kit h (!b, o)) o ax ay]

theorem sheet_lim (a d : Spoke) :
    (sheet k b s a.state d.state).abs ≲ₖ 1 :=
  (sheet_bound h b hs a.soft d.soft).trans (by otame [a.one, d.one])

theorem sheet_repr (ay : SoftZ y) :
    ∃ z, ∀ x, SoftZ x → sheet k b s x y = kip2 z x := by
  refine ⟨∑ o : Bool, k.b (!b, o) • Static.shade s (k.α (!b, o)) (seed o) (seed o) y,
    fun x ax => ?_⟩
  rw [kip2_sum_left]
  refine Finset.sum_congr rfl fun o _ => ?_
  have a := (seed_tuned o).soft
  rw [splash, haze_adj a a ax ay hs.pos (h.scale_pos _), kip2_real_left]

theorem sheet_stack (ax : SoftZ x) (ay : Smooth y)
    (d : Deck) (near : knorm2 (away d x) ≺ₖ 1) :
    (sheet k b s x y - ∑ a ∈ d, sheet k b s a.state y * cue x a).abs ≺ₖ 1 := by
  obtain ⟨z, f⟩ := sheet_repr h b hs ay.soft
  have e : sheet k b s (away d x) y = _ := f _ (soft_away d ax)
  rw [away, kip2_sub_right, stack, kip2_sum_right, ← f _ ax] at e
  have g := sheet_bound h b hs (soft_away d ax) ay.soft
  refine (?_ : sheet k b s (away d x) y =
    sheet k b s x y - ∑ a ∈ d, sheet k b s a.state y * cue x a) ▸
    (show (sheet k b s (away d x) y).abs ≺ₖ 1 by otame [near, ay.norm, g])
  rw [away, stack, e]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun a _ => by
    rw [kip2_smul_right, f _ a.soft, mul_comm])

end

namespace Scene
variable (S : Scene) {z : K}

omit [Truss] in
theorem opp_sum {A : Type} [AddCommMonoid A] (f : Species → A) (p : S.P = false) (b) :
    ∑ i ∈ S.opp b, f i = f (.main (!b)) + ∑ o : Bool, f (.outer (!b, o)) := by
  rw [opp, p]
  have g (b) : Static.opp false b =
      {.main (!b), .outer (!b, true), .outer (!b, false)} := by cases b <;> decide
  rw [g, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, Fintype.sum_bool]
  all_goals cases b <;> decide

/-- Relation of an actual width s and its base width z. -/
structure Scale (s z : K) : Prop extends S.OuterWidth s where
  base : Size z
  like : Like (s/halo) z

omit [Truss] in
theorem outer_scale (p : S.P = false) (o) : S.Scale (S.W (.outer o)) (S.k.α o) := by
  refine ⟨S.outer p o, size_kit S.plain _, ?_, (S.plain.scale _).1⟩
  rw [div_sub' halo_pos.ne', W]
  kgrow [S.width_outer p o S.ψ]

theorem splash_near (g : S.Scale s z) (ax : Smooth x) (ay : Smooth y) (o) :
    (hazeForm s (S.flat.W (.outer o)) (S.flat.state (.outer o)) (S.flat.state (.outer o)) x y -
      splash z (S.k.α o) o.2 x y).abs ≺ₖ 1 := by
  let t := S.flat.W (.outer o)
  let u := S.flat.state (.outer o)
  have q : S.flat.Scale t (S.k.α o) := S.flat.outer_scale g.ord o
  have hu : Smooth u := (S.flat.carrier (S.flat.O g.ord o)).smooth
  have a : Like (s/t) (z/S.k.α o) :=
    div_div_div_cancel_right₀ halo_pos.ne' _ _ ▸ g.like.div q.like q.base.unit.2
  have r : Size (s/t) := ⟨div_pos g.pos q.pos, by otame [g.size, q.size, q.pos]⟩
  have d : sob 4 (u - seed o.2) ≺ₖ 1 := (S.flat.good (S.flat.O g.ord o)).approx _
  rw [splash, ← sub_add_sub_cancel _ (hazeForm z (S.k.α o) u u x y) _]
  have l := haze_source hu (seed_tuned _).regular ax ay g.base q.base d
  have f : (hazeForm s t u u x y - hazeForm z (S.k.α o) u u x y).abs ≺ₖ 1 := by
    rw [haze_ratio hu.soft hu.soft ax.soft g.pos q.pos,
      haze_ratio hu.soft hu.soft ax.soft g.base.pos q.base.pos]
    exact (haze_lip hu hu ax ay r (g.base.div q.base)).trans_strict a.diff
  kgrow [f, l]

theorem stroke_main (g : S.OuterWidth s) (ax : Smooth x) (ay : Smooth y) (b) :
    (S.stroke s x y (.main b)).abs ≺ₖ mu := by
  have i := present_of_active (main_active S.flat.P b)
  have a := (S.flat.carrier i).smooth
  have w : S.flat.W (.main b) ≐ₖ[mist] 1 := S.flat.stage.rad_main b
  rw [stroke]
  otame [S.flat.sound.m_main b 0, haze_cost a a ax ay g.pos (S.flat.W_pos i),
    Static.main_outer_fee w.1 g.size]

theorem stroke_outer (g : S.Scale s z) (ax : Smooth x) (ay : Smooth y) (o) :
    (S.stroke s x y (.outer o) -
      mu • S.k.b o • splash z (S.k.α o) o.2 x y).abs ≺ₖ mu := by
  rw [stroke, smul_smul, ← sub_add_sub_cancel _
    (S.flat.p.m (.outer o) 0 • splash z (S.k.α o) o.2 x y) _,
    ← smul_sub, ← sub_smul]
  have m : S.flat.p.m (.outer o) 0 - mu * S.k.b o ≺ₖ mu := S.flat.m_outer g.ord o 0
  kgrow [S.splash_near g ax ay o, m, S.plain.weight o,
    splash_bound g.base (size_kit S.plain o) o.2 ax.soft ay.soft, ax.norm, ay.norm]

theorem outer_order (g : S.Scale s z) (ax : Smooth x) (ay : Smooth y) (b) :
    (kip2 y (S.patch b s x) - mu • sheet S.k b z x y).abs ≺ₖ mu := by
  have w := g.wide b
  have j : (kip2 y (S.flat.patch b s x) - mu • sheet S.k b z x y).abs ≺ₖ mu := by
    rw [S.strokes w ax, S.opp_sum _ g.ord, add_sub_assoc, sheet,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    have l := sum_abs_little (s := Finset.univ) (fun o _ => (S.stroke_outer g ax ay (!b, o)).little)
    kgrow [l, S.stroke_main g.toOuterWidth ax ay (!b)]
  rw [← sub_add_sub_cancel _ (kip2 y (S.flat.patch b s x)) _]
  kgrow [j, S.kip_patch_diff w ax ay, mu_sq, halo_pos, haze_halo, halo_mist]

variable {S} {b : Bool} {e : K} {r : ℝ} {a : Spoke}

/-- Energy shift divided by mu. -/
def trim (s e : K) (r : ℝ) := (level s e - K.real r)/mu

theorem Probe.project (px : S.Probe b s e x) (g : S.Scale s z)
    (d : Deck) (h : knorm2 (Point.away d x) ≺ₖ 1) (m : a.e = r) :
    (trim s e r • cue x a - ∑ i ∈ d, sheet S.k b z i.state a.state * cue x i).abs ≺ₖ 1 := by
  have f := S.outer_order g px.smooth a.regular b
  rw [px.pitch, Spoke.E, m,
    ← div_mul_cancel₀ (level s e - K.real r) mu_pos.ne',
    ← trim, mul_comm _ mu, mul_smul, ← smul_sub] at f
  rw [← sub_add_sub_cancel _ (sheet S.k b z x a.state) _]
  kgrow [f, sheet_stack S.plain b g.base px.smooth.soft a.regular d h]

theorem Sail.trim_near (q : S.Sail b s e x a) (g : S.Scale s z) :
    (↑(trim s e a.e) - sheet S.k b z a.state a.state).abs ≺ₖ 1 := by
  have h := q.probe.project g {a} (by simpa [away, stack] using q.diff) (a := a) rfl
  rw [Finset.sum_singleton, KC.smul_def, ← sub_mul] at h
  kgrow [h, q.hit]

omit [Truss] in
theorem Multiple.scale {n d} (m : Multiple n t d s e mu)
    (w : S.OuterWidth s) (g : S.Scale t z) :
    S.Scale s (z / K.sqrt n) := by
  obtain ⟨p, l⟩ := root m.pos
  refine ⟨w, g.base.div ⟨p, l⟩, Like.trans ?_ (g.like.div (.refl l.1) l.2)⟩
  rw [div_right_comm]
  refine ⟨?_, ?_⟩
  · rw [← sub_div]
    kgrow [m.width, mu_tiny, g.size]
  · kgrow [g.size, l]

end Scene

/-- Compressed cluster for an accidental resonance at an outer mark. -/
def pile (a : Spoke) (n : ℕ) := cluster (a.e + stepUp n)

/-- Matrix action before taking standard parts. -/
def pencil (k : Kit) (o : Outer) (a : Spoke) (n : ℕ) (c : Spoke → KC) (i : Spoke) :=
  sheet k o.1 (k.α o) a.state a.state * c i -
    ∑ j ∈ pile a n, sheet k o.1 (k.α o / K.sqrt n) j.state i.state * c j

def Intact (k : Kit) : Prop :=
  ∀ o a n, 2 ≤ n → ∀ c : Spoke → KC, (∀ i, (c i).abs ≲ₖ 1) →
    (∀ i ∈ pile a n, (pencil k o a n c i).abs ≺ₖ 1) →
    ∀ i ∈ pile a n, (c i).abs ≺ₖ 1

namespace Scene

variable {S : Scene} {o : Outer} {e : K} {n : ℕ}

theorem Probe.banned (px : S.Probe o.1 s e x) (w : S.OuterWidth s)
    {d a} (q : S.Sail o.1 t d y a) (g : S.Scale t (S.k.α o))
    (m : Multiple n t d s e mu) (h : Intact S.k) : False := by
  obtain ⟨j, i, l, f⟩ := q.harmonic px (w.wide _) m mu_tiny.bound
  have r : trim t d a.e - trim s e (a.e + stepUp n) ≺ₖ 1 := by
    rw [← neg_sub (trim s ..), trim, trim, ← sub_div]
    otame [harmonic_level m mu_tiny.bound g.pos w.pos a.e]
  have diff :
      (sheet S.k o.1 (S.k.α o) a.state a.state - ↑(trim s e (a.e+stepUp n))).abs ≺ₖ 1 := by
    rw [← sub_add_sub_cancel _ (↑(trim t d a.e)) _,
      ← neg_sub (KC.ofK (trim t d a.e)), ← KC.ofK_sub]
    kgrow [r, q.trim_near g]
  refine (?_ : (cue x i).abs ≺ₖ 1) f
  refine h o a n m.high (cue x) px.smooth.cue ?_ i (mem_cluster.mpr l)
  intro u hu
  have p := px.project (m.scale w g) (pile a n) (px.away (w.wide _) j) (mem_cluster.mp hu)
  rw [KC.smul_def] at p
  rw [pencil, ← sub_add_sub_cancel _ (↑(trim s e (a.e+stepUp n)) * cue x u) _, ← sub_mul]
  kgrow [diff, px.smooth.cue u, p]

theorem Probe.no_outer (px : S.Probe o.1 s e x) (w : S.OuterWidth s)
    (m : Multiple n (S.W (.outer o)) (S.cost (.outer o)) s e mu)
    (h : Intact S.k) : False :=
  px.banned w (S.sail_outer w.ord o) (S.outer_scale w.ord o) m h

end Scene

/-! ## Contribution of the ground-state source -/

def dropTrap (s t : K) := avgTrap s t ground ground

namespace Drop
variable (ps : 0 < s) (pt : 0 < t)
include ps pt

theorem soft (ax : SoftZ x) : SoftZ (dropTrap s t x) :=
  soft_avgTrap ground_tuned.soft ground_tuned.soft ax ps.ne' pt.ne'

theorem packet : PacketOp (dropTrap s t) :=
  ⟨soft ps pt, fun ay => ⟨_, soft ps pt ay, fun ax =>
    kip2_avgTrap_adj ground_tuned.soft ground_tuned.soft ax ps.ne' pt.ne' ay⟩⟩

theorem orth {a : Y → Y} (h : KOrth a) (ax : SoftZ x) :
    dropTrap s t (oPull a x) = oPull a (dropTrap s t x) := by
  have g : oPull a ground = ground := funext fun _ => ground_radial (h _ _)
  unfold dropTrap
  rw [← avgTrap_pull ground_tuned.soft ground_tuned.soft ax ps.ne' pt.ne' h, g]

theorem mirror (ax : SoftZ x) :
    dropTrap s t (Point.M x) = Point.M (dropTrap s t x) := orth ps pt orth_mirror ax

theorem spin {m} (ax : SoftZ x) (h : Spin m x) :
    Spin m (dropTrap s t x) := by
  refine (spin_iff (soft ps pt ax)).mpr fun θ y => ?_
  change oPull (turn θ) (dropTrap s t x) y = _
  rw [← orth ps pt (orth_turn _) ax,
    show oPull (turn θ) x = KC.phase (θ*m) • x from funext (h.turn ax θ),
    (packet ps pt).map_smul ax]
  rfl

theorem duo_map (o) (ax : SoftZ x) :
    dropTrap s t (duo o x) = duo o (dropTrap s t x) := by
  have p := packet ps pt
  have a := Static.soft_real (soft_M ax) (sign o)
  rw [duo, duo, p.map_real (Static.soft_add ax a), p.map_add ax a,
    p.map_real (soft_M ax), mirror ps pt ax]

theorem sector (a : Spoke) : Sector a.m (dropTrap s t a.state) := by
  have h := a.toPoem.soft
  have b := both_spin (spin ps pt h a.toPoem.spin)
  rw [Spoke.state]
  split
  · exact b
  · rw [duo_map ps pt _ h]
    exact duo_sector _ (soft ps pt h) b

theorem parity (a : Spoke) : Parity a.odd (dropTrap s t a.state) := by
  rw [Parity, ← mirror ps pt a.soft, a.parity, (packet ps pt).map_real a.soft]

theorem off {a d : Spoke} (h : a.e = d.e) (ne : a ≠ d) :
    kip2 a.state (dropTrap s t d.state) = 0 := by
  by_contra e
  have g := soft ps pt d.soft
  exact ne (Spoke.ext (a.sector.eq (sector ps pt d) a.soft g e) h
    (a.parity.eq (parity ps pt d) a.soft g e))

end Drop

theorem splash_false (a d : Spoke) (s t) :
    splash s t false d.state a.state =
      kip2 a.state (dropTrap s t d.state) -
        (d.E + offset + K.log s) • kip2 a.state d.state := by
  change kip2 a.state (Static.shade _ _ ground ground d.state) = _
  rw [Static.shade, ground_tuned.unit, one_smul, H_of_J d.E d.eigen, ← add_smul,
    kip2_sub_right, kip2_real_right]
  rfl

theorem splash_diagonal (ps : 0 < s) (pt : 0 < t)
    {a d : Spoke} (h : a.e = d.e) (ne : a ≠ d) :
    splash s t false d.state a.state = 0 := by
  rw [splash_false, Drop.off ps pt h ne, a.orth d ne, smul_zero, sub_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes
