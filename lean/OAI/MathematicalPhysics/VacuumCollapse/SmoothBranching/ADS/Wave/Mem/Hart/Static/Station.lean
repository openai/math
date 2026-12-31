module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Mesh

/-!
# Stationary chambers

Reflecting proof (ADS hmem). Parts:
- Model: Individual diagonals: the spectral model
- Compare: Comparison against mass changes
- Sector: Reflection sectors and lowest modes
- Build: Unmodulated stationary solution
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame OClear ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Model — Individual diagonals: the spectral model

Reflecting proof, ADS hmem. From the quadratic and point barriers
to the individual eigenpair, after suitable spectral shifts and
rescalings. These estimates are uniform in order of magnitude in
each zoom (so constants can be read in the growth sense).

In particular this is a tool for *finding* the stationary states
as well as proving nondegeneracy:

* a minimizer in an appropriate sector has appreciable overlap with
  the template;
* a phase-fixed eigenvector then has to be close to it;
* the proximity, uniqueness and stability estimates apply to
  individual stationary states regardless of how found.

Here we just do the estimates, including for Galerkin stationary
equations.
-/

section Model

open scoped Backing
variable [Zoom]

/-- Barrier gap chosen on a species. -/
def step : Species → K
  | .narrow | .sat => Point.gap
  | .broad => pointGap false
  | .outer o => pointGap o.2

/-- Sector for barrier. -/
def AllowedDir (i : Species) (v : Orbital) : Prop :=
  i.cart = true → Point.Vertical v

/-- The barrier, regularity and residual features we use.
Here `A` is already recentered, scaled, and shifted. -/
structure Model (i : Species) (A : Op) (j : ℕ) : Prop where
  form : Form A
  barrier {v} : Ceil v → AllowedDir i v →
    0.996 * step i * knorm2 v ^ 2 ≤ score A v + step i * (kip2 i.template v).abs ^ 2
  ellipse : Elliptic j A
  trial : sob j (A i.template) ≺ₖ 1

structure Trial (i : Species) (w : Orbital) : Prop where
  gal : Ceil w
  norm : knorm2 w = 1
  dir : AllowedDir i w
  phase : (kip2 i.template w).im = 0
  pos : 0 < (kip2 i.template w).re
  overlap : (kip2 i.template w).re ≐ₖ 1

structure Mode (i : Species) (A : Op) (w : Orbital) (e : K) : Prop
    extends Trial i w where
  eigen : cut (A w) = e • w

variable {i : Species} {A : Op} {j : ℕ} {e : K} {v w : Orbital}

theorem AllowedDir.actual (h : Centered i v) : AllowedDir i v :=
  fun c y => by rw [(h y).2]; simp [Species.parity, c]

theorem AllowedDir.all (h : i.cart = false) (v : Orbital) : AllowedDir i v :=
  fun c => by simp [h] at c

theorem AllowedDir.sub (hv : AllowedDir i v) (hw : AllowedDir i w) :
    AllowedDir i (v-w) :=
  fun c y => by rw [Pi.sub_apply, hv c y, hw c y, Pi.sub_apply]; abel

theorem AllowedDir.real (hv : AllowedDir i v) (c : K) : AllowedDir i (c • v) :=
  fun b y => by rw [Pi.smul_apply, hv b y, smul_neg]; rfl

variable [Backing]

omit [Backing] in
theorem cut_eq (hv : Ceil v) : cut v = v := hv.proj

theorem cut_adj (h : Form A) (hv : Ceil v) (hw : SoftZ w) :
    kip2 v (cut (A w)) = kip2 (A v) w :=
  (ip_cut hv (h.soft hw)).trans (h.adj hv.soft hw)

theorem norm_diff_le (hv : SoftZ v) (hw : SoftZ w) :
    |knorm2 v - knorm2 w| ≤ knorm2 (v-w) := by
  rw [← sob_zero hv, ← sob_zero hw, ← sob_zero (soft_sub hv hw)]
  have p := sob_add_le (soft_sub hv hw) hw 0
  have n := sob_sub_le hv (soft_sub hv hw) 0
  rw [sub_add_cancel] at p
  rw [sub_sub_cancel] at n
  exact abs_le.mpr ⟨by linarith only [n], by linarith only [p]⟩

theorem step_pos (i) : 0 < step i := by
  cases i
  · exact Point.Apex.peak.gap_pos
  · exact pointGap_pos _
  · exact pointGap_pos _
  · exact Point.Apex.peak.gap_pos

theorem step_size (i) : step i ≐ₖ 1 := by
  cases i
  · exact Point.Apex.peak.gap_bound
  · exact pointGap_size _
  · exact pointGap_size _
  · exact Point.Apex.peak.gap_bound

theorem template_norm (i) : knorm2 (Species.template i) = 1 :=
  (ip_unit i.template_soft).mp i.template_unit

theorem template_trial (i) : Trial i i.template where
  gal := template_ceil i
  norm := template_norm i
  dir := .actual i.template_centered
  phase := by rw [i.template_unit]; simp
  pos := by rw [i.template_unit]; simp
  overlap := by rw [i.template_unit, KC.one_re]

namespace Model
variable (m : Model i A j)
include m

theorem trial_norm : knorm2 (A i.template) ≺ₖ 1 :=
  (norm_weaker (m.form.soft i.template_soft) j).trans_strict m.trial

theorem trial_score : score A i.template ≺ₖ 1 := by
  rw [score]
  otame [m.trial_norm, m.form.soft i.template_soft, i.template_soft, template_norm i]

/-- A low score enforces appreciable overlap. -/
theorem overlap (hv : Ceil v) (dir : AllowedDir i v) (nv : knorm2 v = 1)
    (low : score A v ≤ score A i.template) :
    (kip2 i.template v).abs ≐ₖ 1 := by
  have b := (m.barrier hv dir).trans (add_le_add_left low _)
  rw [nv, one_pow, mul_one] at b
  have lo : 1 ≲ₖ (kip2 i.template v).abs := by
    kgrow [step_pos i, step_size i, b, m.trial_score]
  exact ⟨by otame [i.template_soft, template_norm i, nv], lo⟩

theorem energy (hw : Mode i A w e) : e ≲ₖ knorm2 (A i.template) := by
  have eq := cut_adj m.form (template_ceil i) hw.gal.soft
  rw [hw.eigen, kip2_real_right] at eq
  have x := congrArg KC.re eq
  rw [KC.smul_re] at x
  otame [x, hw.overlap, hw.norm, m.form.soft i.template_soft, hw.gal]

theorem tiny (hw : Mode i A w e) : e ≺ₖ 1 := (m.energy hw).trans_strict m.trial_norm

/-- Sobolev control by template overlap and residual. -/
theorem control (he : e ≺ₖ 1) (hv : Ceil v) (dir : AllowedDir i v) :
    sob j v ≲ₖ (kip2 i.template v).abs + sob j (cut (A v - e • v)) := by
  let f := cut (A v - e • v)
  have t := (m.form.shift e).soft hv.soft
  have s : score A v = (kip2 v f).re + e * knorm2 v ^ 2 := by
    change score A v = (kip2 v (cut (shift A e v))).re + _
    rw [ip_cut hv t, ← score, score_shift hv.soft, sub_add_cancel]
  have a : knorm2 v ^ 2 ≲ₖ score A v + step i * (kip2 i.template v).abs ^ 2 := by
    kgrow [step_pos i, step_size i, m.barrier hv dir]
  have ff : Ceil f := cut_span t
  change _ ≲ₖ _ + sob j f
  otame [a, step_size i, s, he, norm_weaker ff.soft j, m.ellipse he.bound hv]

/-- A bordered estimate; test against template for the scalar component. -/
theorem border {x : Orbital} {b : K} (he : e ≺ₖ 1)
    (hv : Trial i v) (bv : sob j v ≲ₖ 1) (hx : Ceil x) (dir : AllowedDir i x)
    (orth : kip2 i.template x = 0) (r : Orbital) (hr : SoftZ r)
    (eq : cut (A x - e • x) = r + b • v) :
    sob j x + |b| ≲ₖ sob j r := by
  have t := soft_sub (m.form.soft hx.soft) (soft_real hx.soft e)
  have E := i.template_soft
  have z := ip_cut (template_ceil i) t
  rw [kip2_sub_right, kip2_real_right, orth, smul_zero, sub_zero, m.form.adj E hx.soft,
    eq, kip2_add_right, kip2_real_right] at z
  have y := congrArg KC.re z
  rw [KC.add_re, KC.smul_re, add_comm, ← eq_sub_iff_add_eq] at y
  have s := m.control he hx dir
  rw [orth, KC.abs_zero, zero_add, eq] at s
  otame [s, y, hv.overlap, hv.gal, bv, template_norm i, m.form.soft E, m.trial_norm,
    norm_weaker hr j, norm_weaker hx.soft j]

/-- Proximity by residual against any other quasimode
(in particular against the template). Scale the latter first
so the difference is orthogonal to template. -/
theorem compare (hw : Mode i A w e) (hv : Trial i v) (bv : sob j v ≲ₖ 1) (d : K) :
    sob j (w-v) + |e-d| ≲ₖ sob j (cut (A v - d • v)) := by
  let c := (kip2 i.template w).re / (kip2 i.template v).re
  have cp : 0 < c := div_pos hw.pos hv.pos
  have cs : c ≐ₖ 1 := by unfold c; otame [hw.overlap, hv.overlap]
  let x := w - c • v
  have hx : Ceil x := hw.gal.sub (hv.gal.smulK _)
  have dir : AllowedDir i x := hw.dir.sub (hv.dir.real c)
  have orth : kip2 i.template x = 0 := by
    unfold x
    rw [kip2_sub_right, kip2_real_right, sub_eq_zero]
    apply KC.ext
    · unfold c; rw [KC.smul_re, div_mul_cancel₀ _ hv.pos.ne']
    · rw [KC.smul_im, hw.phase, hv.phase, mul_zero]
  let f := cut (A v - d • v)
  have ff : Ceil f := cut_span ((m.form.shift d).soft hv.gal.soft)
  have eq : cut (A x - e • x) = (-c) • f + (c*(e-d)) • v := by
    rw [cut_sub, cut_real, cut_eq hx]
    unfold x f
    rw [m.form.linear.map_sub hw.gal.soft (soft_real hv.gal.soft c),
      m.form.linear.map_real hv.gal.soft, cut_sub, hw.eigen, cut_real, cut_sub, cut_real,
      cut_eq hv.gal]
    module
  have b := m.border (m.tiny hw) hv bv hx dir orth _ (soft_real ff.soft _) eq
  have a : |c-1| ≤ knorm2 x := by
    have z := norm_diff_le hw.gal.soft (soft_real hv.gal.soft c)
    rwa [hw.norm, knorm2_smulK, abs_of_pos cp, hv.norm, mul_one, abs_sub_comm 1] at z
  rw [show w-v = x + (c-1) • v by unfold x; module]
  change _ ≲ₖ sob j f
  otame [a, b, hv.gal, bv, cs, norm_weaker hx.soft j]

theorem compare_eq (hw : Mode i A w e) (hv : Trial i v) (bv : sob j v ≲ₖ 1)
    {d : K} {y : Orbital} (sy : SoftZ y) (hy : cut y = d • v) :
    sob j (w-v) + |e-d| ≲ₖ sob j (A v - y) := by
  refine (m.compare hw hv bv d).trans ?_
  rw [cut_sub, cut_real, cut_eq hv.gal, ← hy, ← cut_sub]
  exact sob_cut (soft_sub (m.form.soft hv.gal.soft) sy) _

theorem proximity (hw : Mode i A w e) : sob j (w - i.template) ≲ₖ sob j (A i.template) := by
  have b := m.compare hw (template_trial i) (i.template_sob j) 0
  rw [zero_smul, sub_zero] at b
  otame [b, m.form.soft i.template_soft]

theorem near (hw : Mode i A w e) : sob j (w - i.template) ≺ₖ 1 :=
  (m.proximity hw).trans_strict m.trial

theorem close (hw : Mode i A w e) : knorm2 (w - i.template) ≺ₖ 1 :=
  (norm_weaker (soft_sub hw.gal.soft i.template_soft) j).trans_strict (m.near hw)

private theorem tiny_inner (hw : Mode i A w e) (hv : Ceil v)
    (orth : kip2 w v = 0) : (kip2 i.template v).abs ≺ₖ₀ knorm2 v := by
  rw [show kip2 i.template v = -kip2 (w - i.template) v by
    rw [kip2_sub_left, orth, zero_sub, neg_neg]]
  otame [m.close hw, i.template_soft, hw.gal]

theorem tangent_score (hw : Mode i A w e) (hv : Ceil v)
    (dir : AllowedDir i v) (orth : kip2 w v = 0) :
    0.994 * step i * knorm2 v ^ 2 ≤ score (shift A e) v := by
  have pos := step_pos i
  have b : |step i * (kip2 i.template v).abs ^ 2 + e * knorm2 v ^ 2| ≤
      step i * knorm2 v ^ 2 / 500 :=
    le_of_little (by otame [step_size i, m.tiny_inner hw hv orth, m.tiny hw]) (by positivity)
  rw [score_shift hv.soft]
  linarith only [m.barrier hv dir, (abs_le.mp b).2]

theorem tangent (hw : Mode i A w e) (hv : Ceil v)
    (dir : AllowedDir i v) (orth : kip2 w v = 0) :
    sob j v ≲ₖ sob j (cut (A v - e • v)) := by
  otame [m.control (m.tiny hw) hv dir, m.tiny_inner hw hv orth, norm_weaker hv.soft j]
end Model

/-! ### Model constructors -/

open Point hiding step

variable {P : Bool} {p : Pairing} {u : States} {J : ℕ} {s ψ a : K}

theorem Stage.small_model_gap (h : Stage P p u J)
    (hs : 0 < s) (hn : s ≺ₖ p.screen) (hj : j ≤ J) (hi : i = .narrow ∨ i = .sat) :
    Model i (shift (p.smallTarget P u s ψ) gap) j := by
  have t : i.template = squeezed := by rcases hi with rfl | rfl <;> rfl
  have g : step i = gap := by rcases hi with rfl | rfl <;> rfl
  refine ⟨(h.small_form hs hn ψ).shift gap, fun hv _ => ?_,
    Elliptic.shift (h.small_elliptic hs hn ψ hj) Apex.peak.gap_bound.1, ?_⟩
  · rw [score_shift hv.soft, t, g]
    linarith only [h.small_barrier hs hn ψ hv]
  · rw [t]
    obtain ⟨x, b⟩ := h.small_trial hs hn ψ hj
    exact b.trans_strict (h.tiny_rate hn x)

/-- Point-trap energy shift chosen for species with width in far regime. -/
def levelZero (i : Species) := energy (seed i.cart)

theorem Pool.far_model (h : Pool P p u J) {b : Bool} (f : Far P p b s a)
    (hj : Enough J j) (hi : i = .broad ∨ ∃ o, i = .outer o) :
    Model i (shift (p.farTarget P u b s ψ) (levelZero i)) j := by
  have t : i.template = seed i.cart := by rcases hi with rfl | ⟨_, rfl⟩ <;> rfl
  have g : step i = pointGap i.cart := by rcases hi with rfl | ⟨_, rfl⟩ <;> rfl
  refine ⟨(h.far_form f ψ).shift _, fun hv d => ?_,
    Elliptic.shift (h.far_elliptic f ψ hj) (Apex.peak.bound _), ?_⟩
  · rw [score_shift hv.soft, levelZero, t, g]
    linarith only [h.far_barrier f ψ i.cart hv.soft d]
  · rw [t]
    exact (h.far_trial f ψ i.cart hj).trans_strict f.tiny

/-! ### Rescaling -/

/-- Returning from a model to a raw trap. -/
def Scale (V A : Op) (q : K) : Prop :=
  0 < q ∧ ∃ c : K, ∀ v, V v = q • A v + c • v

omit [Backing] in
theorem raw_score {V : Op} {q c : K}
    (E : ∀ v, V v = q • A v + c • v)
    (hw : kip2 w w = 1) :
    score V w = q * score A w + c := by
  rw [score, E, kip2_add_right, kip2_real_right, kip2_real_right, KC.add_re, KC.smul_re,
    hw, KC.smul_re, KC.one_re, mul_one, score]

namespace Scale
omit [Backing]
variable {V : Op} {q : K} (r : Scale V A q)
include r

theorem sub (hw : kip2 w w = 1) (v) :
    V v - score V w • v = q • (A v - score A w • v) := by
  obtain ⟨c, E⟩ := r.2
  rw [raw_score E hw, E]
  module

theorem le_iff (hv : kip2 v v = 1) (hw : kip2 w w = 1) :
    score V v ≤ score V w ↔ score A v ≤ score A w := by
  obtain ⟨c, E⟩ := r.2
  rw [raw_score E hv, raw_score E hw, add_le_add_iff_right, mul_le_mul_iff_right₀ r.1]

theorem eigen (hw : Ceil w) (nw : kip2 w w = 1)
    (eq : cut (V w) = score V w • w) : cut (A w) = score A w • w := by
  have e := congrArg cut (r.sub nw w)
  rw [cut_sub, cut_real, cut_real, cut_sub, cut_real, cut_eq hw, eq, sub_self] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left r.1.ne')
end Scale

omit [Backing] in
theorem scale_small_eq (hp : 0 < (s/p.screen)^2) (v) :
    p.potential P u u false s ψ v =
      (s/p.screen)^2 • shift (p.smallTarget P u s ψ) gap v +
        (p.center P u ψ + (s/p.screen)^2 * gap) • v := by
  rw [shift, Pairing.smallTarget, smul_sub, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  module

omit [Backing] in
theorem scale_small (hp : 0 < (s/p.screen)^2) :
    Scale (p.potential P u u false s ψ)
      (shift (p.smallTarget P u s ψ) gap) ((s/p.screen)^2) :=
  ⟨hp, _, scale_small_eq hp⟩

omit [Backing] in
theorem scale_far {b} (e) :
    Scale (p.potential P u u b s ψ) (shift (p.farTarget P u b s ψ) e) 1 := by
  refine ⟨zero_lt_one, K.log s + e, fun v => ?_⟩
  rw [shift, Pairing.farTarget]
  module

/-! ### On active species -/

/-- Scaled model operator for active carrier, unmodulated. -/
def scaled (P : Bool) (p : Pairing) (u : States) (i : Species) : Op :=
  if i = .narrow then shift (p.smallTarget P u (rad p i) 0) gap
  else shift (p.farTarget P u i.side (rad p i) 0) (levelZero i)

/-- Corresponding eigenvalue. -/
def eta (P : Bool) (p : Pairing) (u : States) (i : Species) : K :=
  score (scaled P p u i) (u i 0)

/-- Scaling. -/
def tau (p : Pairing) (i : Species) : K :=
  if i = .narrow then p.ratio ^ 2 else 1

namespace Stage
variable (h : Stage P p u J)
include h

theorem op_form (hi : i ∈ present P) (ψ) : Form (p.op P u i ψ) :=
  h.form (h.S.width_pos hi ψ) (h.S.width_price hi ψ) i.side ψ

theorem diag_form (hi : i ∈ active P) (ψ) : Form (p.diagonal P u i ψ) :=
  (h.op_form (present_of_active hi) ψ).shift _

section
omit [Backing]
theorem narrow_pos : 0 < rad p .narrow := h.rad_pos (narrow_active P)
theorem narrow_regime : rad p .narrow ≺ₖ p.screen := by
  rw [rad, h.S.narrow_eq]
  kgrow [h.S.ratio_tiny, h.S.screen_pos]
theorem tau_pos (i) : 0 < tau p i := by
  unfold tau; split
  · exact pow_pos h.S.ratio_pos _
  · exact zero_lt_one
theorem tau_mist (i) : tau p i ≐ₖ[mist] 1 := by
  unfold tau; split <;> kgrow [h.S.ratio_mist]
theorem tau_bound (i) : tau p i ≲ₖ 1 := by
  unfold tau; split <;> kgrow [h.S.ratio_tiny]
end

theorem broad_regime : Far P p true (rad p .broad) (slipRoot ^ 3) :=
  h.broad_far h.S.screen_pos (KSame.refl _)

theorem outer_regime (hp : P = false) (o) :
    Far P p o.1 (rad p (.outer o)) mu :=
  h.outer_far hp _ (h.rad_pos (hp.symm ▸ outer_active o)) (h.rad_outer hp o)

omit [Backing] in
theorem scale (i) : Scale (p.op P u i 0) (scaled P p u i) (tau p i) := by
  rw [scaled, tau]
  split
  · subst i; exact scale_small (pow_pos h.S.ratio_pos _)
  · exact scale_far _

omit [Backing] in
theorem diagonal (hi : i ∈ active P) (v) :
    p.diagonal P u i 0 v = tau p i • (scaled P p u i v - eta P p u i • v) :=
  (h.scale i).sub (h.unit hi 0) v

theorem norm (hi : i ∈ active P) (ψ) : knorm2 (u i ψ) = 1 :=
  (ip_unit (h.soft hi ψ)).mp (h.unit hi ψ)
end Stage

namespace Pool
variable (h : Pool P p u J)
include h

theorem model (hi : i ∈ active P) (hj : Enough J j) :
    Model i (scaled P p u i) j := by
  rcases active_cases hi with rfl | rfl | ⟨hp, o, rfl⟩
  · exact h.small_model_gap h.narrow_pos h.narrow_regime hj.1 (.inl rfl)
  · exact h.far_model h.broad_regime hj (.inl rfl)
  · exact h.far_model (h.outer_regime hp o) hj (.inr ⟨_, rfl⟩)

theorem model0 (hi : i ∈ active P) : Model i (scaled P p u i) 0 :=
  h.model hi (enough_even (Nat.zero_le _) .zero)

theorem broad_trial (hj : Enough J j) :
    sob j (scaled P p u .broad ground) ≲ₖ slipRoot ^ 3 :=
  h.far_trial h.broad_regime _ false hj

theorem outer_trial (hp : P = false) (o) (hj : Enough J j) :
    sob j (scaled P p u (.outer o) (seed o.2)) ≲ₖ mu :=
  h.far_trial (h.outer_regime hp o) _ o.2 hj

theorem narrow_trial (hb : sob J (u .broad 0 - ground) ≲ₖ slipRoot ^ 2)
    (hj : j ≤ J) :
    sob j (scaled P p u .narrow squeezed) ≲ₖ slipRoot ^ 2 := by
  obtain ⟨x, b⟩ := h.small_trial h.narrow_pos h.narrow_regime 0 hj
  refine b.trans ?_
  rw [nearRate, h.const (broad_active P)]
  change p.ratio ^ 2 + mu + _ ≲ₖ _
  otame [hb, h.S.ratio_hi, slipRoot_pow, slipRoot_tiny, mu_mist, slipRoot_mist]
end Pool

/-! ### Equilibria -/

def Pure (v : Orbital) : Prop := ∀ y, (v y).im = 0

omit [Backing] in
theorem ip_im (hv : Pure v) (hw : Pure w) : (kip2 v w).im = 0 := by
  rw [kip2_kc, im_integralZ]
  unfold Pure at hv hw
  simp [hv, hw]

theorem trial_near (hv : Ceil v) (nv : knorm2 v = 1) (dv : AllowedDir i v)
    (ph : (kip2 i.template v).im = 0) (close : knorm2 (v-i.template) ≺ₖ 1) :
    Trial i v := by
  have c : (kip2 i.template v).re - 1 ≺ₖ 1 := by
    conv_lhs => rw [← KC.one_re, ← i.template_unit, ← KC.sub_re, ← kip2_sub_right]
    otame [close, template_norm i, i.template_soft]
  exact ⟨hv, nv, dv, ph, by kgrow [c], by kgrow [c]⟩

/-- Galerkin equilibrium (unmodulated). -/
structure Rest (P : Bool) (p : Pairing) (u : States) (J : ℕ) : Prop
    extends Pool P p u J where
  pure {i : Species} : i ∈ active P → Pure (u i 0)
  eqn {i : Species} : i ∈ active P →
    cut (p.op P u i 0 (u i 0)) = p.cost P u i 0 • u i 0

namespace Rest
variable (h : Rest P p u J)
include h

theorem mode (hi : i ∈ active P) :
    Mode i (scaled P p u i) (u i 0) (eta P p u i) where
  toTrial := trial_near (h.gal hi 0) (h.norm hi 0) (.actual (h.center hi 0))
    (ip_im i.template_real (h.pure hi)) (h.close hi 0)
  eigen := (h.scale i).eigen (h.gal hi 0) (h.unit hi 0) (h.eqn hi)

theorem eta_tiny (hi : i ∈ active P) : eta P p u i ≺ₖ 1 :=
  (h.model0 hi).tiny (h.mode hi)

theorem lower (hj : 12 ≤ j) (hlt : j ≤ J) : Rest P p u j :=
  ⟨⟨h.toStage.lower hj hlt, h.unif, h.const⟩, h.pure, h.eqn⟩

theorem score_lower (hi : i ∈ active P) (hv : Ceil v)
    (dir : AllowedDir i v) (orth : kip2 (u i 0) v = 0) :
    tau p i * (0.994 * step i * knorm2 v ^ 2) ≤ score (p.diagonal P u i 0) v := by
  rw [score, h.diagonal hi, kip2_real_right, KC.smul_re]
  exact mul_le_mul_of_nonneg_left
    ((h.model0 hi).tangent_score (h.mode hi) hv dir orth) (h.tau_pos i).le

theorem control (hi : i ∈ active P) (hj : Enough J j) (hv : Ceil v)
    (dir : AllowedDir i v) :
    sob j v ≲ₖ (kip2 i.template v).abs +
      sob j (cut (p.diagonal P u i 0 v)) / tau p i := by
  rw [h.diagonal hi, cut_real, sob_smulK, abs_of_pos (h.tau_pos i),
    mul_div_cancel_left₀ _ (h.tau_pos i).ne']
  exact (h.model hi hj).control (h.eta_tiny hi) hv dir

theorem tangent (hi : i ∈ active P) (hj : Enough J j) (hv : Ceil v)
    (dir : AllowedDir i v) (orth : kip2 (u i 0) v = 0) :
    sob j v ≲ₖ sob j (cut (p.diagonal P u i 0 v)) / tau p i := by
  rw [h.diagonal hi, cut_real, sob_smulK, abs_of_pos (h.tau_pos i),
    mul_div_cancel_left₀ _ (h.tau_pos i).ne']
  exact (h.model hi hj).tangent (h.mode hi) hv dir orth

theorem broad (hj : Enough J j) : sob j (u .broad 0 - ground) ≲ₖ slipRoot ^ 3 :=
  let b := broad_active P
  ((h.model b hj).proximity (h.mode b)).trans (h.broad_trial hj)

theorem outer (hp : P = false) (o) (hj : Enough J j) :
    sob j (u (.outer o) 0 - seed o.2) ≲ₖ mu :=
  have b : Species.outer o ∈ active P := hp.symm ▸ outer_active o
  ((h.model b hj).proximity (h.mode b)).trans (h.outer_trial hp o hj)

theorem eta_outer (hp : P = false) (o) : eta P p u (.outer o) ≲ₖ mu :=
  have b : Species.outer o ∈ active P := hp.symm ▸ outer_active o
  ((h.model0 b).energy (h.mode b)).trans
    ((norm_weaker ((h.model0 b).form.soft (Species.template_soft _)) 0).trans
      (h.outer_trial hp o (enough_even (Nat.zero_le _) .zero)))

theorem narrow (hj : Even J) : sob J (u .narrow 0 - squeezed) ≲ₖ slipRoot ^ 2 := by
  have e := enough_even le_rfl hj
  have n := narrow_active P
  exact ((h.model n e).proximity (h.mode n)).trans
    (h.narrow_trial (by otame [h.broad e, slipRoot_tiny]) le_rfl)
end Rest

/-! ### At unmodulated solutions -/

/-- Interface to have both `Unmod` and all the finite level lemmas
on an equilibrium. -/
structure Full (P : Bool) (p : Pairing) (u : States) : Prop extends Rest P p u 12 where
  exact_sol : Unmod P p u

theorem rest (h : Unmod P p u) (hj : 12 ≤ J) : Rest P p u J where
  toStage := stage_of_shapes h.sound h.toActiveShape hj
  unif := h.uniform
  const := h.const
  pure hi := h.real hi
  eqn hi := by rw [h.station hi, cut_real, cut_eq (h.good hi _).gal]

theorem full (h : Unmod P p u) : Full P p u := ⟨rest h le_rfl, h⟩

def twice (j : ℕ) := max 12 (j+j)

omit [Zoom] [Backing] in
theorem enough (j) : Enough (twice j) j := enough_double (le_max_right ..)

namespace Full
variable (h : Full P p u)
include h

theorem rest (hj : 12 ≤ J) : Rest P p u J := Static.rest h.exact_sol hj

theorem up (j) : Rest P p u (twice j) := h.rest (le_max_left ..)

omit [Backing] in
theorem good (hi : i ∈ active P) : GoodShape i (u i 0) := h.exact_sol.good hi 0

theorem band (hi : i ∈ active P) : Band 0 (u i 0) := (h.good hi).band

theorem sob_bound (hi : i ∈ active P) (j) : sob j (u i 0) ≲ₖ 1 :=
  (h.good hi).sob_bound j

omit [Backing] in
theorem null (hi : i ∈ active P) : p.diagonal P u i 0 (u i 0) = 0 :=
  sub_eq_zero.mpr (h.exact_sol.station hi 0)

theorem scaled_form (hi : i ∈ active P) : Form (scaled P p u i) :=
  (h.model0 hi).form

omit [Backing] in
theorem eigen (hi : i ∈ active P) : scaled P p u i (u i 0) = eta P p u i • u i 0 := by
  have z := h.null hi
  rw [h.diagonal hi] at z
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (h.tau_pos i).ne')

theorem elevated (hi : i ∈ active P) (hv : Ceil v) (dir : AllowedDir i v)
    (orth : kip2 (u i 0) v = 0) (j) :
    sob j v ≲ₖ[mist] sob j (cut (p.diagonal P u i 0 v)) := by
  otame [(h.up j).tangent hi (enough j) hv dir orth, h.tau_mist i]

theorem sharp (hi : i ∈ active P) (j) : sob j (u i 0 - i.template) ≲ₖ slipRoot ^ 2 := by
  rcases active_cases hi with rfl | rfl | ⟨hp, o, rfl⟩
  · have k : Even (twice j) := by
      rcases max_choice 12 (j+j) with eq | eq
      · rw [twice, eq]; decide
      · rw [twice, eq]; exact ⟨j, rfl⟩
    exact (sob_weaker (soft_sub (h.soft hi _) (Species.template_soft _)) (enough j).1).trans
      ((h.up j).narrow k)
  · exact ((h.up j).broad (enough j)).trans (by otame [slipRoot_tiny])
  · exact ((h.up j).outer hp o (enough j)).trans (by otame [mu_mist, slipRoot_mist])

theorem cap (hi : i ∈ active P) :
    SchwartzCap Ultra.Budget.base slipRoot (u i 0 - i.template) :=
  schwartzCap_iff_sob.mpr ⟨(h.band hi).sub i.template_good.band,
    fun j => (h.sharp hi j).trans (by otame [slipRoot_tiny])⟩
end Full

end Model

/-!
## Compare — Comparison against mass changes

Reflecting proof, ADS hmem. We compare unmodulated equilibria
with the same widths, using the bordered estimate on each carrier.

* Comparison equations are triangular at leading order, even in
  strong Sobolev norms; the only unsuppressed arrow in the state
  comparison is narrow ← broad. The key is working with the
  **centered and scaled** trap at the narrow species.
* Varying only mass fractions gives a slope bound with sub-power
  losses (in the halo parameter). It will feed a stress comparison.
* This also gives uniqueness on active species, including for
  Galerkin equilibria at finite regularity.
-/

section Compare

open scoped Backing
variable [Zoom]

/-! ### Single terms -/

/-- Contribution per unit mass after point approximation (or centering
and rescaling), depending only on widths and states. -/
def term (p : Pairing) (i k : Species) (u w v : Orbital) : Orbital :=
  if i = .narrow then
    (p.ratio^2)⁻¹ • shade0 (rad p i) (rad p k) u w v
  else shade (rad p i) (rad p k) u w v

/-- Cost estimate after factoring out Sobolev norms. -/
def mix (p : Pairing) (i k : Species) : K :=
  if i = .narrow then 1 else qFee (rad p k / rad p i)

theorem term_diff (p : Pairing) (i k) (w w' v : Orbital) :
    term p i k w w v - term p i k w' w' v =
      term p i k (w-w') w v + term p i k w' (w-w') v := by
  unfold term
  split
  · rw [shade0_sub_w, shade0_sub_v, ← smul_add, sub_add_sub_cancel, smul_sub]
  · rw [shade_sub_w, shade_sub_v, sub_add_sub_cancel]

variable [Backing] {P : Bool} {p p' : Pairing} {u u' : States} {i k : Species}
  {J j : ℕ} {w w' v : Orbital}

namespace Stage
variable (h : Stage P p u J)
include h

theorem mix_mist (hi : i ∈ active P) (hk : k ∈ active P) : mix p i k ≲ₖ[mist] 1 := by
  unfold mix
  split
  · exact .refl _
  · exact h.fee hk hi

theorem mix_small (hi : i ∈ active P) (ni : i ≠ .narrow) (hk : k ∈ opp P i.side) :
    mass p k * mix p i k ≺ₖ 1 := by
  rw [mix, ite_eq_right ni]
  rcases active_cases hi with n | rfl | ⟨hp, o, rfl⟩
  · exact (ni n).elim
  · exact (h.broad_regime.rate hk).trans_strict h.broad_regime.tiny
  · have o := h.outer_regime hp o
    exact (o.rate hk).trans_strict o.tiny

theorem soft_term (hi : i ∈ active P) (hk : k ∈ active P)
    (hw : SoftZ w) (hy : SoftZ w') (hv : SoftZ v) :
    SoftZ (term p i k w w' v) := by
  have x := (h.rad_pos hi).ne'
  have y := (h.rad_pos hk).ne'
  unfold term
  split
  · exact soft_real (soft_shade0 hw hy hv x y) _
  · exact soft_shade hw hy hv x y

omit [Backing] in
theorem narrow_ratio (hk : k ∈ opp P false) : rad p .narrow / rad p k ≲ₖ p.ratio := by
  rcases opp_cases hk with rfl | ⟨hp, o, rfl⟩
  · exact .refl p.ratio
  · rw [rad, h.S.narrow_eq]
    kgrow [h.rad_outer hp (!false, o), h.S.screen, halo_mist]

theorem term_bound (hi : i ∈ active P) (hk : k ∈ opp P i.side)
    (hw : SoftZ w) (hy : SoftZ w') (hv : SoftZ v) (tw : QTwin w w')
    (hj : 4 ≤ j) (he : Even j) :
    sob j (term p i k w w' v) ≲ₖ mix p i k * sob j w * sob j w' * sob (j+2) v := by
  have x := (h.rad_pos hi).ne'
  have y := (h.rad_pos (opp_active hk)).ne'
  rw [term, mix]
  split
  · subst i
    have r := h.narrow_ratio hk
    have b : |rad p .narrow / rad p k| ≤ 1 := by kgrow [r, h.S.ratio_tiny]
    have g := sob_shade0 hw hy hv x y tw b j
    rw [max_eq_left hj] at g
    otame [g, r]
  · have g := sob_shade hw hy hv x y he
    rw [max_eq_left hj] at g
    otame [g, sob_weaker hv (show j ≤ j+2 by omega)]

theorem term_pair (hi : i ∈ active P) (hk : k ∈ opp P i.side)
    (hw : SoftZ w) (hy : SoftZ w') (hv : SoftZ v)
    (mw : Match k w) (my : Match k w')
    (hj : 4 ≤ j) (he : Even j) (bw : sob j w ≲ₖ 1) (by' : sob j w' ≲ₖ 1)
    (x x' : K) :
    sob j (x • term p i k w w v - x' • term p i k w' w' v) ≲ₖ
      mix p i k * (|x-x'| + |x| * sob j (w-w')) * sob (j+2) v := by
  rw [show x • term p i k w w v - x' • term p i k w' w' v =
    x • (term p i k w w v - term p i k w' w' v) + (x-x') • term p i k w' w' v by module,
    term_diff]
  have d := soft_sub hw hy
  have m := mw.sub my
  have a := opp_active hk
  otame [h.term_bound hi hk d hw hv (m.twin mw) hj he,
    h.term_bound hi hk hy d hv (my.twin m) hj he,
    h.term_bound hi hk hy hy hv (my.twin my) hj he, bw, by',
    h.soft_term hi a d hw hv, h.soft_term hi a hy d hv, h.soft_term hi a hy hy hv]
end Stage

def background (i : Species) (v : Orbital) : Orbital :=
  if i = .narrow then -(Point.gap • v) else Point.H v - levelZero i • v

theorem Pool.scaled_eq (h : Pool P p u J) (hi : i ∈ active P) (hv : SoftZ v) :
    scaled P p u i v = (∑ k ∈ opp P i.side, mass p k • term p i k (u k 0) (u k 0) v) +
      background i v := by
  have x := h.rad_pos hi
  have y := (h.rad_exact hi).price
  rw [scaled, background]
  split
  · subst i
    rw [shift, h.small_eq x y hv, Finset.smul_sum, sub_eq_add_neg]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · rename_i ne
    rw [shift, sub_eq_iff_eq_add.mp (h.far_eq x y hv)]
    simp only [term, ite_eq_right ne, add_sub_assoc]

theorem sum_sob_sample {ι : Type*} {s : Finset ι} {F : ι → Orbital}
    (ne : s.Nonempty) (h : ∀ i ∈ s, SoftZ (F i)) (j) :
    ∃ k ∈ s, sob j (∑ i ∈ s, F i) ≲ₖ sob j (F k) := by
  obtain ⟨k, hk, m⟩ := Finset.exists_max_image s (fun i => sob j (F i)) ne
  exact ⟨k, hk, (sum_sob_bound (fun i hi => ⟨h i hi, .of_le (sob_nonneg ..) (m i hi)⟩)).2⟩

section
omit [Zoom] [Backing]
theorem opp_main (P b) : Species.main (!b) ∈ opp P b := by
  refine Finset.mem_filter.mpr ⟨main_active _ _, ?_⟩
  cases b <;> decide

theorem opp_ne_narrow (hi : i ∈ opp P false) : i ≠ .narrow := by
  rintro rfl; cases opp_side hi

theorem opp_ne (P b) : (opp P b).Nonempty := ⟨_, opp_main _ _⟩
end

/-! ### The comparison -/

/-- Secant data: common widths, comparing at two sets of mass fractions.
`δ` controls the change in mass (allowed mist losses). -/
structure Move (P : Bool) (p p' : Pairing) (δ : K) : Prop where
  rad {i : Species} : i ∈ active P → rad p i = rad p' i
  mass {i : Species} : i ∈ active P → mass p i - mass p' i ≲ₖ[mist] δ

namespace Move
omit [Backing]
variable {δ : K} (d : Move P p p' δ)
include d

theorem ratio : p.ratio = p'.ratio :=
  congrArg₂ (·/·) (d.rad (narrow_active _)) (d.rad (broad_active _))

theorem tau (i) : tau p i = tau p' i := by simp [Static.tau, d.ratio]

theorem term (hi : i ∈ active P) (hk : k ∈ active P) (w w' v) :
    term p i k w w' v = term p' i k w w' v := by
  rw [Static.term, Static.term, d.rad hi, d.rad hk, d.ratio]
end Move

structure Delta (P : Bool) (p p' : Pairing) (u u' : States) (δ : K) (J j : ℕ) : Prop where
  h : Rest P p u J
  g : Rest P p' u' J
  move : Move P p p' δ
  even : Even j
  high : 4 ≤ j
  le : j+2 ≤ J

namespace Delta
variable {δ : K} (d : Delta P p p' u u' δ J j)
include d

omit [Backing] in
theorem hj : Enough J j := enough_even ((Nat.le_add_right ..).trans d.le) d.even

theorem edge (hi : i ∈ active P) (hv : SoftZ v) :
    ∃ k ∈ opp P i.side, sob j (scaled P p u i v - scaled P p' u' i v) ≲ₖ
      mix p i k * (|mass p k - mass p' k| +
        |mass p k| * sob j (u k 0 - u' k 0)) * sob (j+2) v := by
  let F (k) := mass p k • term p i k (u k 0) (u k 0) v -
    mass p' k • term p' i k (u' k 0) (u' k 0) v
  have s (k) (hk : k ∈ opp P i.side) : SoftZ (F k) :=
    have a := opp_active hk
    have t := d.h.soft a 0
    have t' := d.g.soft a 0
    soft_sub (soft_real (d.h.soft_term hi a t t hv) _) (soft_real (d.g.soft_term hi a t' t' hv) _)
  obtain ⟨k, hk, b⟩ := sum_sob_sample (opp_ne ..) s j
  rw [d.h.scaled_eq hi hv, d.g.scaled_eq hi hv, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  refine ⟨k, hk, b.trans ?_⟩
  have a := opp_active hk
  unfold F
  rw [← d.move.term hi a]
  exact d.h.term_pair hi hk (d.h.soft a _) (d.g.soft a _) hv
    (d.h.match_species a _) (d.g.match_species a _) d.high d.even
    (d.h.bound a _ d.hj.1) (d.g.bound a _ d.hj.1) _ _

theorem compare (hi : i ∈ active P) :
    sob j (u i 0 - u' i 0) + |eta P p u i - eta P p' u' i| ≲ₖ
      sob j (scaled P p u i (u' i 0) - scaled P p' u' i (u' i 0)) :=
  (d.h.model hi d.hj).compare_eq (d.h.mode hi) (d.g.mode hi).toTrial
    (d.g.bound hi _ d.hj.1)
    ((d.g.model0 hi).form.soft (d.g.soft hi _)) (d.g.mode hi).eigen

/-- Triangular absorption. -/
theorem state (hi : i ∈ active P) : sob j (u i 0 - u' i 0) ≲ₖ[mist] δ := by
  let X (k) := sob j (u k 0 - u' k 0)
  obtain ⟨l, hl, m⟩ := Finset.exists_max_image _ X ⟨i, hi⟩
  suffices X l ≲ₖ[mist] δ from (KBound.of_le (sob_nonneg ..) (m i hi)).trans this
  refine not_kstrict.mp fun big => ?_
  -- Every wide state has negligible change w.r.t. the maximum.
  have nx (i) (hi : i ∈ active P) (ni : i ≠ .narrow) : X i ≺ₖ X l := by
    obtain ⟨k, hk, b⟩ := d.edge hi (d.g.soft hi 0)
    have a := opp_active hk
    have y : sob j (u k 0 - u' k 0) ≲ₖ X l := .of_le (sob_nonneg ..) (m k a)
    change sob j (u i 0 - u' i 0) ≺ₖ X l
    otame [b, y, big, d.h.mix_small hi ni hk, d.h.mix_mist hi a, d.move.mass a,
      d.g.bound hi 0 d.le, d.compare hi]
  -- Thus the narrow change is negligible too.
  have e : l = .narrow := by
    by_contra ne; exact nx l hl ne (.refl _)
  subst l
  obtain ⟨k, hk, b⟩ := d.edge hl (d.g.soft hl 0)
  rw [mix, ite_eq_left rfl] at b
  have a := opp_active hk
  have y : sob j (u k 0 - u' k 0) ≺ₖ sob j (u .narrow 0 - u' .narrow 0) :=
    nx k a (opp_ne_narrow hk)
  otame [b, y, big, d.move.mass a, d.h.mass_bound a, d.compare hl, d.g.bound hl 0 d.le]

theorem operator (hi : i ∈ active P) (hv : SoftZ v) :
    sob j (scaled P p u i v - scaled P p' u' i v) ≲ₖ[mist] δ * sob (j+2) v := by
  obtain ⟨k, hk, b⟩ := d.edge hi hv
  have a := opp_active hk
  otame [b, d.h.mix_mist hi a, d.move.mass a, d.h.mass_bound a, d.state a]

theorem shift (hi : i ∈ active P) :
    eta P p u i - eta P p' u' i ≲ₖ[mist] δ := by
  otame [d.compare hi, d.operator hi (d.g.soft hi 0), d.g.bound hi 0 d.le]

theorem diagonal (hi : i ∈ active P) (hv : SoftZ v) :
    sob j (p.diagonal P u i 0 v - p'.diagonal P u' i 0 v) ≲ₖ[mist] δ * sob (j+2) v := by
  rw [d.h.diagonal hi, d.g.diagonal hi, ← d.move.tau, ← smul_sub,
    sub_sub_sub_comm, ← sub_smul]
  otame [(d.h.model0 hi).form.soft hv, (d.g.model0 hi).form.soft hv,
    d.operator hi hv, d.shift hi, sob_weaker hv (show j ≤ j+2 by omega),
    d.h.tau_mist i]
end Delta

/-! ### Uniqueness -/

omit [Backing] in
theorem Move.self (P p) : Move P p p 0 where
  rad _ := rfl
  mass _ := by rw [sub_self]

theorem Rest.unique {J'} (h : Rest P p u J) (g : Rest P p u' J')
    (hi : i ∈ active P) : u i = u' i := by
  have d : Delta P p p u u' 0 12 4 :=
    ⟨h.lower le_rfl h.level, g.lower le_rfl g.level, .self .., by decide, le_rfl, by decide⟩
  funext ψ
  rw [h.const hi, g.const hi, ← sub_eq_zero]
  refine (sob_eq_zero (soft_sub (h.soft hi 0) (g.soft hi 0)) 4).mp ?_
  by_contra ne
  exact (d.state hi).nz ne rfl

/-! ### All orders -/

/-- Comparison pair, full regularity. -/
structure Change (P : Bool) (p p' : Pairing) (u u' : States) (δ : K) : Prop where
  h : Full P p u
  g : Full P p' u'
  move : Move P p p' δ

namespace Change
variable {δ : K} (d : Change P p p' u u' δ)
include d

theorem delta (he : Even j) (hj : 4 ≤ j) :
    Delta P p p' u u' δ (max 12 (j+2)) j :=
  ⟨d.h.rest (le_max_left ..), d.g.rest (le_max_left ..), d.move, he, hj, le_max_right ..⟩

theorem state (hi : i ∈ active P) (j) : sob j (u i 0 - u' i 0) ≲ₖ[mist] δ := by
  have e := d.delta ⟨j+4, rfl⟩ (by omega)
  exact (sob_weaker (soft_sub (d.h.soft hi _) (d.g.soft hi _)) (by omega)).up.trans (e.state hi)
end Change

end Compare

/-!
## Sector — Reflection sectors and lowest modes

Reflecting proof, ADS hmem. Lowest modes of an invariant reflection
sector (also allowing reality) solve the full cutoff stationary equation.
We choose phase by overlap with template. Includes the passive satellite,
where the cutoff can then be removed by all-orders control.
-/

section Sector

open scoped Backing
variable [Zoom]

/-- Reflection sector. `real` for the unmodulated box argument;
the modulated satellite argument does not use reality. -/
structure Sym (i : Species) (real : Bool) (v : Orbital) : Prop where
  centered : Centered i v
  pure : real = true → Pure v

variable {i : Species} {r : Bool} {v w : Orbital}

/-- Signed mirror average. -/
def halfProj (i : Species) (j : Fin 2) (v : Orbital) : Orbital :=
  (2:K)⁻¹ • (v + i.axisParity j • mirror j v)

def realProj (r : Bool) (v : Orbital) : Orbital :=
  if r then (2:K)⁻¹ • (v + star v) else v

def symmetrize (i : Species) (r : Bool) (v : Orbital) : Orbital :=
  realProj r (halfProj i 1 (halfProj i 0 v))

namespace Pure

theorem add (hv : Pure v) (hw : Pure w) : Pure (v+w) :=
  fun y => by rw [Pi.add_apply, KC.add_im, hv, hw, add_zero]
theorem sub (hv : Pure v) (hw : Pure w) : Pure (v-w) :=
  fun y => by rw [Pi.sub_apply, KC.sub_im, hv, hw, sub_zero]
theorem smul (hv : Pure v) (c : K) : Pure (c • v) :=
  fun y => by rw [Pi.smul_apply, KC.smul_im, hv, mul_zero]
theorem csmul (hv : Pure v) {c : KC} (hc : c.im = 0) : Pure (c • v) :=
  fun y => by simp [hc, hv y]

theorem star_eq (hv : Pure v) : star v = v :=
  funext fun y => by
    change conj (v y) = _
    ext <;> simp [hv y]

theorem of_star (e : star v = v) : Pure v := by
  intro y
  have : conj (v y) = v y := congrFun e y
  exact neg_eq_self.mp (by rw [← KC.conj_im, this])

end Pure

namespace Sym
theorem add (hv : Sym i r v) (hw : Sym i r w) : Sym i r (v+w) :=
  ⟨hv.centered.add hw.centered, fun e => (hv.pure e).add (hw.pure e)⟩
theorem sub (hv : Sym i r v) (hw : Sym i r w) : Sym i r (v-w) :=
  ⟨hv.centered.sub hw.centered, fun e => (hv.pure e).sub (hw.pure e)⟩
theorem smul (hv : Sym i r v) (c : K) : Sym i r (c • v) :=
  ⟨hv.centered.smul c, fun e => (hv.pure e).smul c⟩
theorem csmul (hv : Sym i r v) {c : KC} (hc : r = true → c.im = 0) : Sym i r (c • v) :=
  ⟨hv.centered.csmul c, fun e => (hv.pure e).csmul (hc e)⟩
end Sym

section
variable (i r v) (j k : Fin 2)

theorem half_proj : mirror j (halfProj i j v) = i.axisParity j • halfProj i j v := by
  rw [halfProj, mirror_smul, mirror_add, mirror_smul, mirror_mirror, smul_comm (i.axisParity j)
    (2:K)⁻¹, smul_add (i.axisParity j), smul_smul (i.axisParity j), Species.axisParity_mul,
    one_smul, add_comm]

theorem half_preserve (e : mirror k v = i.axisParity k • v) :
    mirror k (halfProj i j v) = i.axisParity k • halfProj i j v := by
  rw [halfProj, mirror_smul, mirror_add, mirror_smul, mirror_comm k j, e, mirror_smul]
  module

theorem real_sym (h : Centered i v) : Sym i r (realProj r v) := by
  unfold realProj
  split
  · refine ⟨(h.add h.star).smul _, fun _ => Pure.smul ?_ _⟩
    intro y; change (_ + conj (v y)).im = 0; simp
  · exact ⟨h, by intro; contradiction⟩

theorem symmetries : Sym i r (symmetrize i r v) := by
  apply real_sym
  apply centered_iff.mpr
  intro j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact half_preserve _ _ _ _ (half_proj ..)
  · exact half_proj ..

end

theorem Sym.fix (h : Sym i r v) : symmetrize i r v = v := by
  have e (j) : halfProj i j v = v := by
    rw [halfProj, h.centered.mirror_eq, smul_smul, Species.axisParity_mul, one_smul]
    module
  rw [symmetrize, e, e, realProj]
  split
  · rename_i t
    rw [(h.pure t).star_eq]
    module
  · rfl

theorem sym_clear {A X : Type} [Reps A X] {p} {s : Set A} {f : A → Orbital}
    (hf : ClearOn p f s) (i r) : ClearOn p (fun x => symmetrize i r (f x)) s := by
  unfold symmetrize halfProj
  cases r <;> simp only [realProj, Bool.false_eq_true, ↓reduceIte] <;> oclear

variable [Backing]

theorem cut_star (hv : SoftZ v) : cut (star v) = star (cut v) := kProj_conj hv _

theorem Sym.span (h : Sym i r v) (hv : SoftZ v) : Sym i r (cut v) :=
  ⟨h.centered.proj hv _, fun e => Pure.of_star (by rw [← cut_star hv, (h.pure e).star_eq])⟩

theorem template_sym (i r) : Sym i r i.template := ⟨i.template_centered, fun _ => i.template_real⟩

theorem star_ceil (hv : Ceil v) : Ceil (star v) := by
  have : cut (star v) = star v := by rw [cut_star hv.soft, cut_eq hv]
  rw [← this]
  exact cut_span (band_ceiling hv).conj.softZ

theorem half_ceil (hv : Ceil v) (i j) : Ceil (halfProj i j v) :=
  (hv.add ((gal_mirror j hv).smulK _)).smulK _

theorem real_ceil (hv : Ceil v) (r) : Ceil (realProj r v) := by
  unfold realProj; split
  · exact (hv.add (star_ceil hv)).smulK _
  · exact hv

theorem sym_ceil (hv : Ceil v) (i r) : Ceil (symmetrize i r v) :=
  real_ceil (half_ceil (half_ceil hv _ _) _ _) r

theorem half_bound (hv : Ceil v) (i j k) : sob j (halfProj i k v) ≲ₖ sob j v := by
  unfold halfProj
  otame [gal_mirror k hv, sob_mirror k hv.soft j, i.axisParity_mul k]

theorem real_bound (hv : Ceil v) (r j) : sob j (realProj r v) ≲ₖ sob j v := by
  unfold realProj; split
  · otame [star_ceil hv, show sob j (star v) = sob j v from sob_conj hv.soft _]
  · rfl

theorem sym_bound (hv : Ceil v) (i r j) : sob j (symmetrize i r v) ≲ₖ sob j v :=
  (real_bound (half_ceil (half_ceil hv i 0) i 1) r j).trans
    ((half_bound (half_ceil hv _ _) i j 1).trans (half_bound hv i j 0))

theorem sym_sector (i r) : Sector (Sym i r) where
  add := Sym.add
  real := Sym.smul
  compact j := by
    refine compact_gal_sphere_proj _ _ _ (symmetrize i r) ?_
      (fun v hv => ⟨sym_ceil hv i r, symmetries ..⟩) (fun _ _ h => h.fix)
      (fun _ _ h => h.smul)
    have cf := span_clear (s := {v : MapZ Y KC | Ceil v}) (fun _ h => h)
    oclear (width := 10) [sym_clear cf i r]

/-! ### Selecting lowest mode -/

omit [Backing] in
theorem align {z : KC} (nz : 0 < z.abs) :
    ∃ c : KC, c.abs = 1 ∧ conj c * c = 1 ∧ c * z = z.abs ∧ (z.im = 0 → c.im = 0) := by
  let c : KC := (z.abs : KC) / z
  have ne : z ≠ 0 := fun e => nz.ne' (by simp [e])
  have a : c.abs = 1 := by
    unfold c
    rw [KC.abs_div, KC.abs_ofK, abs_of_pos nz, div_self nz.ne']
  refine ⟨c, a, ?_, div_mul_cancel₀ _ ne, fun h => ?_⟩
  · rw [mul_comm, KC.mul_conj, ← KC.sq_abs, a]
    simp
  · have e : conj z = z := by ext <;> simp [h]
    have : conj c = c := by unfold c; rw [map_div₀, KC.conj_ofK, e]
    exact neg_eq_self.mp (by rw [← KC.conj_im, this])

/-- Existence of a phase-aligned minimizer of the raw score which
also solves the model eigenproblem. -/
theorem Model.choose {A V : Op} {j : ℕ} {q : K}
    (m : Model i A j) (f : Form V) (s : Scale V A q)
    (inv : ∀ v, Ceil v → Sym i r v → Sym i r (V v)) :
    ∃ w, Lowest (Sym i r) V 0 w ∧ Mode i A w (score A w) := by
  have n : sob 0 i.template = 1 := (sob_zero i.template_soft).trans (template_norm i)
  have p := sym_sector i r
  obtain ⟨v, l⟩ := f.minimize p (template_ceil i) (template_sym i r) n
  have low := (s.le_iff ((ip_unit l.span.soft).mpr l.unit) i.template_unit).mp
    (l.least (template_ceil i) (template_sym i r) n)
  have b := m.overlap l.span (.actual l.sector.centered) l.unit low
  have nz : 0 < (kip2 i.template v).abs := by kgrow [b, KC.abs_nonneg (kip2 i.template v)]
  obtain ⟨c, ca, cp, eq, im⟩ := align nz
  have L : Lowest (Sym i r) V 0 (c • v) := by
    refine ⟨l.span.smul c, l.sector.csmul (fun e => im (ip_im i.template_real (l.sector.pure e))),
      by rw [sob_smul, ca, l.norm, mul_one], fun hw sw nw => ?_⟩
    rw [score, f.linear.map_smul l.span.soft, kip2_smul_left, kip2_smul_right, ← mul_assoc, cp,
      one_mul]
    exact l.least hw sw nw
  refine ⟨_, L, ⟨L.span, L.unit, .actual L.sector.centered, by rw [kip2_smul_right, eq, KC.ofK_im],
    by rwa [kip2_smul_right, eq, KC.ofK_re], by rwa [kip2_smul_right, eq, KC.ofK_re]⟩,
    s.eigen L.span ((ip_unit L.span.soft).mpr L.unit) ?_⟩
  exact L.eigen f p ((inv _ L.span L.sector).span (f.soft L.span.soft))

/-- The cutoff disappears for good shapes. -/
theorem cut_op {P : Bool} {p : Pairing} {u} (s : p.Sound P) (h : ActiveShape P u)
    (hi : i ∈ present P) (ψ) (hw : GoodShape i w) :
    cut (p.op P u i ψ w) = p.op P u i ψ w := by
  have c : Covered P 0 u := fun _ a =>
    ⟨(h.lifts a).restrict _, fun ψ _ => (h.good a ψ).band⟩
  exact cut_eq (gal_ceiling le_rfl (by norm_num) (s.band_op hi le_rfl c hw.band ψ))

/-! ### Passive orbital -/

local notation "i₀" => Species.sat

theorem satellite {p : Pairing} {u} (s : p.Sound false) (h : ActiveShape false u) (ψ) :
    ∃ w e, SatelliteOK p u ψ w e := by
  let x := p.width i₀ ψ
  let q := (x / p.screen) ^ 2
  let V := p.op false u i₀ ψ
  let A := shift (p.smallTarget false u x ψ) Point.gap
  have xp : 0 < x := s.width_pos sat_present _
  have qp : 0 < q := pow_pos (div_pos xp s.screen_pos) _
  have screen : p.screen ≐ₖ 1 := by kgrow [s.unit rfl, tol_tiny]
  have tiny : x ≺ₖ p.screen := by unfold x; kgrow [s.width_sat rfl ψ, screen]
  have g := stage_of_shapes s h le_rfl
  have m j : Model i₀ A j := (stage_of_shapes s h (le_max_right j 12)).small_model_gap
    xp tiny (le_max_left ..) (.inr rfl)
  have sc : Scale V A q := scale_small qp
  have f : Form V := g.op_form sat_present ψ
  have inv v (gv : Ceil v) (pv : Sym i₀ false v) : Sym i₀ false (V v) :=
    ⟨s.centered_op sat_present g.covered gv.soft (fun _ => g.center) pv.centered ψ,
      by intro; contradiction⟩
  obtain ⟨w, low, t⟩ := (m 0).choose f sc inv
  have unit := (ip_unit low.span.soft).mpr low.unit
  have good : GoodShape i₀ w :=
    ⟨low.span.soft, unit, low.sector.centered, fun j => (m j).near t⟩
  refine ⟨w, score V w, good, t.phase, ?_, ?_, ?_⟩
  · rw [← cut_op s h sat_present ψ good]
    exact low.eigen f (sym_sector ..)
      ((inv w low.span low.sector).span (f.soft low.span.soft))
  · have e : score V w =
        q * score A w + (p.center false u ψ + q * Point.gap) :=
      raw_score (scale_small_eq qp) unit
    change (_ - _) / q - _ ≺ₖ 1
    rw [e, add_left_comm, add_sub_cancel_left, ← mul_add, mul_div_cancel_left₀ _ qp.ne',
      add_sub_cancel_right]
    exact (m 0).tiny t
  · intro j v gv orth
    change sob j v ≲ₖ _ * sob j (cut (V v - _))
    rw [sc.sub unit, cut_real, sob_smulK, abs_of_pos qp]
    have b := (m j).tangent t gv (.all rfl _) orth
    have z : x^2 * p.f i₀ ψ = 1 := (s.width_sq_mul sat_present ψ).trans (s.radius rfl)
    unfold q
    otame [b, z, screen]

end Sector

/-!
## Build — Unmodulated stationary solution

Reflecting proof, ADS hmem. The active carriers of an unmodulated
chamber are built all at once by minimizing the chamber energy over
a box of sector states near the templates. Compactness is Galerkin;
to ensure the minimizer is also a minimizer without box boundaries,
we use the individual trial bounds. Cutoff solutions have uniqueness;
since this works with arbitrarily large Sobolev orders in the box,
the resulting solution is exact and smooth. Compact minimization
also gives liftability in parameters.
-/

section Build

open scoped Backing
variable [Zoom]

namespace Construction

/-- Size of box perturbation. -/
def radius (i : Species) := if i = .narrow then slipRoot else slipRoot ^ 2

/-- Candidate state: add a symmetrized perturbation to template,
then normalize. -/
def trial (i : Species) (w : Orbital) : Orbital := i.template + symmetrize i true w

def selectState (i : Species) (w : Orbital) : Orbital :=
  (knorm2 (trial i w))⁻¹ • trial i w

abbrev Params := Species → MapZ Y KC

def box (j : ℕ) : Set Params := {x | ∀ i, Ceil (x i) ∧ sob j (x i) ≤ radius i}

def states (x : Params) : States := fun i _ => selectState i (x i)

/-- Weighted chamber energy seen from one side. -/
def chamber (P : Bool) (p : Pairing) (u : States) (b : Bool) : K :=
  ∑ i ∈ opp P (!b), mass p i * p.cost P u i 0

variable {P : Bool} {p : Pairing} {u : States} {j : ℕ} {x : Params} {v : Orbital}

theorem radius_pos (i) : 0 < radius i := by
  have := slipRoot_pos
  unfold radius; split <;> positivity

theorem radius_small (i) : radius i ≺ₖ 1 := by
  unfold radius; split <;> kgrow [slipRoot_tiny]

variable [Backing]

theorem compact (j) : CompactZ (box j) :=
  CompactZ.pi (fun i => compact_gal ceiling (radius i) j)

theorem nonempty (j) : (box j).Nonempty :=
  ⟨fun _ => ⟨0, SoftZ.zero.lifts⟩, fun i =>
    ⟨Gal.zero _, ((sob_eq_zero SoftZ.zero _).mpr rfl).trans_le (radius_pos i).le⟩⟩

section
variable (hx : x ∈ box j) (i : Species)
include hx

theorem sym_size : sob j (symmetrize i true (x i)) ≲ₖ radius i :=
  (sym_bound (hx i).1 i true j).trans (.of_le (sob_nonneg ..) (hx i).2)

theorem trial_ceil : Ceil (trial i (x i)) :=
  (template_ceil i).add (sym_ceil (hx i).1 i true)

theorem trial_norm : knorm2 (trial i (x i)) - 1 ≲ₖ radius i := by
  have e := norm_diff_le (trial_ceil hx i).soft i.template_soft
  rw [template_norm, trial, add_sub_cancel_left] at e
  unfold trial
  otame [e, norm_weaker (sym_ceil (hx i).1 i true).soft j, sym_size hx i]

theorem trial_nonzero : knorm2 (trial i (x i)) ≠ 0 := by
  otame [trial_norm hx i, radius_small i]

theorem gal : Ceil (states x i 0) := (trial_ceil hx i).smulK _

theorem unit : kip2 (states x i 0) (states x i 0) = 1 := by
  apply (ip_unit (gal hx i).soft).mpr
  rw [states, selectState, knorm2_smulK, abs_inv, abs_of_nonneg (knorm2_nonneg _),
    inv_mul_cancel₀ (trial_nonzero hx i)]

theorem near : sob j (states x i 0 - i.template) ≲ₖ radius i := by
  let r := knorm2 (trial i (x i))
  let v := states x i 0
  have a : r • v = trial i (x i) := by
    unfold r v states selectState
    rw [smul_smul, mul_inv_cancel₀ (trial_nonzero hx i), one_smul]
  have e : r • (v - i.template) =
      symmetrize i true (x i) - (r - 1) • i.template := by
    rw [smul_sub, a, trial]
    module
  otame [congrArg (sob j) e, trial_norm hx i, radius_small i, gal hx i,
    i.template_soft, sym_ceil (hx i).1 i true, sym_size hx i, i.template_sob j]

end

theorem sym (x i) : Sym i true (states x i 0) :=
  ((template_sym i true).add (symmetries ..)).smul _

theorem pool (s : p.Sound P) (t : p.Uniform P) (hj : 12 ≤ j) (hx : x ∈ box j) :
    Pool P p (states x) j where
  S := s
  level := hj
  gal {_} _ _ := gal hx _
  unit {_} _ _ := unit hx _
  center {_} _ _ := (sym ..).centered
  near {_} _ _ := (near hx _).trans_strict (radius_small _)
  unif := t
  const _ _ := rfl
  lifts {i} _ := by
    change Lifts (fun z : K × Y => states x i 0 z.2)
    oclear (width := 10) [band_ceiling (gal hx i)]

variable {i : Species}

theorem update (hx : x ∈ box j) (gv : Ceil v) (sv : Sym i true v) (nv : knorm2 v = 1)
    (small : sob j (v - i.template) ≤ radius i) :
    ∃ y ∈ box j, states y i 0 = v ∧ ∀ k, k ≠ i → states y k 0 = states x k 0 := by
  have c := gv.sub (template_ceil i)
  have a := (sv.sub (template_sym i true)).fix
  refine ⟨Function.update x i ⟨_, c.soft.lifts⟩, fun k => ?_, ?_, ?_⟩
  · rcases eq_or_ne k i with rfl | e
    · rw [Function.update_self]; exact ⟨c, small⟩
    · rw [Function.update_of_ne e]; exact hx k
  · rw [states, Function.update_self, selectState, trial]
    simp [a, nv]
  · intro k e; rw [states, Function.update_of_ne e]; rfl

/-! ### Chamber energy -/

section
omit [Backing] [Zoom]

theorem side {b : Bool} (hi : i ∈ opp P (!b)) : i.side = b := by
  have := (Finset.mem_filter.mp hi).2
  cases b <;> simpa using this

theorem in_side (hi : i ∈ active P) : i ∈ opp P (!i.side) :=
  Finset.mem_filter.mpr ⟨hi, by simp⟩

end

section
variable (h : Pool P p u j)
include h

theorem op (hi : i ∈ active P) (gv : Ceil v) :
    p.op P u i 0 v = ∑ k ∈ opp P i.side, mass p k •
      avgTrap (rad p i) (rad p k) (u k 0) (u k 0) v :=
  h.potential (h.rad_pos hi) (h.rad_exact hi).price gv.soft

theorem invariant (pure : ∀ k ∈ active P, Pure (u k 0)) (hi : i ∈ active P) (gv : Ceil v)
    (pv : Sym i true v) : Sym i true (p.op P u i 0 v) := by
  refine ⟨h.S.centered_op (present_of_active hi) h.covered gv.soft (fun _ => h.center)
    pv.centered 0, fun _ => Pure.of_star ?_⟩
  rw [op h hi gv, star_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have a := opp_active hk
  have b := band_ceiling (h.gal a 0)
  have q := avgTrap_star b b (band_ceiling gv) (by norm_num) (h.rad_pos hi).ne'
    (h.rad_pos a).ne' (by kgrow [h.rad_exact hi, h.rad_exact a])
  rw [(pure k a).star_eq, (pv.pure rfl).star_eq] at q
  funext y
  change conj (mass p k • (_ : KC)) = _
  rw [kc_conj_smul]
  exact congrArg (mass p k • ·) (congrFun q.symm y)

theorem chamber_eq (b) :
    chamber P p u b = ∑ i ∈ opp P (!b), ∑ k ∈ opp P b, mass p i * mass p k *
      (kip2 (u i 0) (avgTrap (rad p i) (rad p k) (u k 0) (u k 0) (u i 0))).re := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have a := opp_active hi
  rw [Pairing.cost, op h a (h.gal a 0), side hi, kip2_sum_right, KC.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [kip2_real_right, KC.smul_re, mul_assoc]

theorem chamber_same (b) : chamber P p u b = chamber P p u true := by
  cases b
  · rw [chamber_eq h, chamber_eq h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
    have r := opp_active hi
    have t := opp_active hk
    rw [kip2_avgTrap_swap (h.soft t 0) (h.soft t 0) (h.soft r 0)
      (h.rad_pos r).ne' (h.rad_pos t).ne' (h.soft r 0), mul_comm (mass p i)]
  · rfl

theorem single {w} (g : Pool P p w j) (hi : i ∈ active P)
    (same : ∀ k, k ≠ i → w k 0 = u k 0)
    (le : chamber P p u true ≤ chamber P p w true) :
    score (p.op P u i 0) (u i 0) ≤ score (p.op P u i 0) (w i 0) := by
  have cost {k} (hk : k ∈ opp P (!i.side)) :
      p.cost P w k 0 = score (p.op P u k 0) (w k 0) := by
    rw [Pairing.cost, score]
    have a := opp_active hk
    rw [op h a (g.gal a 0), op g a (g.gal a 0), side hk]
    refine congrArg (fun z => (kip2 (w k 0) z).re) ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [same r (by rintro rfl; exact (Finset.mem_filter.mp hr).2 rfl)]
  rw [← chamber_same h i.side, ← chamber_same g i.side, ← sub_nonneg, chamber, chamber,
    ← Finset.sum_sub_distrib] at le
  have ii := in_side hi
  rw [Finset.sum_eq_single_of_mem i ii (by
    intro k hk e; rw [cost hk, same k e]; exact sub_self _),
    cost ii, sub_nonneg, mul_le_mul_iff_right₀ (h.mass_pos hi)] at le
  exact le

end

structure Minim (P : Bool) (p : Pairing) (j : ℕ) (x : Params) : Prop where
  mem : x ∈ box j
  min {y} : y ∈ box j → chamber P p (states x) true ≤ chamber P p (states y) true

section
variable (s : p.Sound P) (t : p.Uniform P) (hj : 12 ≤ j) (even : Even j)
  (z : Minim P p j x)
include s t hj even z

theorem trial_small (hi : i ∈ active P) :
    sob j (scaled P p (states x) i i.template) ≺ₖ radius i := by
  have h := pool s t hj z.mem
  have q := enough_even le_rfl even
  rcases active_cases hi with rfl | rfl | ⟨hp, o, rfl⟩
  · exact (h.narrow_trial (near z.mem .broad) le_rfl).trans_strict
      (by change _ ≺ₖ slipRoot; otame [slipRoot_tiny, slipRoot_pos])
  · exact (h.broad_trial q).trans_strict
      (by change _ ≺ₖ slipRoot^2; otame [slipRoot_tiny, slipRoot_pos])
  · exact (h.outer_trial hp o q).trans_strict
      (by change _ ≺ₖ slipRoot^2; otame [mu_mist, slipRoot_mist])

theorem equilibrium : Rest P p (states x) j := by
  have h := pool s t hj z.mem
  refine ⟨h, fun _ => (sym ..).pure rfl, ?_⟩
  intro i hi
  have m := h.model hi (enough_even le_rfl even)
  have f := h.op_form (present_of_active hi) 0
  have inv (v) := invariant (v := v) h (fun _ _ => (sym ..).pure rfl) hi
  obtain ⟨w, l, md⟩ := m.choose f (h.scale i) inv
  have b := (m.proximity md).trans_strict (trial_small s t hj even z hi)
  obtain ⟨y, hy, eq, same⟩ := update z.mem l.span l.sector l.unit (by kgrow [b, radius_pos i])
  have e := single h (pool s t hj hy) hi same (z.min hy)
  rw [eq] at e
  have L : Lowest (Sym i true) (p.op P (states x) i 0) 0 (states x i 0) :=
    ⟨h.gal hi 0, sym .., (sob_zero (h.soft hi 0)).trans (h.norm hi 0),
      fun gv pv nv => e.trans (l.least gv pv nv)⟩
  exact L.eigen f (sym_sector i true)
    ((inv _ L.span L.sector).span (f.soft L.span.soft))

end

/-! ### Parameter dependence -/

theorem states_clear (j i) : ClearOn 10 (fun x => states x i 0) (box j) := by
  have l : LiftsOn (fun x => x i) (box j) := LiftsOn.id.apply i
  have c : ClearOn 10 (fun x => (x i).val) (box j) :=
    ⟨MapZ.unbundle l, fun _ hx => band_ceiling (hx i).1⟩
  have v : ClearOn 10 (fun x => trial i (x i)) (box j) := by
    unfold trial
    oclear [band_ceiling (template_ceil i), sym_clear c i true]
  unfold states selectState
  oclear [fun x (hx : x ∈ box j) => trial_nonzero hx i]

theorem chamber_lifts {A X : Type} [Reps A X] {s : Set A} {p : A → Pairing} {x : A → Params}
    (z : Pairing.Joint p s P) (sound : ∀ a ∈ s, (p a).Sound P) (l : LiftsOn x s)
    (mem : ∀ a ∈ s, x a ∈ box j) :
    LiftsOn (fun a => chamber P (p a) (states (x a)) true) s := by
  have c i := (states_clear j i).comp l (fun a ha => mem a ha)
  have cov : CoveredOn P 10 (fun a => states (x a)) s := by
    intro i _
    change ClearOn 10 (fun a : A × K => states (x a.1) i 0) (s ×ˢ Set.univ)
    oclear
  unfold chamber
  refine LiftsOn.sum fun i hi => ?_
  have a := opp_active hi
  refine LiftsOn.mul ?_
    (z.cost sound (present_of_active a) (by norm_num) cov (c i) (.const 0))
  unfold mass
  oclear [z.mass i a]

theorem exists_minim (s : p.Sound P) (j) : ∃ x, Minim P p j x := by
  have l : LiftsOn (fun x => chamber P p (states x) true) (box j) :=
    chamber_lifts s.joint (fun _ _ => s) .id (fun _ hx => hx)
  obtain ⟨x, m, t⟩ := (compact j).exists_isMinOn (nonempty _) l
  exact ⟨x, m, fun hy => t hy⟩

/-- Pick at one order. -/
def pick (P : Bool) (p : Pairing) : Params :=
  open scoped Classical in
  if s : p.Sound P then (exists_minim s 12).choose else (nonempty 12).choose

theorem pick_minim (s : p.Sound P) : Minim P p 12 (pick P p) := by
  rw [pick, dite_eq_left s]
  exact (exists_minim s 12).choose_spec

theorem solves (s : p.Sound P) (t : p.Uniform P) : Unmod P p (states (pick P p)) := by
  have h := equilibrium s t le_rfl (by decide) (pick_minim s)
  have a : ActiveShape P (states (pick P p)) := by
    refine ⟨fun {i} hi ψ =>
      ⟨h.soft hi ψ, h.unit hi ψ, h.center hi ψ, fun j => ?_⟩, h.lifts⟩
    obtain ⟨x, m⟩ := exists_minim s ((j+6)+(j+6))
    have g := equilibrium s t (by omega) ⟨_, rfl⟩ m
    rw [h.unique g hi]
    exact g.approx hi ψ (by omega)
  refine ⟨a, s, t, h.const, h.pure, ?_⟩
  intro i hi ψ
  rw [h.op_const hi, h.cost_const hi, h.const hi]
  rw [← cut_op s a (present_of_active hi) 0 (a.good hi 0)]
  exact h.eqn hi

/-- Lifting through minimization. -/
theorem lift_choice {A X B Y : Type} [Reps A X] [Reps B Y]
    {s : Set A} {t : Set B} {e r : A × B → K} {w : A → B}
    (compact : CompactZ t)
    (le : LiftsOn e (s ×ˢ t)) (lr : LiftsOn r (s ×ˢ t))
    (mem : ∀ a ∈ s, w a ∈ t)
    (low : ∀ a ∈ s, ∀ b ∈ t, e (a, w a) ≤ e (a, b))
    (sole : ∀ a ∈ s, ∀ b ∈ t, e (a, b) ≤ e (a, w a) → r (a, b) = r (a, w a)) :
    LiftsOn (fun a => r (a, w a)) s := by
  let val (a) := e (a, w a)
  have lv : LiftsOn val s := by
    refine LiftsOn.minOn (f := Function.curry e) le compact ?_
    intro a ha
    refine ⟨⟨_, mem _ ha, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact low a ha b hb
  let u := s ×ˢ (Set.univ : Set K)
  have higher : DetectOn (u ×ˢ t) (fun z => val z.1.1 < e (z.1.1, z.2)) := by
    unfold u
    refine DetectOn.lt ?_ ?_ <;> oclear
  have test (R : K → K → Prop)
      (h : DetectOn (u ×ˢ t) (fun z => R (r (z.1.1, z.2)) z.1.2)) :
      DetectOn u (fun z => R (r (z.1, w z.1)) z.2) := by
    obtain ⟨x, m⟩ := compact
    refine ((higher.or h).forall_compact x (fun _ => m.sound) (fun b hb =>
      let ⟨y, hy, r⟩ := m.complete hb
      ⟨y, r, hy⟩)).congr ?_
    rintro ⟨a, y⟩ ⟨ha, _⟩
    constructor
    · intro f
      exact (f _ (mem a ha)).resolve_left (lt_irrefl _)
    · intro p b hb
      exact or_iff_not_imp_left.mpr fun n =>
        (sole a ha b hb (not_lt.mp n)).symm ▸ p
  refine liftsOn_iff_graph.mpr ⟨test (· > ·) ?_, test (· < ·) ?_⟩ <;>
    unfold u <;> apply DetectOn.lt <;> oclear

theorem builder : ∃ b, Builder b := by
  refine ⟨_, solves, ?_⟩
  intro A X _ p s P z sound unif i hi
  let r (x : (A × Y) × Params) := (states x.2 i 0 x.1.2).re
  let e (x : (A × Y) × Params) := chamber P (p x.1.1) (states x.2) true
  let w (x : A × Y) := pick P (p x.1)
  have m x (hx : x ∈ s ×ˢ Set.univ) : Minim P (p x.1) 12 (w x) :=
    pick_minim (sound _ hx.1)
  have l : LiftsOn (fun x => r (x, w x)) (s ×ˢ Set.univ) := by
    refine lift_choice (e := e) (compact 12) ?_ ?_ (fun x hx => (m x hx).mem)
      (fun x hx _ => (m x hx).min) ?_
    · unfold e
      refine chamber_lifts (z.comp ?_ (fun x hx => hx.1.1))
        (fun x hx => sound _ hx.1.1) ?_ (fun x hx => hx.2) <;> oclear
    · unfold r
      oclear (width := 10) [states_clear 12 i]
    · intro x hx y hy le
      have n : Minim P (p x.1) 12 y :=
        ⟨hy, fun g => le.trans ((m x hx).min g)⟩
      have eq := (equilibrium (sound _ hx.1) (unif _ hx.1) le_rfl (by decide) n).unique
        (equilibrium (sound _ hx.1) (unif _ hx.1) le_rfl (by decide) (m x hx)) hi
      exact congrArg (fun f => (f 0 x.2).re) eq
  refine l.ofK.congr fun x _ => ?_
  exact KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans ((sym (w x) i).pure rfl x.2).symm)

end Construction

end Build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
