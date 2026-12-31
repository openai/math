module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Jet bounds for the gas estimates

We measure fields on the cylinder by a jet norm at each point, and
brightness fields similarly with ambient momentum included. In addition
to the natural scaling in the position variable, we can price derivatives
at a scale `B` (to track tame estimates in high-regularity inputs). We can
also allow some growth, e.g. to work with variations with secular growth
in log-radius, and to deduce locality.

These are ultrapower estimates, with the budget also selectable. In
particular one can work with qualitative solvability issues even if
high norms are huge: put that cost into the budget.

See `xc` and `pc` for the chart normalization, `Band` and `Cost` for the
parameters. `XBound` and `PBound` are our field estimates; `Deep` also
controls a first spacetime derivative (for tensor fields). `Air` is
our metric hypothesis, using `Modeled` to formulate the propagation
requirement in a way robust across scales.

Also built here is the gauge for a fixed-point construction: `fine`, and
its relation with `PBound`. And the key estimates `finer`,
`finer_lin` for high-order control based on first-order propagation.

Part of the proof concerning normalized brightness, cf. V.C1.4–1.5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {i j k n : ℕ}
  {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Scaling a chart -/

section Zoom
open scoped FastInstances.Normed

def step (B : ℝ) (x v : E) : E := x + B⁻¹ • v

variable {B : ℝ} {f : E → F} {x : E} {m : ℕ∞ω}

@[simp] theorem step_zero : step B x 0 = x := by simp [step]

theorem step_cd : ContDiff ℝ m (step B x) :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem step_cdAt : ContDiffAt ℝ m (step B x) 0 := step_cd.contDiffAt

theorem cd_step (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (fun v => f (step B x v)) 0 :=
  ContDiffAt.comp (f := step B x) 0 (by rwa [step_zero]) step_cdAt

theorem cd_step_iff (hB : B ≠ 0) :
    ContDiffAt ℝ m (fun v => f (step B x v)) 0 ↔ ContDiffAt ℝ m f x := by
  refine ⟨fun h => ?_, cd_step⟩
  have g : ContDiffAt ℝ m (fun y => B • (y - x)) x :=
    (contDiffAt_id.sub contDiffAt_const).const_smul _
  let t := (fun y => B • (y - x))
  have h' := ContDiffAt.comp (g := fun v => f (step B x v)) (f := t) x (by simpa [t] using h) g
  simpa [Function.comp_def, step, t, hB] using h'

theorem iter_step (hf : ContDiffAt ℝ k f x) :
    iteratedFDeriv ℝ k (fun v => f (step B x v)) 0 = B⁻¹ ^ k • iteratedFDeriv ℝ k f x := by
  let L := B⁻¹ • ContinuousLinearMap.id ℝ E
  have h : ContDiffAt ℝ k (fun v => f (x + v)) (L 0) :=
    ContDiffAt.comp (f := (x+·)) _ (by simpa) (contDiffAt_const.add contDiffAt_id)
  refine (iteratedFDeriv_comp_clm L h).trans ?_
  rw [iteratedFDeriv_comp_add_left, map_zero, add_zero]
  ext v
  change iteratedFDeriv ℝ k f x (fun i => B⁻¹ • v i) = B⁻¹ ^ k • _
  simpa using (iteratedFDeriv ℝ k f x).map_smul_univ (fun _ => B⁻¹) v

theorem jnorm_step_iter_iff (hf : ContDiffAt ℝ k f x) (hB : 0 < B) {r : ℝ} :
    jnorm k (fun v => f (step B x v)) 0 ≤ r ↔
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ r * B ^ i := by
  rw [jnorm_le_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [iter_step (hf.of_le (Nat.cast_le.mpr hi)), norm_smul, inv_pow, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hB i)), inv_mul_le_iff₀ (pow_pos hB i), mul_comm]

theorem jnorm_step_iff (hf : ContDiffAt ℝ k f x) (hB : 1 ≤ B) {r : ℝ} :
    jnorm k (fun v => f (step B x v)) 0 ≤ r ↔
      ∀ i ≤ k, jnorm i f x ≤ r * B ^ i := by
  have e := jnorm_step_iter_iff (r := r) hf (zero_lt_one.trans_le hB)
  refine ⟨fun h i hi => jnorm_le_iff.mpr fun j hj => ((e.mp h) j (hj.trans hi)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) ((jnorm_nonneg ..).trans h)), ?_⟩
  exact fun h => e.mpr fun i hi => jnorm_le_iff.mp (h i hi) i le_rfl

theorem jnorm_step_le (hf : ContDiffAt ℝ k f x) (hB : 1 ≤ B) :
    jnorm k (fun v => f (step B x v)) 0 ≤ jnorm k f x :=
  (jnorm_step_iff hf hB).mpr fun _ hi => (jnorm_mono hi).trans
    (le_mul_of_one_le_right (jnorm_nonneg ..) (one_le_pow₀ hB))

theorem jnorm_le_step (hf : ContDiffAt ℝ k f x) (hB : 1 ≤ B) :
    jnorm k f x ≤ jnorm k (fun v => f (step B x v)) 0 * B ^ k :=
  (jnorm_step_iff hf hB).mp le_rfl _ le_rfl

end Zoom

theorem pin_nat {m : Hy ℕ} (h : Ev (m ≤ k)) : ∃ j ≤ k, Ev (m = j) := by
  induction k with
  | zero => exact ⟨0, le_rfl, h.mono (fun h => Nat.eq_zero_of_le_zero h)⟩
  | succ k ih =>
    have : Ev (m ≤ k ∨ m = k + 1) := h.mono (by intros; omega)
    rcases ev_or.mp this with h | h
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, hj.trans k.le_succ, he⟩
    · exact ⟨_, le_rfl, h⟩

/-! ## Band and scaled jet estimates -/

/-- Scale and loss-budget parameter. One often takes the plain band (unit
frequency, base budget), but to show qualitative regularity, it can
also help to work at huge `B` with losses polynomial in `B`. For
high Sobolev control we need a more delicate tame estimate, working at
huge `B` and base budget. -/
structure Band where
  b : Budget
  B : Hy ℝ
  ge_one : Ev (1 ≤ B)

/-- In the regime where losing a power of `B` does not matter. -/
def Band.Soft (a : Band) : Prop := a.B ≲[a.b] 1

def plain : Band := ⟨.base, 1, .of_forall le_rfl⟩

theorem plain_soft : plain.Soft := .rfl

theorem Band.pos (a : Band) : Ev (0 < a.B) :=
  a.ge_one.mono (fun h => zero_lt_one.trans_le h)

theorem Band.Soft.pow {a : Band} (h : a.Soft) (k : ℕ) : a.B ^ k ≲[a.b] 1 :=
  Budget.PowClosed.const k h

variable {a : Band} {b : Budget}

section Hyper
open scoped FastInstances.Normed
variable {f : Hy (E → F)} {x : Hy E} {r : Hy ℝ}

theorem of_iter (h : Ev (ContDiffAt ℝ k f x))
    (ht : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≲[b] r) :
    JetAt b k r f x :=
  JetAt.of_iter h fun _ hi =>
    let ⟨_, hj, he⟩ := pin_nat hi
    .trans (.of_ev_eq (by filter_upwards [he] with u hu; rw [hu])) (ht _ hj)

variable {B : Hy ℝ}

private theorem step_it (hf : Ev (ContDiffAt ℝ k f x)) (hB : Ev (0 < B))
    (ht : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≲[b] r * B ^ i) :
    JetAt b k r (fun v => f (step B x v)) 0 := by
  refine of_iter (filter_all _ => cd_step ¡hf) fun i hi => ?_
  have p := ((Budget.Bound.refl (B ^ i)⁻¹).mul (ht i hi))
  refine .trans (.of_ev_eq ?_) (p.trans (.of_ev_eq ?_))
  · filter_upwards [hf, hB] with u hf hB
    rw [iter_step (hf.of_le (Nat.cast_le.mpr hi)), norm_smul, Real.norm_eq_abs,
      inv_pow, abs_of_pos (by positivity)]
  · filter_upwards [hB] with u hB
    rw [mul_comm r, inv_mul_cancel_left₀ (by positivity)]

theorem jet_step_iff (hB : Ev (1 ≤ B)) :
    JetAt b k r (fun v => f (step B x v)) 0 ↔
    Ev (ContDiffAt ℝ k f x) ∧ ∀ i ≤ k, jnorm i f x ≲[b] r * B ^ i := by
  have hp := hB.mono (fun h => one_pos.trans_le h)
  constructor
  · intro h
    have hc := filter_all _ => (cd_step_iff (¡hp).ne').mp ¡(h.cd)
    refine ⟨hc, fun i hi => .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (h.bound.mul .rfl)⟩
    exact filter_all _ => (jnorm_step_iff ¡hc ¡hB).mp le_rfl i hi
  · exact fun h => step_it h.1 hp fun i hi => .trans
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (iteratedFDeriv_le_jnorm le_rfl))) (h.2 i hi)

theorem jet_step_center (hf : Ev (ContDiffAt ℝ k f x)) (hB : Ev (1 ≤ B))
    (ht : ∀ i ≤ k, jnorm i f x ≲[b] B ^ (i - 1)) :
    JetAt b k B⁻¹ (fun v => f (step B x v) - f x) 0 := by
  have hp := hB.mono (fun h => one_pos.trans_le h)
  refine step_it (f := fun y => f y - f x) (hf.mono (fun h => h.sub contDiffAt_const))
    hp fun i hi => ?_
  cases i with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero]
    exact .zero
  | succ i =>
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((ht _ hi).trans (.of_ev_eq ?_))
    · filter_upwards [hf] with u hf
      rw [show (fun y => f y - f x) = f - (fun _ => f x) from rfl,
        iteratedFDeriv_sub_apply (hf.of_le (Nat.cast_le.mpr hi)) contDiffAt_const,
        iteratedFDeriv_const_of_ne i.succ_ne_zero, Pi.zero_apply, sub_zero]
      exact iteratedFDeriv_le_jnorm le_rfl
    · filter_upwards [hp] with u hu
      rw [Nat.add_sub_cancel, pow_succ', inv_mul_cancel_left₀ hu.ne']

theorem jet_step (hf : JetAt b k r f x) (hB : Ev (1 ≤ B)) :
    JetAt b k r (fun v => f (step B x v)) 0 :=
  .of_bound hf.bound (filter_all _ => ⟨cd_step ¡(hf.cd), jnorm_step_le ¡(hf.cd) ¡hB⟩)

theorem jet_step_center' (hf : JetAt b k 1 f x) (hB : Ev (1 ≤ B)) :
    JetAt b k B⁻¹ (fun v => f (step B x v) - f x) 0 :=
  jet_step_center hf.cd hB fun _ hi => (hf.of_le (.of_forall hi)).bound.trans
    (.of_le (.of_forall zero_le_one) (hB.mono (fun h => one_le_pow₀ h)))

end Hyper

/-! ## Truncated weights -/

/-- Truncated weight on the cylinder. -/
def wt (L : ℝ) (x : V n) : ℝ := 1 + min |L| |ell x|

@[simp] theorem wt_zero (x : V n) : wt 0 x = 1 := by simp [wt]

theorem wt_ge (L : ℝ) (x : V n) : 1 ≤ wt L x :=
  le_add_of_nonneg_right (le_min (abs_nonneg _) (abs_nonneg _))

theorem wt_pos (L : ℝ) (x : V n) : 0 < wt L x :=
  zero_lt_one.trans_le (wt_ge ..)

theorem wt_le (L : ℝ) (x : V n) : wt L x ≤ 1 + |L| := by
  unfold wt
  gcongr
  exact min_le_left ..

theorem wt_move (L : ℝ) {x : V n} {m : ℕ} {y : V m} {d : ℝ} (h : |ell x - ell y| ≤ d) :
    wt L x ≤ wt L y * (1 + d) := by
  have hd := (abs_nonneg _).trans h
  have hxy : min |L| |ell x| ≤ min |L| |ell y| + d := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left ..).trans (le_add_of_nonneg_right hd)) ((min_le_right ..).trans
      (by linarith only [h, abs_sub_abs_le_abs_sub (ell x) (ell y)]))
  rw [mul_add, mul_one]
  refine le_trans (b := wt L y + d) ?_ ?_
  · rw [wt, wt, add_assoc]
    gcongr
  · gcongr
    exact le_mul_of_one_le_left hd (wt_ge ..)

/-- Bound target (up to losses) as a function of position. Keep the field
`val` so the target is definitionally constant in the flat case. -/
structure Cost where
  r : Hy ℝ
  L : Hy ℝ
  val : Hy (∀ {n : ℕ}, V n → ℝ)
  spec {n : ℕ} [UIdx] (x : V n) : val x = r * wt L x

variable {c c' : Cost} {r : Hy ℝ}

def flat (r : Hy ℝ) : Cost where
  r := r
  L := 0
  val _ := r
  spec _ := by simp

instance : One Cost := ⟨flat 1⟩

def weighted (r L : Hy ℝ) : Cost where
  r := r
  L := L
  val x := r * wt L x
  spec _ := rfl

namespace Cost

def scale (c : Cost) (r : Hy ℝ) : Cost where
  r := c.r * r
  L := c.L
  val x := c.val x * r
  spec x := by rw [c.spec, mul_right_comm]

def Smaller (a : Band) (c d : Cost) : Prop :=
  ∀ ⦃n : ℕ⦄ (x : Hy (V n)), c.val x ≲[a.b] d.val x

def Product (a : Band) (c d e : Cost) : Prop :=
  ∀ ⦃n : ℕ⦄ (x : Hy (V n)), c.val x * d.val x ≲[a.b] e.val x

theorem Smaller.rfl : Smaller a c c := fun _ _ => .rfl

theorem Product.one_left : Product a 1 c c := fun _ _ => .of_ev_eq (.of_forall (one_mul _))

theorem Product.one_right : Product a c 1 c := fun _ _ => .of_ev_eq (.of_forall (mul_one _))

theorem scale_small (hr : r ≲[a.b] 1) : Smaller a (c.scale r) c :=
  fun _ _ => .mul_right .rfl hr

theorem move (c : Cost) {x : Hy (V n)} {m : ℕ} {y : Hy (V m)} (h : ell x - ell y ≲[b] 1) :
    c.val x ≲[b] c.val y := by
  simp only [@Cost.spec c]
  refine .mul .rfl (.trans (.of_le (.of_forall (wt_pos ..).le)
    (.of_forall (wt_move _ (y := y) le_rfl))) ?_)
  exact .mul_right .rfl (.add .rfl h.abs)

theorem smaller_flat (c : Cost) :
    Smaller a c (flat (c.r * (1 + |c.L|))) := by
  intro _ x
  simp only [@Cost.spec c]
  exact .mul .rfl (.of_le (.of_forall (wt_pos ..).le) (.of_forall (wt_le ..)))

end Cost

/-! ## Charts -/

abbrev Pair (n : ℕ) := V n × V 3

def xc (B : ℝ) (x v : V n) : V n :=
  rad x • step B (dir x) v

def pc (B : ℝ) (z v : Pair n) : Pair n :=
  (xc B z.1 v.1, step B z.2 v.2)

section Charts

variable {x : V n} {z : Pair n} {B : ℝ} {m : ℕ∞ω}

@[simp] theorem xc_zero : xc B x 0 = x := by simp [xc, rad_smul_dir]

@[simp] theorem pc_zero : pc B z 0 = z := by simp [pc]

theorem pc_fst (v : Pair n) : (pc B z v).1 = xc B z.1 v.1 := rfl
theorem pc_snd (v : Pair n) : (pc B z v).2 = step B z.2 v.2 := rfl

theorem xc_cd : ContDiff ℝ m (xc B x) := step_cd.const_smul _

theorem pc_cd : ContDiff ℝ m (pc B z) :=
  (xc_cd.comp contDiff_fst).prodMk (step_cd.comp contDiff_snd)

theorem xc_tendsto : Tendsto (xc B x) (𝓝 0) (𝓝 x) := by
  simpa using ((xc_cd (B := B) (x := x) (m := 0)).continuous.tendsto 0)

theorem pc_tendsto : Tendsto (pc B z) (𝓝 0) (𝓝 z) := by
  simpa using ((pc_cd (B := B) (z := z) (m := 0)).continuous.tendsto 0)

theorem cd_xc {f : V n → E} (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (fun v => f (xc B x v)) 0 :=
  ContDiffAt.comp 0 (by simpa) xc_cd.contDiffAt

theorem cd_pc {f : Pair n → E} (hf : ContDiffAt ℝ m f z) :
    ContDiffAt ℝ m (fun v => f (pc B z v)) 0 :=
  ContDiffAt.comp 0 (by simpa) pc_cd.contDiffAt

private theorem cd_iff {x : E} {y : F} {f : E → G}
    {d : F → E} {e : E → F} (hd : ContDiffAt ℝ m d y) (he : ContDiffAt ℝ m e x)
    (hx : e x = y) (hd' : ∀ t, d (e t) = t) :
    ContDiffAt ℝ m (fun v => f (d v)) y ↔ ContDiffAt ℝ m f x := by
  subst y
  refine ⟨fun h => ?_, fun h => ContDiffAt.comp _ (by rwa [hd']) hd⟩
  simpa only [Function.comp_def, hd'] using h.comp x he

theorem cd_xdir {f : V n → E} (hx : x ≠ 0) :
    ContDiffAt ℝ m (fun y => f (rad x • y)) (dir x) ↔ ContDiffAt ℝ m f x :=
  cd_iff (contDiffAt_id.const_smul _)
    (e := ((rad x)⁻¹ • ·)) (contDiffAt_id.const_smul _) rfl
    (smul_inv_smul₀ (rad_pos_iff.mpr hx).ne')

theorem cd_pdir {f : Pair n → E} (hz : z.1 ≠ 0) :
    ContDiffAt ℝ m (fun v => f (rad z.1 • v.1, v.2)) (dir z.1, z.2) ↔ ContDiffAt ℝ m f z :=
  cd_iff ((contDiffAt_fst.const_smul _).prodMk contDiffAt_snd)
    ((contDiffAt_fst.const_smul (rad z.1)⁻¹).prodMk contDiffAt_snd) rfl fun _ =>
      Prod.ext (smul_inv_smul₀ (rad_pos_iff.mpr hz).ne' _) rfl

theorem cd_xc_iff {f : V n → E} (hx : x ≠ 0) (hB : B ≠ 0) :
    ContDiffAt ℝ m (fun v => f (xc B x v)) 0 ↔ ContDiffAt ℝ m f x :=
  (cd_step_iff (f := fun y => f (rad x • y)) hB).trans (cd_xdir hx)

theorem cd_pc_iff {f : Pair n → E} (hz : z.1 ≠ 0) (hB : B ≠ 0) :
    ContDiffAt ℝ m (fun v => f (pc B z v)) 0 ↔ ContDiffAt ℝ m f z :=
  (cd_step_iff (f := fun v : Pair n => f (rad z.1 • v.1, v.2)) hB).trans (cd_pdir hz)

end Charts

/-! ## Field estimates -/

/-- Weighted jet estimates for fields on the cylinder. -/
def XBound (a : Band) (k : ℕ) (c : Cost) (f : Hy (V n → E)) : Prop :=
  ∀ x : Hy (V n), Ev (x ≠ 0) → JetAt a.b k (c.val x) (fun v => f (xc a.B x v)) 0

/-- Weighted jet estimates for phase fields. -/
def PBound (a : Band) (k : ℕ) (c : Cost) (f : Hy (V n → V 3 → E)) : Prop :=
  ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) →
    JetAt a.b k (c.val z.1) (fun v => Function.uncurry f (pc a.B z v)) 0

section X
variable {f g : Hy (V n → E)}

theorem XBound.smaller (h : XBound a k c f) (hc : c.Smaller a c') :
    XBound a k c' f :=
  fun _ hx => (h _ hx).mono (hc _)

theorem XBound.lower (h : XBound a k c f) (hj : j ≤ k) :
    XBound a j c f :=
  fun _ hx => (h _ hx).of_le (.of_forall hj)

protected theorem XBound.zero : XBound a k c (n := n) (E := E) 0 :=
  fun _ _ => .zero

protected theorem XBound.add (h : XBound a k c f) (hg : XBound a k c g) :
    XBound a k c (f + g) :=
  fun _ hx => (h _ hx).add (hg _ hx)

protected theorem XBound.neg (h : XBound a k c f) :
    XBound a k c (-f) :=
  fun _ hx => (h _ hx).neg

protected theorem XBound.sub (h : XBound a k c f) (hg : XBound a k c g) :
    XBound a k c (f - g) :=
  fun _ hx => (h _ hx).sub (hg _ hx)

theorem XBound.congr (h : XBound a k c f) (he : Ev (f = g)) :
    XBound a k c g := fun _ hx => (h _ hx).congr (by
  filter_upwards [he] with u hu
  rw [hu])

variable {x : Hy (V n)}

theorem XBound.cd (h : XBound a k c f) (hx : Ev (x ≠ 0)) :
    Ev (ContDiffAt ℝ k f x) :=
  filter_all _ => (cd_xc_iff ¡hx (¡a.pos).ne').mp ¡((h x hx).cd)

theorem XBound.isCd (h : XBound a k c f) (hz : Ev (f 0 = 0)) : Ev (IsCd k f) := by
  have hc : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.cd
  exact filter_all _ => ⟨¡hz, fun hx => (¡hc) _ hx⟩

theorem XBound.jet (h : XBound a k c f) (hx : Ev (x ≠ 0)) (hi : i ≤ k) :
    cnorm i f x ≲[a.b] c.val x * a.B ^ i :=
  ((jet_step_iff (f := fun y => f (rad x • y)) (x := dir x) a.ge_one).mp (h _ hx)).2 _ hi

theorem XBound.of_tame
    (hf : ∀ x : Hy (V n), Ev (x ≠ 0) → Ev (ContDiffAt ℝ k f x))
    (h : ∀ x : Hy (V n), Ev (x ≠ 0) → ∀ i ≤ k, cnorm i f x ≲[a.b] c.val x * a.B ^ i) :
    XBound a k c f :=
  fun x hx => (jet_step_iff (f := fun y => f (rad x • y)) (x := dir x) a.ge_one).mpr
    ⟨filter_all _ => (cd_xdir ¡hx).mpr ¡(hf x hx), h x hx⟩

theorem XBound.of_top
    (hf : ∀ x : Hy (V n), Ev (x ≠ 0) → Ev (ContDiffAt ℝ k f x))
    (h : ∀ x : Hy (V n), Ev (x ≠ 0) → cnorm k f x ≲[a.b] c.val x) :
    XBound a k c f :=
  fun x hx => jet_step (f := fun y => f (rad x • y)) (x := dir x)
    ⟨filter_all _ => (cd_xdir ¡hx).mpr ¡(hf x hx), h x hx⟩ a.ge_one

theorem cnorm_bound_iff :
    f ≲g[b, cdGauge k] r ↔
    Ev (IsCd k f) ∧ ∀ x : Hy (V n), Ev (x ≠ 0) → cnorm k f x ≲[b] r := by
  constructor
  · rintro ⟨_, hf, h⟩
    refine ⟨filter_all _ => (¡hf).1, fun _ hx => .trans
      (.of_le (.of_forall (cnorm_nonneg ..)) (filter_all _ => (¡hf).3 ¡hx)) h⟩
  · rintro ⟨hf, h⟩
    obtain ⟨C, hc, hp, hb⟩ := b.uniform (· ≠ 0) (cnorm k f) (fun _ => r) h
    refine ⟨C * |r|, ?_, .mul_left (b.bound_one.mpr hc) (.abs .rfl)⟩
    filter_upwards [hf, hp, hb] with u hf hp hb
    exact ⟨hf, by positivity, fun hx => (le_abs_self _).trans (hb _ hx)⟩

theorem XBound.of_gauge (h : f ≲g[a.b, cdGauge k] r) :
    XBound a k (flat r) f :=
  let ⟨hf, h⟩ := cnorm_bound_iff.mp h
  of_top (fun _ hx => filter_all _ => (¡hf).contDiffAt ¡hx) h

theorem XBound.to_gauge (h : XBound a k (flat r) f) (hz : Ev (f 0 = 0)) :
    f ≲g[a.b, cdGauge k] r * a.B ^ k :=
  cnorm_bound_iff.mpr ⟨h.isCd hz, fun _ hx => h.jet hx le_rfl⟩

theorem XBound.gauge (h : XBound a k (flat r) f) (hs : a.Soft) (hz : Ev (f 0 = 0)) :
    f ≲g[a.b, cdGauge k] r :=
  (h.to_gauge hz).trans (.mul_right .rfl (hs.pow k))

theorem XBound.mem (h : XBound a k c f) (hz : Ev (f 0 = 0)) :
    Ev ((cdGauge k).mem f) :=
  ((h.smaller c.smaller_flat).to_gauge hz).mem

end X

section P
variable {f g : Hy (V n → V 3 → E)}

theorem PBound.smaller (h : PBound a k c f) (hc : c.Smaller a c') :
    PBound a k c' f :=
  fun _ hx => (h _ hx).mono (hc _)

theorem PBound.lower (h : PBound a k c f) (hj : j ≤ k) :
    PBound a j c f :=
  fun _ hx => (h _ hx).of_le (.of_forall hj)

protected theorem PBound.zero : PBound a k c (n := n) (E := E) 0 :=
  fun _ _ => .zero

protected theorem PBound.add (h : PBound a k c f) (hg : PBound a k c g) :
    PBound a k c (f + g) :=
  fun _ hx => (h _ hx).add (hg _ hx)

protected theorem PBound.neg (h : PBound a k c f) :
    PBound a k c (-f) :=
  fun _ hx => (h _ hx).neg

protected theorem PBound.sub (h : PBound a k c f) (hg : PBound a k c g) :
    PBound a k c (f - g) :=
  fun _ hx => (h _ hx).sub (hg _ hx)

theorem PBound.congr (h : PBound a k c f) (he : Ev (f = g)) :
    PBound a k c g := fun _ hx => (h _ hx).congr (by
  filter_upwards [he] with u hu
  rw [hu])

end P

structure Shape (l : ℕ) (u : Phase n) : Prop where
  at_zero : u 0 = 0
  profile (x : V n) : Profile l (u x)

variable {l : ℕ}

namespace Shape
variable {u v : Phase n}

theorem mk' (hz : u 0 = 0) (hp : ∀ x, x ≠ 0 → Profile l (u x)) : Shape l u :=
  ⟨hz, fun x => if hx : x = 0 then by rw [hx, hz]; exact .zero else hp x hx⟩

protected theorem zero : Shape l (0 : Phase n) := ⟨rfl, fun _ => .zero⟩

protected theorem add (h : Shape l u) (g : Shape l v) : Shape l (u + v) :=
  ⟨by rw [Pi.add_apply, h.at_zero, g.at_zero, add_zero],
    fun x => (h.profile x).add (g.profile x)⟩

protected theorem sub (h : Shape l u) (g : Shape l v) : Shape l (u - v) :=
  ⟨by rw [Pi.sub_apply, h.at_zero, g.at_zero, sub_self],
    fun x => (h.profile x).sub (g.profile x)⟩

protected theorem smul (h : Shape l u) (c : ℝ) : Shape l (c • u) :=
  ⟨by rw [Pi.smul_apply, h.at_zero, smul_zero], fun x => (h.profile x).smul c⟩

theorem of_phase {m : ℕ∞ω} (h : IsPhase l m u) : Shape l u := ⟨h.at_zero, h.profile⟩

theorem of_mem (h : (phaseGauge l k).mem u) : Shape l u :=
  let ⟨_, h⟩ := h
  of_phase h.1

end Shape

section Phase
variable {f : Hy (Phase n)}
variable {z : Hy (Pair n)}

theorem PBound.cd (h : PBound a k c f) (hx : Ev (z.1 ≠ 0)) :
    Ev (ContDiffAt ℝ k (Function.uncurry f) z) :=
  filter_all _ => (cd_pc_iff ¡hx (¡a.pos).ne').mp ¡((h z hx).cd)

theorem PBound.isPhase (h : PBound a k c f) (hz : Ev (Shape l f)) : Ev (IsPhase l k f) := by
  have hc : Ev (∀ z : Pair n, z.1 ≠ 0 → ContDiffAt ℝ k (Function.uncurry f) z) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.cd
  exact filter_all _ => ⟨(¡hz).at_zero, (¡hz).profile, fun hx => (¡hc) (_, _) hx⟩

theorem PBound.jet (h : PBound a k c f) (hx : Ev (z.1 ≠ 0)) (hi : i ≤ k) :
    pnorm i f z.1 z.2 ≲[a.b] c.val z.1 * a.B ^ i :=
  ((jet_step_iff (f := fun y : Pair n => f (rad z.1 • y.1) y.2)
    (x := (dir z.1, z.2)) a.ge_one).mp (h _ hx)).2 _ hi

theorem PBound.of_tame
    (hf : ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) → Ev (ContDiffAt ℝ k (Function.uncurry f) z))
    (h : ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) → ∀ i ≤ k, pnorm i f z.1 z.2 ≲[a.b] c.val z.1 * a.B ^ i) :
    PBound a k c f :=
  fun z hx => (jet_step_iff (f := fun y : Pair n => f (rad z.1 • y.1) y.2)
    (x := (dir z.1, z.2)) a.ge_one).mpr
    ⟨filter_all _ => (cd_pdir ¡hx).mpr ¡(hf z hx), h z hx⟩

theorem PBound.of_top
    (hf : ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) → Ev (ContDiffAt ℝ k (Function.uncurry f) z))
    (h : ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) → pnorm k f z.1 z.2 ≲[a.b] c.val z.1) :
    PBound a k c f :=
  fun z hx => jet_step (f := fun y : Pair n => f (rad z.1 • y.1) y.2) (x := (dir z.1, z.2))
    ⟨filter_all _ => (cd_pdir ¡hx).mpr ¡(hf z hx), h z hx⟩ a.ge_one

theorem pnorm_bound_iff :
    f ≲g[b, phaseGauge l k] r ↔
    Ev (IsPhase l k f) ∧ ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) → pnorm k f z.1 z.2 ≲[b] r := by
  constructor
  · rintro ⟨_, hf, h⟩
    refine ⟨filter_all _ => (¡hf).1, fun _ hx => .trans
      (.of_le (.of_forall pnorm_nonneg) (filter_all _ => (¡hf).3 ¡hx)) h⟩
  · rintro ⟨hf, h⟩
    obtain ⟨C, hc, hp, hb⟩ := b.uniform (fun z : Pair n => z.1 ≠ 0)
      (fun z => pnorm k f z.1 z.2) (fun _ => r) h
    refine ⟨C * |r|, ?_, .mul_left (b.bound_one.mpr hc) (.abs .rfl)⟩
    filter_upwards [hf, hp, hb] with u hf hp hb
    exact ⟨hf, by positivity, fun hx => (le_abs_self _).trans (hb (_, _) hx)⟩

theorem PBound.of_gauge (h : f ≲g[a.b, phaseGauge l k] r) :
    PBound a k (flat r) f :=
  let ⟨hf, h⟩ := pnorm_bound_iff.mp h
  of_top (fun _ hx => filter_all _ => (¡hf).contDiffAt ¡hx) h

theorem PBound.to_gauge (h : PBound a k (flat r) f) (hz : Ev (Shape l f)) :
    f ≲g[a.b, phaseGauge l k] r * a.B ^ k :=
  pnorm_bound_iff.mpr ⟨h.isPhase hz, fun _ hx => h.jet hx le_rfl⟩

theorem PBound.gauge (h : PBound a k (flat r) f) (hs : a.Soft) (hz : Ev (Shape l f)) :
    f ≲g[a.b, phaseGauge l k] r :=
  (h.to_gauge hz).trans (.mul_right .rfl (hs.pow k))

theorem PBound.mem (h : PBound a k c f) (hz : Ev (Shape l f)) :
    Ev ((phaseGauge l k).mem f) :=
  ((h.smaller c.smaller_flat).to_gauge hz).mem

theorem germ_zero_shell {g : Phase n} (hl : l ≠ 0) (h : Shape l g)
    {B : ℝ} {z : Pair n} (hz : z.2 ∉ shell) :
    (fun v => Function.uncurry g (pc B z v)) =ᶠ[𝓝 0] 0 :=
  pc_tendsto.eventually (off_shell hl h.profile hz)

theorem PBound.of_shell (hl : l ≠ 0) (hf : Ev (Shape l f))
    (h : ∀ z : Hy (Pair n), Ev (z.1 ≠ 0) → Ev (z.2 ∈ shell) →
      JetAt a.b k (c.val z.1) (fun v => Function.uncurry f (pc a.B z v)) 0) :
    PBound a k c f := by
  intro z hx
  by_cases hp : Ev (z.2 ∈ shell)
  · exact h _ hx hp
  · exact JetAt.zero.congr (filter_all _ => germ_zero_shell hl ¡hf ¡(ev_not.mpr hp))

end Phase

/-! ## Fine gauge

Fixed-point space for brightness corrections on one side of the launch.
It uses the weighted jet bounds (same underlying phase gauge space,
restricted by support).
-/

def Dead (S : Set (V 4)) (u : Light) : Prop :=
  ∀ x ∈ S, ∀ p, u x p = 0

def PhaseSpace (k : ℕ) (S : Set (V 4)) (u : Light) : Prop :=
  (phaseGauge 2 k).mem u ∧ Dead S u

structure FineBall (k : ℕ) (S : Set (V 4)) (B L : ℝ) (u : Light) (r : ℝ) : Prop where
  phase : IsPhase 2 k u
  dead : Dead S u
  nonneg : 0 ≤ r
  jet (z : Pair 4) : z.1 ≠ 0 →
    jnorm k (fun v => Function.uncurry u (pc B z v)) 0 ≤ r * wt L z.1

def fine (k : ℕ) (S : Set (V 4)) (B L : ℝ) : Gauge Light :=
  ⟨FineBall k S B L⟩

section Fine
variable {S : Set (V 4)} {B L r : ℝ} {u : Light}

theorem FineBall.to_phase (h : FineBall k S B L u r) (hB : 1 ≤ B) :
    PhaseBall 2 k u (r * ((1 + |L|) * B ^ k)) := by
  have hr := h.nonneg
  refine ⟨h.phase, by positivity, ?_⟩
  intro x p hx
  refine (jnorm_le_step (h.phase.at_dir hx) hB).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (h.jet (x,p) hx).trans (mul_le_mul_of_nonneg_left (wt_le ..) hr)

theorem FineBall.of_phase (h : PhaseBall 2 k u r) (hB : 1 ≤ B) (hd : Dead S u) :
    FineBall k S B L u r :=
  ⟨h.isPhase, hd, h.nonneg, fun _ hz =>
    (jnorm_step_le (h.isPhase.at_dir hz) hB).trans
      ((h.bound hz).trans (le_mul_of_one_le_right h.nonneg (wt_ge ..)))⟩

theorem FineBall.space (h : FineBall k S B L u r) (hB : 1 ≤ B) : PhaseSpace k S u :=
  ⟨⟨_, h.to_phase hB⟩, h.dead⟩

theorem fine_mem (hB : 1 ≤ B) : (fine k S B L).mem u ↔ PhaseSpace k S u :=
  ⟨fun ⟨_, h⟩ => FineBall.space h hB, fun ⟨⟨_, h⟩, hd⟩ => ⟨_, FineBall.of_phase h hB hd⟩⟩

theorem fine_valid : (fine k S B L).Valid where
  nonneg _ _ h := h.3
  mono _ _ _ h hrs := ⟨h.1, h.2, h.3.trans hrs, fun z hz =>
    (h.4 z hz).trans (mul_le_mul_of_nonneg_right hrs (wt_pos ..).le)⟩
  closed _ r h := by
    have h₀ := h _ (lt_add_one r)
    refine ⟨h₀.1, h₀.2, le_of_forall_gt_imp_ge_of_dense (fun _ hs => (h _ hs).3), fun z hz => ?_⟩
    rw [← div_le_iff₀ (wt_pos ..)]
    exact le_of_forall_gt_imp_ge_of_dense (fun _ hs =>
      (div_le_iff₀ (wt_pos ..)).mpr ((h _ hs).4 z hz))
  zero := ⟨.zero, fun _ _ _ => rfl, le_rfl, fun _ _ => by
    rw [zero_mul]; exact jnorm_zero_fun.le⟩
  add _ _ _ _ h g := by
    refine ⟨h.1.add g.1, fun x hx p => ?_, add_nonneg h.3 g.3, fun z hz => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, h.2 x hx p, g.2 x hx p, add_zero]
    · rw [add_mul]
      exact (jnorm_add (cd_pc (h.1.contDiffAt hz)) (cd_pc (g.1.contDiffAt hz))).trans
        (add_le_add (h.4 z hz) (g.4 z hz))
  smul t _ _ h := by
    refine ⟨h.1.smul t, fun x hx p => ?_, mul_nonneg (abs_nonneg t) h.3, fun z hz => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, h.2 x hx p, smul_zero]
    · rw [mul_assoc]
      exact (jnorm_const_smul t (cd_pc (h.1.contDiffAt hz))).le.trans
        (mul_le_mul_of_nonneg_left (h.4 z hz) (abs_nonneg _))

theorem fine_separated (hB : 1 ≤ B) : (fine k S B L).Separated := by
  intro u h
  apply phaseGauge_separated (l := 2) (k := k)
  simpa only [phaseGauge_ball, zero_mul] using FineBall.to_phase h hB

theorem fine_complete (hc : (phaseGauge (n := 4) 2 k).Complete) (hB : 1 ≤ B) :
    (fine k S B L).Complete := by
  intro f hf h
  have hm (i) := (fine_mem hB).mp (hf i)
  obtain ⟨u, hu, ht⟩ := hc f (fun i => (hm i).1) fun ε hε => by
    let C := (1 + |L|) * B ^ k
    have hp : 0 < C := by unfold C; positivity
    obtain ⟨N, hN⟩ := h (ε / C) (div_pos hε hp)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hh : PhaseBall _ _ _ (ε / C * C) := FineBall.to_phase (hN i hi j hj) hB
    rwa [div_mul_cancel₀ ε hp.ne'] at hh
  have hd : Dead S u := by
    intro x hx p
    apply abs_nonpos_iff.mp
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨i, hi⟩ := (ht ε hε).exists
    simpa only [Pi.sub_apply, (hm i).2 x hx p, zero_sub, abs_neg]
      using PhaseBall.abs_le hi (x := x) (p := p)
  refine ⟨u, (fine_mem hB).mpr ⟨hu, hd⟩, fun ε hε => ?_⟩
  filter_upwards [ht ε hε] with i hi
  exact FineBall.of_phase hi hB (fun x hx p => by
    rw [Pi.sub_apply, Pi.sub_apply, (hm i).2 x hx p, hd x hx p, sub_self])

/-- Find a fixed point by contraction on the fine gauge. -/
theorem fine_fixed (hc : (phaseGauge (n := 4) 2 k).Complete) (hB : 1 ≤ B)
    {T : Light → Light} (hT : FineBall k S B L (T 0) r)
    (h : ∀ ⦃u v s⦄, FineBall k S B L (u - v) s →
      FineBall k S B L (T u - T v) ((1/2) * s)) :
    ∃ u, FineBall k S B L u (2 * r) ∧ T u = u ∧
      ∀ v, PhaseSpace k S v → T v = v → v = u := by
  let G := fine k S B L
  have hg : G.Valid := fine_valid
  obtain ⟨u, hu, he⟩ := hg.contraction (fine_complete hc hB) (g := T) (c := 1/2)
    (R := 2 * r) (by norm_num) (by norm_num)
    ((show (1 - 1 / 2) * (2 * r) = r by ring).symm ▸ hT)
    (fun _ _ _ _ _ hx => h hx)
  have hu' : T u = u := (sub_eq_zero.mp (fine_separated hB he)).symm
  refine ⟨u, hu, hu', fun v hv he' => ?_⟩
  have hb := hg.self (hg.sub_mem ((fine_mem hB).mpr hv) ⟨_, hu⟩)
  have hl := h hb
  rw [he', hu'] at hl
  have hl' := hg.norm_le hl
  exact sub_eq_zero.mp (fine_separated hB (hg.mono hb (by linarith only [hl'])))

end Fine

section HyperFine

variable {u : Hy Light} {S : Hy (Set (V 4))}

private theorem fine_iff_aux :
    u ≲g[a.b, fine k S a.B c.L] c.r ↔
      Ev (Shape 2 u) ∧ Ev (Dead S u) ∧ PBound a k c u := by
  constructor
  · rintro ⟨r, h, hr⟩
    refine ⟨filter_all _ => Shape.of_phase (¡h).1, filter_all _ => (¡h).2, fun z hz => ?_⟩
    simp only [@Cost.spec c]
    refine .of_bound (hr.mul .rfl) ?_
    filter_upwards [h, hz] with i h hz
    exact ⟨cd_pc (h.1.contDiffAt hz), h.4 z hz⟩
  · rintro ⟨hs, hd, h⟩
    obtain ⟨C, hc, hp, hb⟩ := jetAt_uniform a.b (fun z : Pair 4 => z.1 ≠ 0) (fun _ => k)
      (fun z => c.val z.1) (fun z v => Function.uncurry u (pc a.B z v)) (fun _ => 0) h
    refine ⟨C * |c.r|, ?_, .mul_left hc (.abs .rfl)⟩
    filter_upwards [h.isPhase hs, hd, hp, hb] with i hu hd hp hb
    refine ⟨hu, hd, by positivity, fun z hz => ?_⟩
    simpa only [c.spec, abs_mul, abs_of_pos (wt_pos ..), mul_assoc] using (hb z hz).2

private theorem change_B {a' : Band} (h : PBound a k c u)
    (he : a.b = a'.b) (hB : a.B ≲[a.b] a'.B) : PBound a' k c u :=
  PBound.of_tame (fun _ => h.cd) fun _ hx i hi => by
    rw [← he]
    exact (h.jet hx hi).trans (.mul .rfl (hB.pow i))

/-- Fine gauge criterion with the option to change to a comparable frequency. -/
theorem fine_iff {B : Hy ℝ} (hB : Ev (1 ≤ B)) (h₁ : B ≲ a.B) (h₂ : a.B ≲ B) :
    u ≲g[a.b, fine k S B c.L] c.r ↔
      Ev (Shape 2 u) ∧ Ev (Dead S u) ∧ PBound a k c u :=
  (fine_iff_aux (a := ⟨a.b, B, hB⟩)).trans
    (and_congr_right' (and_congr_right'
      ⟨fun h => change_B h rfl (a.b.of_bound h₁),
       fun h => change_B h rfl (a.b.of_bound h₂)⟩))

end HyperFine

/-! ## Refining a jet norm -/

section FineStep
open scoped FastInstances.Normed

variable {f : E → F} {D R : ℝ}

theorem step_zero_apply (D : ℝ) (v : E) : step D 0 v = D⁻¹ • v := zero_add _

/-- At finer resolution a bounded jet easily meets an envelope controlling
its constant term. -/
theorem finer (hf : ContDiffAt ℝ k f 0) (hD : 1 ≤ D) (h : ‖f 0‖ ≤ R)
    (hj : jnorm k f 0 ≤ R * D) :
    jnorm k (fun v => f (step D 0 v)) 0 ≤ R := by
  apply (jnorm_step_iter_iff hf (one_pos.trans_le hD)).mpr
  rintro (_ | i) hi
  · rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one]
  · exact ((iteratedFDeriv_le_jnorm hi).trans hj).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hD i.succ_ne_zero) ((norm_nonneg _).trans h))

/-- Analogous estimate for a transition map between charts when both
charts change to finer resolution: use the first derivative bound as
envelope. -/
theorem finer_lin (hf : ContDiffAt ℝ k f 0) (hD : 1 ≤ D) (hz : f 0 = 0)
    (h : ‖fderiv ℝ f 0‖ ≤ R) (hj : jnorm k f 0 ≤ R * D) :
    jnorm k (fun v => D • f (step D 0 v)) 0 ≤ R := by
  have hp := one_pos.trans_le hD
  have hR := (norm_nonneg _).trans h
  rw [jnorm_fun_const_smul D (cd_step hf), Real.norm_eq_abs, abs_of_pos hp,
    ← le_div_iff₀' hp, jnorm_step_iter_iff hf hp]
  rintro (_ | i) hi
  · rw [norm_iteratedFDeriv_zero, hz, norm_zero]
    positivity
  rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  cases i with
  | zero => rwa [pow_zero, mul_one, norm_iteratedFDeriv_one]
  | succ i =>
    exact ((iteratedFDeriv_le_jnorm hi).trans hj).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hD i.succ_ne_zero) hR)

theorem pc_finer (B D : ℝ) (z v : Pair n) :
    pc B z (step D 0 v) = pc (B * D) z v := by
  unfold pc xc
  rw [step_zero_apply, Prod.smul_fst, Prod.smul_snd]
  simp only [step, smul_smul, mul_inv]

end FineStep

/-! ## Some jet helpers -/

section Jet
open scoped FastInstances.Normed

variable {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E} {y : Hy F}

theorem jet_id_zero : JetAt b k 1 (fun v : E => v) 0 :=
  .id (by simp only [norm_zero]; exact .zero)

/-- Use the outer jet with a specified base point. -/
theorem bend (hg : JetAt b k r g y) (hf : JetAt b k 1 f x) (he : Ev (f x = y)) :
    JetAt b k r (fun v => g (f v)) x :=
  hf.comp_left (hg.congr_point (he.mono (fun h => h.symm))) (.const _)

theorem jet_pull_zero (hf : JetAt b k r f 0) (L : G →L[ℝ] E) :
    JetAt b k r (fun v => f (L v)) 0 :=
  bend hf (jet_id_zero.map L) (.of_forall (map_zero L))

theorem jet_fst (hf : JetAt b k r f 0) :
    JetAt b k r (fun v : E × G => f v.1) 0 :=
  jet_pull_zero hf (ContinuousLinearMap.fst ℝ E G)

theorem jet_snd (hf : JetAt b k r f 0) :
    JetAt b k r (fun v : G × E => f v.2) 0 :=
  jet_pull_zero hf (ContinuousLinearMap.snd ℝ G E)

theorem XBound.lift {u : Hy (V n → E)} (h : XBound a k c u) :
    PBound a k c (fun x _ => u x) :=
  fun _ hx => jet_fst (h _ hx)

theorem jet_up (h : JetAt Budget.base k r f x) : JetAt b k r f x :=
  h.mono_budget (Budget.base_le _)

theorem jet_global [FiniteDimensional ℝ E] {u : E → F}
    (hu : ContDiff ℝ ∞ u) (hx : ‖x‖ ≲ 1) :
    JetAt b k 1 u x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hx
  exact .of_compact (isCompact_closedBall 0 C)
    (fun _ _ => (hu.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (by simpa using hC)

theorem jet_after [FiniteDimensional ℝ F] {u : F → G} (hu : ContDiff ℝ ∞ u)
    (hf : JetAt b k 1 f x) (hx : ‖f x‖ ≲ 1) :
    JetAt b k 1 (fun v => u (f v)) x :=
  hf.comp_left (jet_global hu hx) (.const _)

end Jet

section Angular

variable {u : V n → E} {x : Hy (V n)} {B : Hy ℝ}

theorem jet_dir_pt (hu : ∀ x : V n, x ≠ 0 → ContDiffAt ℝ k u x)
    (hx : Ev (x ≠ 0)) : JetAt b k 1 u (dir x) :=
  JetAt.of_compact (isCompact_rad_eq 1)
    (fun x hx => hu x (rad_pos_iff.mp (lt_of_lt_of_eq one_pos hx.symm)))
    (hx.mono (fun h => rad_dir h))

theorem jet_rad_ratio (hx : Ev (x ≠ 0)) (hB : Ev (1 ≤ B)) :
    JetAt b k 1 (fun v => rad (xc B x v) / rad x) 0 :=
  (jet_step (jet_dir_pt (fun _ => contDiffAt_rad) hx) hB).congr (by
    filter_upwards [hx] with i hx
    have hp := rad_pos_iff.mpr hx
    exact Eventually.of_forall fun _ => by
      beta_reduce
      rw [xc, rad_smul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne'])

theorem jet_angular (hu : ∀ x : V n, x ≠ 0 → ContDiffAt ℝ k u x)
    (hs : ∀ x : V n, ∀ t : ℝ, 0 < t → u (t • x) = u x)
    (hx : Ev (x ≠ 0)) (hB : Ev (1 ≤ B)) :
    JetAt b k 1 (fun v => u (xc B x v)) 0 :=
  (jet_step (jet_dir_pt hu hx) hB).congr (hx.mono (fun h =>
    Eventually.of_forall fun _ => hs _ _ (rad_pos_iff.mpr h)))

theorem jet_angular_shift (hu : ∀ x : V n, x ≠ 0 → ContDiffAt ℝ k u x)
    (hs : ∀ x : V n, ∀ t : ℝ, 0 < t → u (t • x) = u x)
    (hx : Ev (x ≠ 0)) (hB : Ev (1 ≤ B)) :
    JetAt b k B⁻¹ (fun v => u (xc B x v) - u x) 0 :=
  (jet_step_center' (jet_dir_pt hu hx) hB).congr (by
    filter_upwards [hx] with i hx
    apply Eventually.of_forall
    intro v
    beta_reduce
    rw [xc, hs _ _ (rad_pos_iff.mpr hx), dir, hs x _ (inv_pos.mpr (rad_pos_iff.mpr hx))])

theorem dir_bound : XBound a k 1 (dir (n := n)) :=
  fun _ hx => jet_angular (fun _ => contDiffAt_dir) (fun _ _ hp => dir_smul hp _) hx a.ge_one

end Angular

/-! ## Metric control -/

section Metric

variable {g : Hy Tensor} {x : Hy (V 4)}

theorem modeled_point (hm : Modeled Base g) (hx : Ev (x ≠ 0)) :
    (∃ m : EAlg.Ten ℝ, Sliced (EAlg.mat m) ∧ Near (𝓝 m) (g x)) ∧ cnorm 2 g x ≲ 1 := by
  obtain ⟨j, hj⟩ := ev_exists.mp (hx.mono (fun h => exists_dy_mem_band h 0 zero_lt_one))
  simp only [mul_one] at hj
  let y : Hy (V 4) := dy j x
  obtain ⟨z, hz, hy⟩ := (isCompact_band ..).ultrafilter_le_nhds (ultra.map @y)
    (le_principal_iff.mpr hj)
  change Tendsto (@y) uf (𝓝 z) at hy
  obtain ⟨g₀, h₀, h⟩ := hm (-j)
  have h := h z hz.1
  refine ⟨⟨g₀ z, h₀.good z hz.1, ?_⟩, ?_⟩
  · simpa only [Near, Function.comp_def, id_eq, recenter_apply, y, dy_neg_dy] using
      h.tendsto.comp (tendsto_id.prodMk hy)
  · have hb := tendsto_cnorm (k := 2) hz.1 hy h
    simp only [cnorm_recenter, y, dy_neg_dy] at hb
    exact bound_one_iff.mpr ⟨_, hb.abs.eventually_le_const (lt_add_one _)⟩

/-- Metric conditions for estimates with `k` derivatives. On top
of the modeling condition: absolute (base-budget) tame derivative
bounds. If `B` is large enough to dominate an overall derivative
bound, they come for free (`Air.of_top`). -/
structure Air (a : Band) (k : ℕ) (g : Hy Tensor) : Prop where
  modeled : Modeled (Gentle k) g
  tame (i : ℕ) : i ≤ k + 1 → g ≲g[cdGauge i] a.B ^ (i - 2)

theorem modeled_base (hm : Modeled (Gentle k) g) : Modeled Base g :=
  hm.mono (fun _ h => h.base)

theorem Air.lower (h : Air a k g) (hj : j ≤ k) : Air a j g :=
  ⟨lower_modeled h.modeled hj, fun i hi => h.tame i (by omega)⟩

theorem Air.of_top (hm : Modeled (Gentle k) g) (ht : g ≲g[cdGauge (k+1)] a.B) :
    Air a k g := by
  refine ⟨hm, fun i hi => ?_⟩
  have h : g ≲g[cdGauge i] a.B := ht.map (.of_forall fun _ hu => CdBall.lower hu hi)
  rcases le_or_gt i 2 with h' | h'
  · rw [Nat.sub_eq_zero_of_le h']
    simp only [pow_zero]
    exact cnorm_bound_iff.mpr ⟨(cnorm_bound_iff.mp h).1, fun _ hx => .trans
      (.of_le (.of_forall (cnorm_nonneg ..)) (.of_forall (cnorm_mono h')))
      (Budget.base.of_bound (modeled_point (modeled_base hm) hx).2)⟩
  · exact h.trans (.of_le (filter_all _ => (¡a.pos).le)
      (filter_all _ => le_self_pow₀ ¡a.ge_one (by omega)))

theorem Air.isCd (h : Air a k g) : Ev (IsCd (k + 1) g) := by
  rw [← Nat.cast_succ]
  exact (cnorm_bound_iff.mp (h.tame _ le_rfl)).1

end Metric

/-- One extra derivative: the first derivative field also costs only
`c`. This convention includes the zero-at-origin condition. -/
structure Deep (a : Band) (k : ℕ) (c : Cost) (g : Hy Tensor) : Prop where
  isCd : Ev (IsCd (k+1) g)
  jet {x : Hy (V 4)} : Ev (x ≠ 0) → ∀ i ≤ k,
    cnorm (i+1) g x ≲[a.b] c.val x * a.B ^ i

namespace Deep
variable {g : Hy Tensor}

theorem field (h : Deep a k c g) : XBound a k c g :=
  .of_tame (fun _ hx => filter_all _ =>
    ((¡h.isCd).contDiffAt ¡hx).of_le (by simp))
    (fun _ hx i hi => .trans
      (.of_le (.of_forall (cnorm_nonneg ..)) (.of_forall (cnorm_mono i.le_succ)))
      (h.jet hx i hi))

theorem partials (h : Deep a k c g) (j : Fin 4) : XBound a k c (rpd j g) := by
  refine .of_tame (fun _ hx => filter_all _ =>
    ((¡h.isCd).rpd j le_rfl).contDiffAt ¡hx) (fun x hx i hi => ?_)
  refine .trans (.of_le (.of_forall (cnorm_nonneg ..))
    (filter_all _ => cnorm_rpd j ((¡h.isCd).of_le
      (add_le_add_left (Nat.cast_le.mpr hi) 1)) ¡hx)) ?_
  exact .mul_left (.mul_left (.const _) (jet_dir_pt (fun _ => contDiffAt_rad) hx).bound)
    (h.jet hx i hi)

theorem of_gauge (h : g ≲g[a.b, cdGauge (k+1)] r) : Deep a k (flat r) g :=
  let ⟨hf, h⟩ := cnorm_bound_iff.mp h
  ⟨by simpa only [Nat.cast_succ] using hf, fun hx i hi => by
    have he : 1 ≲[a.b] a.B ^ i :=
      .of_le (.of_forall zero_le_one) (filter_all _ => one_le_pow₀ ¡a.ge_one)
    refine .trans (.of_le (.of_forall (cnorm_nonneg ..))
      (.of_forall (cnorm_mono (Nat.succ_le_succ hi)))) ?_
    simpa only [mul_one, flat] using (h _ hx).mul he⟩

theorem of_field (h : XBound a (k+1) c g) (hz : Ev (g 0 = 0)) :
    Deep a k (c.scale a.B) g :=
  ⟨by simpa only [Nat.cast_succ] using h.isCd hz, fun hx i hi => by
    simpa only [pow_succ', ← mul_assoc, Cost.scale] using h.jet hx (Nat.succ_le_succ hi)⟩

theorem of_field_soft (h : XBound a (k+1) c g) (hz : Ev (g 0 = 0)) (hs : a.Soft) :
    Deep a k c g :=
  let h' := of_field h hz
  ⟨h'.isCd, fun hx i hi => (h'.jet hx i hi).trans (.mul (.mul_right .rfl hs) .rfl)⟩

theorem lower (h : Deep a k c g) (hj : j ≤ k) : Deep a j c g :=
  ⟨filter_all _ => (¡h.isCd).of_le (add_le_add_left (Nat.cast_le.mpr hj) 1),
    fun hx i hi => h.jet hx i (hi.trans hj)⟩

end Deep

theorem Air.deep {g : Hy Tensor} (h : Air a k g) : Deep a k 1 g :=
  ⟨h.isCd, fun hx i hi =>
    ((cnorm_bound_iff.mp ((h.tame _ (Nat.succ_le_succ hi)).mono (Budget.base_le _))).2 _ hx).trans
      (.of_le (filter_all _ => pow_nonneg (¡a.pos).le _) (by
        filter_upwards [a.ge_one] with u hu
        change _ ≤ 1 * _
        rw [one_mul]
        exact pow_le_pow_right₀ hu (by omega)))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin
