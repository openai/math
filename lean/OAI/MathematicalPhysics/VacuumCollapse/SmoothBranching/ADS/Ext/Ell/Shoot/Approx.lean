module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot.Radial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ax Filter Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
# Shooting from the bolt: admissible initial jets

For the exterior radial problem there is one band of data at the bolt,
not two. We construct initial jets explicitly rather than invoking
regular-singular ODE theory. This suffices for the existence argument,
by cutting off small errors at the bolt.

Here is the method.
* The prescribed datum is a trace matrix `h` in the angular band, on S².
* A `seed h` uses coframes to produce a field smooth through the bolt.
  The Wick coframe degenerates there. Nonetheless one can read off `h`
  from the two-jets of the field there, even allowing errors divisible
  by `rho` (= squared radius in the bolt plane). For this we also include
  an additive term in `seed` involving the time-time entry.
* Thus there's also a bound on the reading `h` in terms of two-jets.
* As the operator on a correction `rho Z` gives `Z/2` at the bolt,
  we can match the equation there exactly. Since the exterior equivalent
  of multiplying by `rho` is just multiplying by `srad-2`, the adjustment
  stays in the same angular band.
* Thus a residual force now vanishes at the bolt. A small additional error
  lets us cut it off around the bolt. Now we can solve the remaining
  equation by a radial propagation. We have our approximate solution
  for given `h`, though without controlling growth.
* Imposing the truncation Dirichlet condition on a large sphere is now
  a finite-dimensional shooting problem. Crucially the a priori estimate,
  when Dirichlet holds, is strong enough at the bolt to control the reading.
  By rank-nullity (see `shoot_approx`) we have a solution with arbitrarily
  small residual.
-/

section

namespace Bolt
open SmoothBranching.Extensions

open Chart Engine Kerr sph

abbrev Field := Pair .m
abbrev Trace (d : Grid) := Slice .m (bolt d)

variable {x y : V 4} {d : Grid} {u v : Field}

/-! ## Band fields and Wick partners -/

structure Stage (d : Grid) (u : Field) : Prop where
  above : Above .m (bolt d) 2 u.1
  ok : BOK .m 0 u

lemma stage (a : Above .m (bolt d) 2 u.1)
    (w : ∀ y ∈ wickDom, Rank.m.Symm (u.2 y) ∧ ContDiffAt ℝ ∞ u.2 y)
    (l : Linked u) : Stage d u where
  above := a
  ok := ⟨fun _ hx => (a _ hx.1).symm, fun _ hx => (a _ hx.1).near, fun _ hx => (a _ hx.1).both,
    fun _ hy => (w _ hy).1, fun _ hy => (w _ hy).2, l⟩

lemma Stage.add (h : Stage d u) (k : Stage d v) : Stage d (u+v) :=
  ⟨fun _ hx => (h.above _ hx).add (k.above _ hx), h.ok.add k.ok⟩

lemma Stage.sub (h : Stage d u) (k : Stage d v) : Stage d (u-v) :=
  ⟨fun _ hx => (h.above _ hx).sub (k.above _ hx), h.ok.sub k.ok⟩

lemma Stage.smul (h : Stage d u) (c : ℝ) : Stage d (c • u) :=
  ⟨fun _ hx => (h.above _ hx).smul (φ := fun _ => c) (positive hx) contDiff_const, h.ok.smul c⟩

lemma Stage.op [BLTheory] [ReductionTheory] (h : Stage d u) : Stage d (boltOp .m u) :=
  ⟨h.above.op le_rfl, ReductionTheory.bolt_regular (.inl rfl) h.ok⟩

lemma cd_rho (hy : y ∈ wickDom) : ContDiffAt ℝ ∞ rho y :=
  ((contDiffAt_apply ℝ ℝ 0 y).pow 2).add (((cd_height (wick_srad hy)).of_le le_top).pow 2)

/-- Scalar multiplication by a pair of scalars. -/
def times (f g : V 4 → ℝ) (u : Field) : Field :=
  (fun x => f x • u.1 x, fun y => g y • u.2 y)

lemma linked_times (h : Linked u) {f g} (e : ∀ x ∈ overlap, g (whirl x) = f x) :
    Linked (times f g u) := by
  intro x hx
  simp only [times, e x hx, map_smul]
  rw [Rank.pull_smul_real, Rank.pull_smul_real, h x hx]

def gap (x : V 4) := srad x - 2

def scale (φ : ℝ → ℝ) := times (φ ∘ gap) (φ ∘ rho)

lemma Stage.scale {φ : ℝ → ℝ} (h : Stage d u) (cd : ContDiff ℝ ∞ φ) :
    Stage d (scale φ u) :=
  stage (fun _ hx => (h.above _ hx).smul (φ := φ ∘ (· - 2)) (positive hx)
    (cd.comp (contDiff_id.sub contDiff_const)))
    (fun _ hy => ⟨(h.ok.wick_symm _ hy).smul_real _,
      (cd.contDiffAt.comp _ (cd_rho hy)).smul (h.ok.wick_cd _ hy)⟩)
    (linked_times h.ok.linked (fun _ hx => congrArg φ (rho_whirl hx)))

lemma dirn_coe (hx : 0 < srad x) : (dirn x).1 = unitDir x :=
  (eventually_incl_toSph (rad_pos_iff.mp hx)).eq_of_nhds

lemma dirn_whirl (hx : x ∈ overlap) : dirn (whirl x) = dirn x := by
  apply Subtype.ext
  rw [dirn_coe (wick_srad (whirl_mem hx)), dirn_coe (positive hx.1), unitDir_whirl hx]

/-- The exterior coframe matrix: diagonal, vanishing like `gap` in time slot. -/
def stamp (q : ℝ) : M := Matrix.diagonal (fun i => if i = 0 then q else 1)

lemma stamp_on (q : ℝ) (v : V 4) : stamp q *ᵥ v = tx (q * v 0) (sp v) := by
  funext i
  rw [stamp, Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [ite_eq_left rfl, tx_zero]
  · rw [ite_eq_right j.succ_ne_zero, one_mul, tx_succ]; rfl

lemma stamp_comm (q : ℝ) (g : G) : stamp q * g.mat = g.mat * stamp q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, stamp_on, stamp_on, g.on_tx,
    g.time, g.spatial, mul_left_comm]

lemma stamp_inverse {q : ℝ} (h : q ≠ 0) : stamp q⁻¹ * stamp q = 1 := by
  rw [stamp, stamp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  split
  · exact inv_mul_cancel₀ h
  · exact one_mul _

lemma cd_stamp : ContDiff ℝ ∞ stamp := by
  refine contDiff_iff_contDiffAt.mpr fun q => contDiffAt_matrix.mpr fun i j => ?_
  simp only [stamp, Matrix.diagonal_apply]
  split_ifs <;> first | exact contDiffAt_id | exact contDiffAt_const

lemma stamp_phase (q : ℝ) :
    imag * Rank.m.cast (stamp q) = Rank.m.cast (stamp q) * imag := by
  ext i j
  rw [imag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change _ * ((stamp q i j : ℝ) : ℂ) = ((stamp q i j : ℝ) : ℂ) * _
  rw [stamp, Matrix.diagonal_apply]
  split
  · subst j; rw [mul_comm]
  · rw [Complex.ofReal_zero, mul_zero, zero_mul]

/-- The Wick-side coframe (before complexification). -/
def hands (y w : V 4) :=
  tx (4 * (angularForm y ⬝ᵥ w))
    ((radialForm y ⬝ᵥ w) • unitDir y + (rho y + 2) • dn y w)

def clockface (y : V 4) : M :=
  LinearMap.toMatrix' {
    toFun := hands y
    map_add' v w := by
      simp only [hands, dotProduct_add, mul_add, dn, map_add, add_smul, smul_add]
      rw [← tx_add, add_add_add_comm]
    map_smul' c v := by
      simp only [hands, dotProduct_smul, dn, map_smul, RingHom.id_apply, ← tx_smul, smul_add,
        smul_eq_mul, mul_smul]
      rw [mul_left_comm, smul_comm (rho y + 2)] }

lemma clockface_on (y w : V 4) : clockface y *ᵥ w = hands y w :=
  LinearMap.toMatrix'_mulVec ..

lemma clockface_whirl (hx : x ∈ overlap) :
    clockface (whirl x) * jacmat whirl x = stamp (gap x) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have v := plane_link hx (Pi.single i 1)
  rw [← Matrix.mulVec_mulVec, stamp_on, clockface_on, hands, v.angular, v.radial, v.sphere,
    rho_whirl hx, unitDir_whirl hx, dn_eq (positive hx.1), sub_add_cancel,
    smul_inv_smul₀ (positive hx.1).ne', add_sub_cancel]
  unfold gap
  congr 1
  ring

lemma cd_hands (hy : y ∈ wickDom) (w : V 4) :
    ContDiffAt ℝ ∞ (fun z => hands z w) y :=
  have p := wick_srad hy
  have t := contDiffAt_apply ℝ ℝ (n := ∞) 0 y
  have v := (cd_height p).of_le (show ∞ ≤ ω from le_top)
  have h : ContDiffAt ℝ ∞ unitDir y := (cd_unitDir p).of_le le_top
  have a : ContDiffAt ℝ ∞ angularForm y :=
    (v.smul contDiffAt_const).sub (t.smul (contDiffAt_dr p))
  have b : ContDiffAt ℝ ∞ radialForm y :=
    ((contDiffAt_const.mul t).smul contDiffAt_const).add
      ((contDiffAt_const.mul v).smul (contDiffAt_dr p))
  have d : ContDiffAt ℝ ∞ (fun z => dn z w) y :=
    (h.fderiv_right le_rfl).clm_apply contDiffAt_const
  (contDiffAt_const.mul (a.dotProduct contDiffAt_const)).tx
    (((b.dotProduct contDiffAt_const).smul h).add (((cd_rho hy).add contDiffAt_const).smul d))

lemma cd_clockface (hy : y ∈ wickDom) : ContDiffAt ℝ ∞ clockface y := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [clockface, LinearMap.toMatrix'_apply]
  exact contDiffAt_pi.mp (cd_hands hy (Pi.single j 1)) i

lemma cast_mul (a b : M) : Rank.m.cast (a*b) = Rank.m.cast a * Rank.m.cast b :=
  Matrix.map_mul (L := a) (M := b) (f := Complex.ofRealHom)

/-- Wick prescription corresponding to pulling back by `stamp`. -/
def dial (y : V 4) (m : M) :=
  Rank.m.pull (Rank.m.cast (clockface y)) (Rank.m.pull imag (Rank.m.cast m))

lemma sym_dial (y : V 4) (m : M) (h : Rank.m.Symm m) : Rank.m.Symm (dial y m) :=
  ((Rank.m.cast_symm _ h).pull _).pull _

lemma cd_dial (hy : y ∈ wickDom) {m : V 4 → M} (h : ContDiffAt ℝ ∞ m y) :
    ContDiffAt ℝ ∞ (fun z => dial z (m z)) y :=
  Rank.m.contDiffAt_pull (Rank.m.cast.contDiff.contDiffAt.comp y (cd_clockface hy))
    (Rank.m.contDiffAt_pull contDiffAt_const (Rank.m.cast.contDiff.contDiffAt.comp y h))

lemma dial_whirl (hx : x ∈ overlap) (m : M) :
    Rank.m.pull (Rank.m.cast (jacmat whirl x)) (dial (whirl x) m) =
      Rank.m.pull imag (Rank.m.cast (Rank.m.pull (stamp (gap x)) m)) := by
  rw [dial, ← Rank.pull_mul, ← cast_mul, clockface_whirl hx, Rank.cast_pull,
    ← Rank.pull_mul, stamp_phase, Rank.pull_mul]
  rfl

/-! ## Seed -/

def mold (x : V 4) (m : M) : M :=
  Rank.m.pull (stamp (gap x)) m + m 0 0 • bl 0 x

def moldW (y : V 4) (m : M) : CM₄ :=
  dial y m + m 0 0 • (model 0).2 y

/-- Initial field for given band trace. -/
def seed (h : Trace d) : Field :=
  (fun x => mold x (h.val (dirn x)), fun y => moldW y (h.val (dirn y)))

variable (h k : Trace d)

def moldL (x : V 4) : M →ₗ[ℝ] M where
  toFun := mold x
  map_add' m n := by rw [mold, Rank.pull_add, Matrix.add_apply, add_smul, add_add_add_comm]; rfl
  map_smul' c m := by
    rw [mold, Rank.pull_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, mold, RingHom.id_apply, smul_add]

def moldLW (y : V 4) : M →ₗ[ℝ] CM₄ where
  toFun := moldW y
  map_add' m n := by
    rw [moldW, dial, map_add, Rank.pull_add, Rank.pull_add, Matrix.add_apply, add_smul, add_add_add_comm]; rfl
  map_smul' c m := by
    rw [moldW, dial, map_smul, Rank.pull_smul_real, Rank.pull_smul_real, Matrix.smul_apply,
      smul_eq_mul, mul_smul, moldW, dial, RingHom.id_apply, smul_add]

lemma seed_add : seed (h+k) = seed h + seed k :=
  Prod.ext (funext fun x => (moldL x).map_add (h.val _) (k.val _))
    (funext fun y => (moldLW y).map_add (h.val _) (k.val _))

lemma seed_smul (c : ℝ) : seed (c • h) = c • seed h :=
  Prod.ext (funext fun x => (moldL x).map_smul c (h.val _))
    (funext fun y => (moldLW y).map_smul c (h.val _))

lemma conj_time (g : G) (m : M) : g.conj m 0 0 = m 0 0 := by
  have q (p : M) : quad p dt dt = p 0 0 := by rw [quad, dt_dotProduct, dt_eq, Matrix.mulVec_single_one]; rfl
  rw [← q (g.conj m), ← q m, g.quad_conj]
  rcases g.dt_or with t | t <;> rw [t]
  simp [quad, Matrix.mulVec_neg]

lemma cd_gap (hx : 2 < srad x) : ContDiffAt ℝ ∞ gap x :=
  (contDiffAt_srad (positive hx)).sub contDiffAt_const

lemma spin0 : |(0 : ℝ)| < 1 := by norm_num

section

variable [BLTheory]

lemma conj_mold (hx : 2 < srad x) (g : G) (m : M) :
    g.conj (mold (g.mat *ᵥ x) m) = mold x (g.conj m) := by
  rw [mold, mold, g.conj_add, g.conj_smul, g.conj_bl hx, gap, g.radius, conj_time,
    G.conj, ← Rank.pull_mul, stamp_comm, Rank.pull_mul]
  rfl

lemma cd_seed (hx : 2 < srad x) :
    ContDiffAt ℝ ∞ (seed h).1 x :=
  have c := h.valid.nice.dir (positive hx)
  (Rank.m.contDiffAt_pull (cd_stamp.contDiffAt.comp x (cd_gap hx)) c).add
    ((contDiffAt_matrix.mp c 0 0).smul ((metric_schwarz hx).contDiffAt.of_le le_top))

lemma above_seed : Above .m (bolt d) 2 (seed h).1 := by
  intro x hx
  refine ⟨(above_event hx).mono fun y hy =>
    ((h.valid.symm (dirn y)).pull _).add (((metric_schwarz hy).isSymm).smul _),
    (above_event hx).mono fun _ hy => cd_seed h hy,
    ?_, ((h.valid.mode (dirn x)).map (moldL x)).cong ?_⟩
  · intro t
    simp only [seed, mold, dirn_shift, gap, srad_shiftT, (both_bl 0 x).time t]
  · intro g
    change g.conj (mold _ _) = _
    rw [conj_mold hx, g.on_dirn (positive hx)]
    rfl

lemma seed_stage [ChartTheory] : Stage d (seed h) := by
  refine stage (above_seed h) (fun y hy => ⟨?_, ?_⟩) ?_
  · have s : Rank.m.Symm ((model 0).2 y) := wick_symm spin0 hy
    exact (sym_dial _ _ (h.valid.symm _)).add (s.smul_real _)
  · have c := h.valid.nice.dir (wick_srad hy)
    exact (cd_dial hy c).add ((contDiffAt_matrix.mp c 0 0).smul ((wick_cd spin0 hy).of_le le_top))
  · intro x hx
    simp only [seed, dirn_whirl hx, moldW, mold]
    have e := model_linked spin0 _ hx
    rw [model_fst_zero] at e
    rw [Rank.pull_add, map_add, Rank.pull_add, map_smul, Rank.pull_smul_real, Rank.pull_smul_real, e]
    exact congrArg (· + _) (dial_whirl hx _)

end

/-! ## Partner of a localized field -/

/-- Associated exterior point. -/
def echo (y : V 4) := ray (rho y + 2) (dirn y)

lemma rad_echo (y : V 4) : srad (echo y) = rho y + 2 :=
  rad_ray (by linarith [rho_nonneg y]) _

lemma echo_whirl (hx : x ∈ overlap) :
    echo (whirl x) = shiftT (-(x 0)) x := by
  rw [echo, dirn_whirl hx, rho_whirl hx, sub_add_cancel, ray_dirn]

lemma cd_echo (hy : y ∈ wickDom) : ContDiffAt ℝ ∞ echo y :=
  have c : Nice incl := fun _ hx =>
    (contDiffAt_dir hx).congr_of_eventuallyEq (eventually_incl_toSph hx)
  contDiffAt_const.tx (((cd_rho hy).add contDiffAt_const).smul (c.dir (wick_srad hy)))

/-- Extension by zero at the bolt itself. -/
def extend (v : V 4 → M) : Field :=
  (v, fun y => if rho y = 0 then 0 else dial y (Rank.m.pull (stamp (rho y)⁻¹) (v (echo y))))

lemma extend_link {v : V 4 → M} (h : Above .m (bolt d) 2 v) : Linked (extend v) := by
  intro x hx
  simp only [extend, rho_whirl hx, ite_eq_right (sub_pos.mpr hx.1).ne', echo_whirl hx, (h _ hx.1).time _]
  refine (dial_whirl hx _).trans ?_
  rw [gap, ← Rank.pull_mul, stamp_inverse (sub_pos.mpr hx.1).ne', Rank.pull_one]

lemma extend_off {v : V 4 → M} {s : ℝ} (hs : 2 < s) (off : Off 2 s v)
    (h0 : rho y = 0) : (extend v).2 =ᶠ[𝓝 y] 0 := by
  filter_upwards [continuous_rho.continuousAt.eventually (gt_mem_nhds
    (show rho y < s - 2 by rw [h0]; exact sub_pos.mpr hs))] with z hz
  simp only [extend, Pi.zero_apply]
  split
  · rfl
  next hn =>
    have p := (rho_nonneg z).lt_of_ne' hn
    rw [off _ (by rw [rad_echo]; constructor <;> linarith)]
    simp only [Rank.pull_zero, dial, map_zero]

lemma extend_stage {v : V 4 → M} (h : Above .m (bolt d) 2 v)
    {s : ℝ} (hs : 2 < s) (off : Off 2 s v) : Stage d (extend v) := by
  refine stage h (fun y hy => ?_) (extend_link h)
  by_cases hn : rho y = 0
  · have e := extend_off hs off hn
    rw [e.eq_of_nhds]
    exact ⟨Rank.symm_zero _, contDiffAt_const.congr_of_eventuallyEq e⟩
  · have he := h (echo y) (by rw [rad_echo]; linarith [(rho_nonneg y).lt_of_ne' hn])
    constructor
    · simp only [extend, ite_eq_right hn]; exact sym_dial _ _ (he.symm.self_of_nhds.pull _)
    · have c := cd_stamp.contDiffAt.comp y ((cd_rho hy).inv hn)
      refine (cd_dial hy (Rank.m.contDiffAt_pull c (he.cd.comp y (cd_echo hy)))).congr_of_eventuallyEq ?_
      exact (continuous_rho.continuousAt.eventually_ne hn).mono fun _ hz => ite_eq_right hz

/-! ## Nondegeneracy of readings -/

namespace Probe

section
open Asymptotics Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma clm_zero {L : V 4 →L[ℝ] E} (h : ∀ i, L (Pi.single i 1) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have : ∑ i, v i • (Pi.single i 1 : V 4) = v := by ext; simp [Pi.single_apply]
  rw [← this]; simp [h]

lemma little {f : V 4 → E} (c : ContDiffAt ℝ 2 f x) (z : jetTwo f x = 0) :
    f =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  have h := (c.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have z0 : f x = 0 := congrArg Prod.fst z
  have z1 : fderiv ℝ f x = 0 := clm_zero fun i => congrArg (fun p => p.2.1 i) z
  have z2 : fderiv ℝ (fderiv ℝ f) x = 0 :=
    clm_zero fun i => clm_zero fun j =>
      (pd_clm_comp (i := i) (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) h).symm.trans
        (congrArg (fun p => p.2.2 i j) z)
  have hl : fderiv ℝ f =o[𝓝 x] fun y => ‖y - x‖ ^ 1 := by
    simpa [z1, z2] using h.hasFDerivAt.isLittleO.norm_right
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (c.eventually (by decide))
  have h' := (convex_ball x ε).isLittleO_pow_succ (mem_ball_self hε)
    (fun _ hy => ((show ContDiffAt ℝ 2 f _ from he hy).differentiableAt
      (by decide)).hasFDerivAt.hasFDerivWithinAt)
    (hl.mono nhdsWithin_le_nhds)
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds x hε)] at h'
  simpa only [z0, sub_zero] using h'

lemma lim_path {f : V 4 → E} (c : ContDiffAt ℝ 2 f x) (z : jetTwo f x = 0)
    {p : ℝ → V 4} (hp : p 0 = x) (dp : DifferentiableAt ℝ p 0) :
    Tendsto (fun t => (t^2)⁻¹ • f (p t)) (𝓝[≠] 0) (𝓝 0) := by
  subst x
  have l : (f ∘ p) =o[𝓝 0] fun t => t^2 :=
    ((little c z).comp_tendsto dp.continuousAt).trans_isBigO
      (by simpa only [sub_zero] using! dp.isBigO_sub.norm_left.pow 2)
  exact l.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds

end

def N (n : S2) := tx 0 n.1

def core (n : S2) := point 0 0 n.1

structure Axis where
  a : ℝ
  b : ℝ
  unit : a^2 + b^2 = 1

def vAxis : Axis := ⟨0, 1, by norm_num⟩
def uAxis : Axis := ⟨1, 0, by norm_num⟩

def path (n : S2) (p : Axis) (t : ℝ) := point (t*p.a) (t*p.b) n.1

lemma start (n : S2) (p : Axis) : path n p 0 = core n := by rw [path, zero_mul, zero_mul]; rfl

lemma dp (n : S2) (p : Axis) : DifferentiableAt ℝ (path n p) 0 :=
  have h : ContDiff ℝ ∞ (path n p) :=
    (contDiff_id.mul contDiff_const).tx
      ((contDiff_const.add (contDiff_id.mul contDiff_const)).smul contDiff_const)
  h.contDiffAt.differentiableAt (by decide)

structure Coord (n : S2) (p : Axis) (t : ℝ) (y : V 4) : Prop where
  rad : 0 < srad y
  dir : unitDir y = n.1
  time : y 0 = t*p.a
  ht : height y = t*p.b

lemma eventually_coord (n : S2) (p : Axis) : ∀ᶠ t in 𝓝 0, Coord n p t (path n p t) := by
  have c : ContinuousAt (fun t => 1 + t*p.b) 0 := by fun_prop
  filter_upwards [c.eventually (lt_mem_nhds (show 0 < 1 + 0*p.b by simp))] with t ht
  have hv : height (path n p t) = t*p.b := height_point ht (rad_incl n)
  refine ⟨?_, unitDir_point ht (rad_incl n), rfl, hv⟩
  unfold height at hv; linarith

lemma core_coord (n : S2) : Coord n vAxis 0 (core n) :=
  start n vAxis ▸ (eventually_coord n vAxis).self_of_nhds

def T (n : S2) (p : Axis) := (4*p.b) • dt + (2*p.a) • N n

def R (n : S2) (p : Axis) := (-(4*p.a)) • dt + (2*p.b) • N n

namespace Coord

variable {n : S2} {p : Axis} {t : ℝ} (c : Coord n p t y)
include c

lemma direction : dirn y = n := Subtype.ext ((dirn_coe c.rad).trans c.dir)

lemma sq : rho y = t^2 := by
  rw [rho_eq, c.time, c.ht, mul_pow, mul_pow, ← mul_add, p.unit, mul_one]

lemma normal : dr y = N n := by rw [N, ← c.dir]; rfl

lemma dot : dr y ⬝ᵥ N n = 1 := by rw [← c.normal]; exact dr_unit c.rad

lemma dn_t : dn y dt = 0 := by
  rw [dn_eq c.rad, dotProduct_comm, dt_dotProduct, dr, tx_zero, zero_smul, sub_zero, dt_eq,
    sp_single_zero, smul_zero]

lemma dn_n : dn y (N n) = 0 := by rw [dn_eq c.rad, c.dot, c.dir, N, sp_tx, one_smul, sub_self, smul_zero]

omit c in
lemma tx_split (s a : ℝ) (n : S2) : tx s (a • n.1) = s • dt + a • N n := by
  rw [N, dt_eq, ← tx_single_zero, ← tx_smul, ← tx_smul, ← tx_add]
  simp

lemma tclock : clockface y *ᵥ dt = t • T n p := by
  have z : dr y ⬝ᵥ dt = 0 := by rw [dotProduct_comm, dt_dotProduct]; rfl
  rw [clockface_on, hands, c.dn_t, smul_zero, add_zero, c.dir, tx_split, T, smul_add, smul_smul, smul_smul]
  simp only [angularForm, radialForm, sub_dotProduct, add_dotProduct, smul_dotProduct, z, dt_dotProduct,
    dt_zero, c.ht, c.time, smul_eq_mul]
  congr 2 <;> ring

lemma nclock : clockface y *ᵥ N n = t • R n p := by
  have z : dt ⬝ᵥ N n = 0 := dt_dotProduct _
  rw [clockface_on, hands, c.dn_n, smul_zero, add_zero, c.dir, tx_split, R, smul_add, smul_smul, smul_smul]
  simp only [angularForm, radialForm, sub_dotProduct, add_dotProduct, smul_dotProduct, z, c.dot,
    c.ht, c.time, smul_eq_mul]
  congr 2 <;> ring

end Coord

lemma rho_core (n : S2) : rho (core n) = 0 := by rw [(core_coord n).sq]; norm_num

lemma core_mem (n : S2) : core n ∈ wickDom := by
  change rho _ < _
  rw [rho_core]; norm_num

lemma decomp (n : S2) (v : V 4) :
    (1/2:ℝ) • (clockface (core n) *ᵥ v) + (v 0) • dt + (N n ⬝ᵥ v) • N n = v := by
  have c := core_coord n
  have t : core n 0 = 0 := by rw [c.time, zero_mul]
  have r : height (core n) = 0 := by rw [c.ht, zero_mul]
  have sr : srad (core n) = 1 := sub_eq_zero.mp r
  have a : angularForm (core n) = 0 := by simp [angularForm, t, r]
  have b : radialForm (core n) = 0 := by simp [radialForm, t, r]
  rw [clockface_on, hands, a, b, zero_dotProduct, mul_zero, zero_smul, zero_add, rho_core, zero_add,
    dn_eq c.rad, sr, inv_one, one_smul, c.normal, c.dir, ← tx_smul, mul_zero, smul_smul]
  rw [show (1/2:ℝ)*2 = 1 by norm_num, one_smul, dt_eq, ← tx_single_zero, ← tx_smul]
  set s := N n ⬝ᵥ v
  rw [N, ← tx_smul, ← tx_add, ← tx_add]
  simp

/-!
Real test for one complex component: split real/imaginary. We see `W`,
the tensor to be recovered (after imaginary pull), under
pullback by the clockface. On normal rays these pullbacks vanish
at the bolt and after division by `t²` they have a common limit,
up to the same `rho`-multiple discrepancy.
-/

structure Test (n : S2) (W : M) (L : M) : Prop where
  sym : W.IsSymm
  z : bil W dt dt = 0
  core_zero : pull W (clockface (core n)) = 0
  limit (p : Axis) :
    Tendsto (fun t => (t^2)⁻¹ • pull W (clockface (path n p t))) (𝓝[≠] 0) (𝓝 L)

namespace Test

variable {n : S2} {W L : M} (q : Test n W L)

def eval (v w : V 4) : M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => bil m v w
    map_add' _ _ := by rw [bil, Matrix.add_mulVec, dotProduct_add]; rfl
    map_smul' _ _ := by rw [bil, Matrix.smul_mulVec, dotProduct_smul]; rfl }

include q

lemma normtest (p : Axis) (w b : V 4)
    (h : ∀ᶠ t in 𝓝 0, clockface (path n p t) *ᵥ w = t • b) :
    bil W (T n p) b = bil L dt w := by
  apply tendsto_nhds_unique (l := 𝓝[≠] (0 : ℝ)) tendsto_const_nhds
  refine (((eval dt w).continuous.tendsto _).comp (q.limit p)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds h,
    eventually_nhdsWithin_of_eventually_nhds (eventually_coord n p)] with t ht e c
  rw [Function.comp_apply, map_smul]
  change _ • bil _ _ _ = _
  rw [bil_pull, c.tclock, e, bil_smul_smul, smul_eq_mul, inv_mul_cancel_left₀]
  exact pow_ne_zero 2 ht

lemma tangent (p : Axis) (w : V 4) :
    bil W (T n p) (clockface (core n) *ᵥ w) = 0 := by
  have c := (cd_clockface (core_mem n)).continuousAt
  have tp : Tendsto (fun t => clockface (path n p t)) (𝓝[≠] 0) (𝓝 (clockface (core n))) :=
    c.tendsto.comp ((start n p ▸ (dp n p).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  have f (m : M) : bil W (T n p) (m *ᵥ w) = eval ((T n p) ᵥ* W) w m :=
    Matrix.dotProduct_mulVec ..
  rw [f, ← zero_mul (eval dt w L)]
  apply tendsto_nhds_unique (((eval _ w).continuous.tendsto _).comp tp)
  have tl : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine (tl.mul (((eval dt w).continuous.tendsto _).comp (q.limit p))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_coord n p)] with t ht c
  simp only [Function.comp_apply, map_smul, ← f]
  change t * (_ • bil _ _ _) = _
  rw [bil_pull, c.tclock, bil_smul_left, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    mul_right_comm t _ t, ← pow_two, mul_inv_cancel₀ (pow_ne_zero 2 ht), one_mul]

omit q in
lemma Tv : T n vAxis = (4:ℝ) • dt := by simp [T, vAxis]

omit q in
lemma Tu : T n uAxis = (2:ℝ) • N n := by simp [T, uAxis]

omit q in
lemma Rv : R n vAxis = (2:ℝ) • N n := by simp [R, vAxis]

omit q in
lemma Ru : R n uAxis = (-4:ℝ) • dt := by simp [R, uAxis]

lemma tt (p : Axis) : bil W (T n p) (T n p) = bil L dt dt :=
  q.normtest p _ _ ((eventually_coord n p).mono fun _ c => c.tclock)

lemma tr (p : Axis) : bil W (T n p) (R n p) = bil L dt (N n) :=
  q.normtest p _ _ ((eventually_coord n p).mono fun _ c => c.nclock)

lemma nn : bil W (N n) (N n) = 0 := by
  have e := (q.tt vAxis).trans (q.tt uAxis).symm
  rw [Tv, Tu, bil_smul_smul, bil_smul_smul, q.z] at e
  linarith

lemma cross : bil W dt (N n) = 0 := by
  have e := (q.tr vAxis).trans (q.tr uAxis).symm
  rw [Tv, Tu, Rv, Ru, bil_smul_left, bil_smul_right, bil_smul_left, bil_smul_right,
    bil_comm q.sym (N n) dt] at e
  linarith

lemma time (w : V 4) : bil W dt w = 0 := by
  have e := q.tangent vAxis w
  rw [Tv, bil_smul_left] at e
  rw [← decomp n w]
  simp only [bil_add_right, bil_smul_right, q.z, q.cross,
    (mul_eq_zero.mp e).resolve_left (by norm_num), mul_zero, add_zero]

lemma rad (w : V 4) : bil W (N n) w = 0 := by
  have e := q.tangent uAxis w
  rw [Tu, bil_smul_left] at e
  rw [← decomp n w]
  simp only [bil_add_right, bil_smul_right, q.nn, bil_comm q.sym (N n) dt, q.cross,
    (mul_eq_zero.mp e).resolve_left (by norm_num), mul_zero, add_zero]

lemma tangent' (v w : V 4) : bil W (clockface (core n) *ᵥ v) w = 0 := by
  rw [bil_comm q.sym, ← decomp n w]
  simp only [bil_add_left, bil_smul_left, q.time, q.rad, ← bil_pull, q.core_zero,
    mul_zero, add_zero]
  rw [bil, Matrix.zero_mulVec, dotProduct_zero, mul_zero]

lemma vanishes : W = 0 := by
  refine bil_ext (fun v w => ?_)
  conv_rhs => rw [bil, Matrix.zero_mulVec, dotProduct_zero]
  rw [← decomp n v]
  simp only [bil_add_left, bil_smul_left, q.time, q.rad, q.tangent', mul_zero, add_zero]

end Test

/-! ## Splitting complex coefficients -/

variable (l : ℂ →L[ℝ] ℝ)

def splitMat : CM₄ →L[ℝ] M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => a.map l
    map_add' _ _ := Matrix.ext fun _ _ => map_add l _ _
    map_smul' _ _ := Matrix.ext fun _ _ => map_smul l _ _ }

lemma split_pull (W : CM₄) (A : M) :
    splitMat l (Rank.m.pull (Rank.m.cast A) W) = pull (splitMat l W) A := by
  ext i j
  rw [Rank.pull_m, pull]
  change l (((Rank.m.cast A)ᵀ * W * Rank.m.cast A) i j) = _
  simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, Matrix.transpose_apply]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [mul_right_comm, mul_right_comm (A _ _)]
  have e := map_smul l ((A c i) * A b j) (W c b)
  rw [Complex.real_smul, Complex.ofReal_mul] at e
  exact e

def phase (m : M) := Rank.m.pull imag (Rank.m.cast m)

lemma zero_bil (m : M) : bil m dt dt = m 0 0 := by rw [dt_eq, bil_single]

lemma split_dial (y : V 4) (m : M) :
    splitMat l (dial y m) = pull (splitMat l (phase m)) (clockface y) := split_pull ..

lemma split_core (n : S2) (m : M) :
    bil (splitMat l (dial (core n) m)) dt dt = 0 := by
  rw [split_dial, bil_pull, (core_coord n).tclock, zero_smul, bil_zero_left]

lemma m00 [ChartTheory] {n : S2} {m : M} (z : moldW (core n) m = 0) : m 0 0 = 0 := by
  have e := congrArg (splitMat Complex.reCLM) z
  rw [moldW, map_add, map_smul, map_zero] at e
  have e' := Matrix.ext_iff.mpr e 0 0
  rw [Matrix.add_apply, ← zero_bil (splitMat _ (dial _ _)), split_core, zero_add, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at e'
  have p : 0 < boltSchw (core n) 0 0 := (boltSchw_pos (core_mem n)).diag_pos
  exact (mul_eq_zero.mp e').resolve_right p.ne'

lemma phase_time {m : M} (z : m 0 0 = 0) :
    bil (splitMat l (phase m)) dt dt = 0 := by
  rw [zero_bil]
  change l (phase m 0 0) = _
  rw [phase, Rank.pull_m, imag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have : Rank.m.cast m 0 0 = 0 := by change ((m 0 0:ℝ) : ℂ) = 0; rw [z, Complex.ofReal_zero]
  rw [this, mul_zero, zero_mul, map_zero]

end Probe

open Probe

/-- The reading condition: the difference is a multiple of squared radius. -/
def Reads (u : Field) (h : Trace d) : Prop :=
  ∀ n : S2, ∃ Z : V 4 → CM₄, ContinuousAt Z (core n) ∧
    u.2 =ᶠ[𝓝 (core n)] fun y => (seed h).2 y + rho y • Z y

variable {h k}

lemma Reads.add (hu : Reads u h) (hv : Reads v k) : Reads (u+v) (h+k) := by
  intro n
  obtain ⟨Z, c, e⟩ := hu n; obtain ⟨W, c', e'⟩ := hv n
  refine ⟨Z+W, c.add c', ?_⟩
  filter_upwards [e, e'] with y hy hy'
  rw [seed_add, Pi.add_apply, smul_add, Prod.snd_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, hy, hy',
    add_add_add_comm]

lemma Reads.smul (hu : Reads u h) (r : ℝ) : Reads (r • u) (r • h) := by
  intro n
  obtain ⟨Z, c, e⟩ := hu n
  refine ⟨r • Z, c.const_smul r, ?_⟩
  filter_upwards [e] with y hy
  rw [seed_smul, Prod.smul_snd, Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hy,
    smul_add, smul_comm r]

lemma read_zero [ChartTheory] (r : Reads u h) (n : S2)
    (c : ContDiffAt ℝ 2 u.2 (core n)) (z : jetTwo u.2 (core n) = 0) :
    h.val n = 0 := by
  obtain ⟨Z, cZ, e⟩ := r n
  let m : M := h.val n
  have z0 : moldW (core n) m = 0 := by
    have a : u.2 (core n) = 0 := congrArg Prod.fst z
    simpa only [seed, (core_coord n).direction, rho_core, zero_smul, add_zero] using
      e.eq_of_nhds.symm.trans a
  have zm := m00 z0
  rw [moldW, zm, zero_smul, add_zero] at z0
  have ray (p : Axis) : Tendsto (fun t => (t^2)⁻¹ • dial (path n p t) m)
      (𝓝[≠] 0) (𝓝 (-Z (core n))) := by
    have tp : Tendsto (path n p) (𝓝[≠] 0) (𝓝 (core n)) :=
      (start n p ▸ (dp n p).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [← zero_sub (Z _)]
    refine ((lim_path c z (start n p) (dp n p)).sub (cZ.tendsto.comp tp)).congr' ?_
    filter_upwards [tp.eventually e, eventually_nhdsWithin_of_eventually_nhds (eventually_coord n p),
      self_mem_nhdsWithin] with t e' ct ht
    simp only [seed, ct.sq, ct.direction] at e'
    change _ = moldW _ m + _ at e'
    rw [Function.comp_apply, e', moldW, zm, zero_smul, add_zero, smul_add,
      inv_smul_smul₀ (pow_ne_zero 2 ht), add_sub_cancel_right]
  have sym : (phase m).IsSymm := (Rank.m.cast_symm m (h.valid.symm n)).pull _
  have test (l : ℂ →L[ℝ] ℝ) : splitMat l (phase m) = 0 := by
    refine Test.vanishes (n := n) (L := splitMat l (-Z (core n)))
      ⟨sym.map l, phase_time _ zm, ?_, fun p => ?_⟩
    · rw [← split_dial, z0, map_zero]
    · simpa only [Function.comp_def, map_smul, split_dial] using
        ((splitMat l).continuous.tendsto _).comp (ray p)
  apply Rank.m.cast_injective
  apply Rank.m.pull_injective imag_ne
  rw [map_zero, Rank.pull_zero]
  exact Matrix.ext fun i j => Complex.ext
    (Matrix.ext_iff.mpr (test Complex.reCLM) i j)
    (Matrix.ext_iff.mpr (test Complex.imCLM) i j)

lemma Reads.seed (h : Trace d) : Reads (seed h) h := by
  intro n
  refine ⟨0, continuousAt_const, Eventually.of_forall fun _ => ?_⟩
  simp

lemma Reads.zero : Reads (0 : Field) (0 : Trace d) := by
  simpa using (Reads.seed (0 : Trace d)).smul 0

abbrev Samples (d : Grid) := Fin d.size → JetTwo CM₄

def samples (d : Grid) (u : Field) : Samples d :=
  fun i => jetTwo u.2 (core ((bolt d).probe i))

lemma reading_bound [ChartTheory] (d : Grid) :
    ∃ C, 0 < C ∧ ∀ {h : Trace d} {u}, BOK .m 0 u → Reads u h →
      ‖h‖ ≤ C * ‖samples d u‖ := by
  let R (s : Samples d) (h : Trace d) := ∃ u, BOK .m 0 u ∧ Reads u h ∧ samples d u = s
  refine Exists.imp (fun C hc => ⟨hc.1, fun {h u} a b => hc.2 ⟨u, a, b, rfl⟩⟩)
    (reading R ?_ ?_ ?_ ?_)
  · exact ⟨0, .zero, .zero, funext fun i => jetTwo_zero⟩
  · rintro _ _ _ _ ⟨u, a, r, rfl⟩ ⟨v, b, s, rfl⟩
    exact ⟨u+v, a.add b, r.add s, funext fun i =>
      jetTwo_add (a.weak.wick_cd _ (core_mem _)) (b.weak.wick_cd _ (core_mem _))⟩
  · rintro c _ _ ⟨u, a, r, rfl⟩
    exact ⟨c • u, a.smul c, r.smul c, funext fun _ => jetTwo_smul c⟩
  · rintro h ⟨u, a, r, e⟩
    exact Slice.sample_inj (funext fun i =>
      read_zero r _ (a.weak.wick_cd _ (core_mem _)) (congrFun e i))

lemma samples_bound (d : Grid) {α R C : ℝ} (hp : 0 ≤ C)
    (b : BBdX α 1 R C u) : ‖samples d u‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_
  let n := (bolt d).probe i
  have m : core n ∈ wickTrim := by change rho _ ≤ _; rw [rho_core]; norm_num
  have h := b.snd.bound _ m
  have red : ∀ z t, wickZ.scaled z t = (t : JetTwo CM₄) := by
    intro z t; simp [Zone.scaled, wickZ, Zone.w, Zone.top, Zone.σ]
  rw [Zone.xQty, red] at h
  exact h

/-! ## Correction equation on jets -/

lemma is_core (hy : rho y = 0) : ∃ n, core n = y := by
  have p := wick_srad (show y ∈ wickDom from by change rho _ < _; rw [hy]; norm_num)
  obtain ⟨a, b⟩ := (rho_zero y).mp hy
  exact ⟨dirn y, by simpa only [core, dirn_coe p, a, b] using point_self y⟩

lemma trace_cast (m : M) (H : Fin 4 → Fin 4 → CM₄) :
    Reduced.tr (Rank.m.cast m) H = Reduced.tr m H :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    IsScalarTower.algebraMap_smul ℂ (m i j) _

section

variable [ChartTheory]

lemma shape (n : S2) (v : V 4) :
    bil (boltSchw (core n)) v v =
      8 * ((dt ⬝ᵥ v)^2 + (N n ⬝ᵥ v)^2) +
      4 * (dn (core n) v ⬝ᵥ dn (core n) v) := by
  have c := core_coord n
  have a : angularForm (core n) = 0 := by simp only [angularForm, c.time, c.ht]; simp
  rw [boltSchw_quad (core_mem n), rho_core, dt_dotProduct, a, c.normal]; norm_num

lemma shape_normal (n : S2) (e : V 4) (he : e = dt ∨ e = N n) :
    quad (boltSchw (core n))⁻¹ e e = 1 / 8 := by
  have pos := boltSchw_pos (core_mem n)
  have sym : (boltSchw (core n)).IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using pos.isHermitian
  have c := core_coord n
  have uu : dt ⬝ᵥ dt = 1 := dt_dotProduct _
  have uv : dt ⬝ᵥ N n = 0 := dt_dotProduct _
  have vu : N n ⬝ᵥ dt = 0 := (dotProduct_comm ..).trans uv
  have vv : N n ⬝ᵥ N n = 1 := (congrArg (· ⬝ᵥ N n) c.normal.symm).trans c.dot
  have unit : e ⬝ᵥ e = 1 := by rcases he with rfl|rfl <;> assumption
  have d0 : dn (core n) e = 0 := by rcases he with rfl|rfl; exact c.dn_t; exact c.dn_n
  let v := (boltSchw (core n))⁻¹ *ᵥ e
  have bv : bil (boltSchw (core n)) e v = 1 := by
    unfold v
    have h : IsUnit (boltSchw (core n)).det := pos.isUnit.map Matrix.detMonoidHom
    rw [bil, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h,
      Matrix.one_mulVec, unit]
  change e ⬝ᵥ v = _
  have d : dn (core n) (e+v) = dn (core n) v := (map_add _ _ _).trans (by rw [← dn, d0, zero_add]; rfl)
  have h := bil_add_self sym e v
  rw [shape, shape, bv, shape, d0, d, dotProduct_add, dotProduct_add, zero_dotProduct] at h
  rcases he with rfl|rfl
  · rw [uu, vu] at h; linarith only [h]
  · rw [uv, vv] at h; linarith only [h]

lemma op_sq (n : S2) (e : V 4) (he : e = dt ∨ e = N n)
    (f : V 4 → ℝ) (c : ContDiffAt ℝ 2 f (core n)) (z : f (core n) = 0)
    (df : ∀ i, pd i f (core n) = e i)
    (v : V 4 → CM₄) (cv : ContDiffAt ℝ 2 v (core n)) :
    L .m (model 0).2 (fun y => f y ^ 2 • v y) (core n) = (1/4:ℝ) • v (core n) := by
  let w : ℝ → ℝ := fun r => r^2
  have dw : deriv w = fun r => 2 * r := by funext r; simp [w]
  have p := Pure.curve c (w := w) (contDiffAt_id.pow 2)
    (by rw [z]; exact zero_pow (by decide)) (by simp [dw, z])
  let mult := (ContinuousLinearMap.lsmul ℝ ℝ (E := CM₄)).flip
  refine ((p.apply (mult.contDiff.contDiffAt.comp _ cv)).operator _).trans ?_
  have det : (boltSchw (core n)).det ≠ 0 :=
    ((boltSchw_pos (core_mem n)).isUnit.map Matrix.detMonoidHom).ne_zero
  have dd : deriv (deriv w) (f (core n)) = 2 := by simp [dw]
  rw [← boltSchw_cast (core_mem n), ← cast_m_inv det, trace_cast]
  simp only [dd, df, map_smul]
  rw [tr_rank_one, shape_normal n e he]
  change (1/8:ℝ) • (2:ℝ) • v (core n) = _
  rw [smul_smul]; norm_num

lemma op_rho (n : S2) (v : V 4 → CM₄) (cv : ContDiffAt ℝ 2 v (core n)) :
    L .m (model 0).2 (fun y => rho y • v y) (core n) = (1/2:ℝ) • v (core n) := by
  have c := core_coord n
  let t (y : V 4) := y 0
  have ct : ContDiffAt ℝ 2 t (core n) := contDiffAt_apply ..
  have ch : ContDiffAt ℝ 2 height (core n) := (cd_height c.rad).of_le le_top
  have t0 : t (core n) = 0 := c.time.trans (zero_mul _)
  have h0 := c.ht.trans (zero_mul _)
  have dt' (i) : pd i t (core n) = dt i := by simp [t, pd_proj, dt_eq, Pi.single_apply, eq_comm]
  have dh (i) : pd i height (core n) = N n i := by
    unfold height; rw [pd_sub_const, pd_srad c.rad, c.normal]
  have eq : (fun y => rho y • v y) =
      (fun y => t y^2 • v y) + (fun y => height y^2 • v y) :=
    funext fun _ => add_smul ..
  rw [eq, L_add,
    op_sq n dt (.inl rfl) _ ct t0 dt' _ cv,
    op_sq n _ (.inr rfl) _ ch h0 dh _ cv, ← add_smul]
  · norm_num
  · exact (ct.pow 2).smul cv
  · exact (ch.pow 2).smul cv

end

section
variable [BLTheory] [ChartTheory] [ReductionTheory]

lemma initial {f : Field} (hf : Stage d f) (h : Trace d) :
    ∃ u, Stage d u ∧ Reads u h ∧ ∀ y, rho y = 0 → (boltOp .m u).2 y = f.2 y := by
  let j := seed h
  have hj := seed_stage h
  let e := f - boltOp .m j
  have he : Stage d e := hf.sub hj.op
  let v := (2:ℝ) • e
  have hv := he.smul (2:ℝ)
  let s := scale id v
  have hs : Stage d s := hv.scale contDiff_id
  refine ⟨j+s, hj.add hs, fun n => ⟨v.2, (hv.ok.wick_cd _ (core_mem n)).continuousAt, .of_forall fun _ => rfl⟩, ?_⟩
  intro y hy
  obtain ⟨n, rfl⟩ := is_core hy
  have m := core_mem n
  change L _ _ ((seed h).2 + s.2) _ = _
  rw [L_add _ (hj.ok.weak.wick_cd _ m) (hs.ok.weak.wick_cd _ m)]
  have o : L .m (model 0).2 s.2 (core n) = (1/2:ℝ) • (2:ℝ) • e.2 (core n) :=
    op_rho n _ (hv.ok.weak.wick_cd _ m)
  rw [o, smul_smul, one_div_mul_cancel (by norm_num), one_smul]
  exact add_sub_cancel _ _

omit [ChartTheory] in
lemma outward {f : Field} (hf : Stage d f) {s : ℝ} (hs : 2 < s) (off : Off 2 s f.1) :
    ∃ u, Stage d u ∧ Reads u (0 : Trace d) ∧ BEq .m 0 u f := by
  obtain ⟨v, a, e, z⟩ := propagate_bolt hs hf.above off
  let u := extend v
  have hu := extend_stage a hs z
  have l := hu.op
  have ec : (seed (0 : Trace d)) = 0 := by simpa using seed_smul (0 : Trace d) 0
  refine ⟨u, hu, fun n => ⟨0, continuousAt_const, ?_⟩, fun _ hx => e hx.1, ?_⟩
  · simp only [ec, Prod.snd_zero, Pi.zero_apply, smul_zero, add_zero]
    exact extend_off hs z (rho_core n)
  · exact l.ok.linked.eq_on hf.ok.linked
      (fun _ hy => (l.ok.wick_cd _ hy).continuousAt.continuousWithinAt)
      (fun _ hy => (hf.ok.wick_cd _ hy).continuousAt.continuousWithinAt)
      (fun _ hx => e hx.1)

end
end Bolt
end

/-! # Approximate solution realizing a reading -/

section

open Chart Engine Kerr
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma compact_lip {s : Set E} (hs : IsCompact s) {f : E → F}
    (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x) : ∃ C, LipschitzOnWith C f s := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs ?_
  intro x hx
  obtain ⟨C, t, nt, l⟩ := (h x hx).exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds nt, l⟩

namespace Bolt

/-! ## Cutting off a force -/

def brush (x : ℝ) := Real.smoothTransition (2 - 2 * x^2)

lemma cd_brush : ContDiff ℝ ∞ brush :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

def dab (t x : ℝ) := brush (x / t^4)

lemma cd_dab (t : ℝ) : ContDiff ℝ ∞ (dab t) :=
  cd_brush.comp (contDiff_id.div_const _)

variable {t x α : ℝ}

lemma brush_zero (h : 1 ≤ |x|) : brush x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])

lemma brush_lip : ∃ C, LipschitzWith C brush :=
  cd_brush.lipschitzWith_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1)) (fun _ hx =>
      abs_le.mp (le_of_not_ge (fun h => hx (brush_zero h)))))
    (by decide)

lemma dab_norm (t x : ℝ) : ‖dab t x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ dab t x from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma dab_zero (ht : 0 < t) (hx : t^4 ≤ x) : dab t x = 0 :=
  brush_zero (((one_le_div (pow_pos ht 4)).mpr hx).trans (le_abs_self _))

lemma dab_one (ht : 0 < t) (p : 0 ≤ x) (hx : x ≤ t^4 / 2) : dab t x = 1 :=
  have h0 := div_nonneg p (pow_pos ht 4).le
  have h1 : x/t^4 ≤ 1/2 := (div_le_iff₀ (pow_pos ht 4)).mpr (by linarith)
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma interpolate (ha : Goodα α) {D s z : ℝ} (hD : 0 ≤ D)
    (ht : 0 < t) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (sup : z ≤ D*t^2) (lip : z ≤ D*s/t^4) :
    z ≤ D*t*s^α := by
  let r := s ^ ((6:ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg hs _
  have e : r^6 = s := by
    simpa [r] using Real.rpow_inv_natCast_pow hs (n := 6) (by decide)
  have h : r ≤ s^α :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp hs hs'
      (ha.2.trans (by norm_num)) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mul_nonneg hD ht.le))
  rcases le_total r t with l|l
  · refine lip.trans ((div_le_iff₀ (pow_pos ht 4)).mpr ?_)
    calc
      D*s = D*r*r^5 := by rw [← e]; ring
      _ ≤ D*r*t^5 := by gcongr
      _ = _ := by ring
  · rw [sq, ← mul_assoc] at sup
    exact sup.trans (by gcongr)

open Probe

lemma near_core {y : V 4} (hy : y ∈ wickTrim) (h : rho y ≤ t^4) :
    dist y (core (dirn y)) ≤ t^2 := by
  have p := wick_srad (wickTrim_sub hy)
  have s : |y 0| ≤ t^2 ∧ |height y| ≤ t^2 := by
    rw [rho_eq, show t^4=(t^2)^2 by ring] at h
    exact ⟨le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (sq_nonneg _),
      le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (sq_nonneg _)⟩
  rw [dist_eq_norm, core, dirn_coe p]
  conv_lhs => arg 1; arg 1; rw [← point_self y]
  rw [point, point, ← tx_sub, norm_tx, sub_zero, add_zero, ← sub_smul, add_sub_cancel_left, norm_smul]
  refine max_le s.1 (le_trans ?_ s.2)
  simpa only [rad_unitDir p, mul_one, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left (norm_le_rad (unitDir y)) (norm_nonneg (height y))

lemma compact_trim : IsCompact wickTrim := compact_rho _

lemma dab_dist : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t →
    ∀ x ∈ wickTrim, ∀ y ∈ wickTrim, dist (dab t (rho x)) (dab t (rho y)) ≤ D * dist x y / t^4 := by
  obtain ⟨A, a⟩ := brush_lip
  obtain ⟨B, b⟩ := compact_lip compact_trim
    (fun _ hy => (cd_rho (wickTrim_sub hy)).of_le (by decide))
  refine ⟨A * (B:ℝ), by positivity, fun t ht x hx y hy => (a.dist_le_mul _ _).trans ?_⟩
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (pow_pos ht 4), ← Real.dist_eq,
    ← mul_div_assoc, mul_assoc (A:ℝ) B]
  gcongr; exact b.dist_le_mul _ hx _ hy

lemma dist_scale (a b : ℝ) (x y : E) :
    dist (a • x) (b • y) ≤ ‖a‖ * dist x y + dist a b * ‖y‖ :=
  calc
    _ ≤ dist (a • x) (a • y) + dist (a • y) (b • y) := dist_triangle ..
    _ = _ := by
      simp only [dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul]

lemma wick_red {f : V 4 → E} {C : ℝ} (s : ∀ x ∈ wickTrim, ‖f x‖ ≤ C)
    (h : ∀ x ∈ wickTrim, ∀ y ∈ wickTrim, dist x y ≤ 1 → dist (f x) (f y) ≤ C * dist x y ^ α) :
    wickZ.BdY α C f := by
  have e : ∀ x y, wickZ.yQty f x y = f y := by simp [Zone.yQty, Zone.top, Zone.w, Zone.σ, wickZ]
  refine ⟨fun x hx => by rw [e]; exact s x hx, fun x hx y hy l => ?_⟩
  rw [e, e, ← dist_eq_norm, show wickZ.l x = 1 from rfl, div_one]
  exact h y hy x hx (l.trans (show (1:ℝ)/64 ≤ 1 by norm_num))

lemma wick_small {f : V 4 → E} (ha : Goodα α)
    (c : ∀ x ∈ wickTrim, ContDiffAt ℝ 1 f x) (z : ∀ n, f (core n) = 0) :
    ∃ D, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      wickZ.BdY α (D*t) (fun x => dab t (rho x) • f x) := by
  obtain ⟨L, l⟩ := compact_lip compact_trim c
  obtain ⟨A, a⟩ := compact_trim.exists_bound_of_continuousOn (fun x hx =>
    (c x hx).continuousAt.continuousWithinAt)
  obtain ⟨B, pB, b⟩ := dab_dist
  let D := 2*(L:ℝ) + B*|A|
  have pL := L.coe_nonneg
  have pD : 0 ≤ D := by unfold D; positivity
  have g2 : 2*(L:ℝ) ≤ D := le_add_of_nonneg_right (by positivity)
  have g1 : (L:ℝ) + B*|A| ≤ D := by unfold D; linarith
  refine ⟨D, pD, ?_⟩
  intro t p h
  let g x := dab t (rho x) • f x
  have s x (hx : x ∈ wickTrim) : ‖g x‖ ≤ L*t^2 := by
    dsimp only [g]
    rcases le_total (t^4) (rho x) with e|e
    · rw [dab_zero p e, zero_smul, norm_zero]; positivity
    · have m : core (dirn x) ∈ wickTrim := by change rho _ ≤ _; rw [rho_core]; norm_num
      have r := l.dist_le_mul _ hx _ m
      rw [z, dist_zero_right] at r
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (dab_norm ..)).trans
        (r.trans (mul_le_mul_of_nonneg_left (near_core hx e) pL))
  refine wick_red (fun x hx => (s x hx).trans (mul_le_mul (by linarith)
    (by nlinarith only [p, h]) (sq_nonneg _) pD)) ?_
  intro x hx y hy hxy
  change dist (g x) (g y) ≤ _
  refine interpolate ha pD p dist_nonneg hxy ?_ ?_
  · calc
      _ ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm ..
      _ ≤ L*t^2 + L*t^2 := add_le_add (s x hx) (s y hy)
      _ ≤ _ := by rwa [← two_mul, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos p 2)]
  · have i : L * dist x y ≤ L * dist x y / t^4 :=
      le_div_self (by positivity) (pow_pos p _) (pow_le_one₀ p.le h)
    refine (dist_scale ..).trans ?_
    calc
      _ ≤ 1 * (L * dist x y / t^4) + (B * dist x y / t^4) * |A| := by
        gcongr
        · exact dab_norm ..
        · exact (l.dist_le_mul _ hx _ hy).trans i
        · exact b _ p _ hx _ hy
        · exact (a _ hy).trans (le_abs_self _)
      _ = ((L:ℝ) + B*|A|) * dist x y / t^4 := by ring
      _ ≤ _ := by gcongr

variable {d : Grid} {f : Field} {ε : ℝ}

/-- Cut away a force near the bolt, paying an arbitrarily small error
if it vanishes at the bolt. -/
lemma cutoff (ha : Goodα α) (hf : Stage d f) (z : ∀ y, rho y = 0 → f.2 y = 0)
    (p : 0 < ε) :
    ∃ r : Field, Stage d r ∧ BBdY α 1 0 ε r ∧ ∃ s, 2 < s ∧ Off 2 s (f-r).1 := by
  obtain ⟨D, _, hD⟩ := wick_small ha
    (fun _ hx => (hf.ok.wick_cd _ (wickTrim_sub hx)).of_le (by decide))
    (fun _ => z _ (rho_core _))
  have h : ∀ᶠ t : ℝ in 𝓝 0, D*t ≤ ε ∧ t^4 ≤ 0.1 ∧ t ≤ 1 :=
    ((continuousAt_const.mul continuousAt_id).eventually (ge_mem_nhds (show D*0<ε by simpa))).and
      (((continuousAt_id.pow 4).eventually (ge_mem_nhds (by norm_num))).and (ge_mem_nhds zero_lt_one))
  obtain ⟨t, pt, b, c, l⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let r := scale (dab t) f
  refine ⟨r, hf.scale (cd_dab t), ⟨?_, (hD t pt l).mono b⟩, 2+t^4/2, ?_, ?_⟩
  · refine (Zone.BdY.zero (Z := boltZ 1 0)).mono p.le |>.congr ?_
    intro x hx
    have m : 2.1 ≤ srad x := hx.1
    change 0 = dab t (srad x - 2) • f.1 x
    rw [dab_zero pt (by linarith), zero_smul]
  · exact lt_add_of_pos_right _ (by positivity)
  · rintro x ⟨p', z'⟩
    change f.1 x - dab t (srad x - 2) • f.1 x = 0
    rw [dab_one pt (by linarith) (by linarith), one_smul, sub_self]

/-! ## Approximate shooting -/

variable {u : Field} {R : ℝ}

/-- Form in which we need the global estimate at truncation `R`. -/
def Estimate (α R M : ℝ) : Prop :=
  ∀ {f u : Field} {C : ℝ}, 0 ≤ C → BOK .m 0 f → BOK .m 0 u →
    Engine.BEq .m 0 u f → Outer R u.1 → BBdY α 1 0 C f → BBdX α 1 (R/2) (M*C) u

lemma outer (p : 2 < R) (hu : BOK .m 0 u) (z : slice u.1 R = 0) :
    Outer R u.1 := by
  rintro _ x rfl
  rw [← slice_dirn (hu.both x ⟨p, .inl rfl⟩).time, z]; rfl

def Relation (α R : ℝ) (f : Field) (x : ℝ × Trace d) (y : Trace d) (δ : ℝ) : Prop :=
  ∃ u r, BOK .m 0 u ∧ Reads u x.2 ∧ BOK .m 0 r ∧ BBdY α 1 0 δ r ∧
    Engine.BEq .m 0 u (x.1 • f - r) ∧ slice u.1 R = y.val

namespace Relation

variable {x x' : ℝ × Trace d} {y y' : Trace d} {δ δ' : ℝ}

lemma add (h : Relation α R f x y δ) (k : Relation α R f x' y' δ') :
    Relation α R f (x+x') (y+y') (δ+δ') := by
  obtain ⟨u, r, a, j, g, b, e, s⟩ := h
  obtain ⟨u', r', a', j', g', b', e', s'⟩ := k
  refine ⟨_, _, a.add a', j.add j', g.add g', b.add b', ?_, ?_⟩
  · rw [Prod.fst_add, add_smul, add_sub_add_comm]
    exact e.add e' a.weak a'.weak
  · exact congrArg₂ (· + ·) s s'

lemma smul (c : ℝ) (h : Relation α R f x y δ) :
    Relation α R f (c • x) (c • y) (|c| * δ) := by
  obtain ⟨u, r, a, j, g, b, e, s⟩ := h
  refine ⟨_, _, a.smul c, j.smul c, g.smul c, b.smul c, ?_, ?_⟩
  · rw [Prod.smul_fst, smul_eq_mul, mul_smul, ← smul_sub]
    exact e.smul c
  · exact congrArg (c • ·) s

lemma total [BLTheory] [ReductionTheory] [ChartTheory]
    (ha : Goodα α) (p : 2 < R) (hf : Stage d f) (x : ℝ × Trace d) (ε : ℝ) (pε : 0 < ε) :
    ∃ y, Relation α R f x y ε := by
  obtain ⟨j, hj, rj, cj⟩ := initial (hf.smul x.1) x.2
  have ed := (hf.smul x.1).sub hj.op
  obtain ⟨r, hr, b, s, ps, o⟩ := cutoff ha ed
    (fun y hy => sub_eq_zero.mpr (cj y hy).symm) pε
  obtain ⟨v, hv, rv, e⟩ := outward (ed.sub hr) ps o
  have a := hj.add hv
  have t := slice_ok (positive p) (fun y hy => a.above y (hy.symm ▸ p))
  refine ⟨.mk t, j+v, r, a.ok, by simpa only [add_zero] using rj.add rv, hr.ok, b, ?_, rfl⟩
  have ej : Engine.BEq .m 0 j (boltOp .m j) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have q := ej.add e hj.ok.weak hv.ok.weak
  rwa [← add_sub_assoc, add_sub_cancel] at q

lemma ker [ChartTheory] {D M : ℝ} (pd : 0 ≤ D) (pm : 0 < M) (est : Estimate α R M)
    (p : 2 < R) (hf : Stage d f) (bf : BBdY α 1 0 D f) :
    ∃ C, 0 < C ∧ ∀ {z : ℝ} {h : Trace d} {c : ℝ}, 0 ≤ c → Relation α R f (z, h) 0 c →
      ‖h‖ ≤ C * (|z| + c) := by
  obtain ⟨A, pa, read⟩ := reading_bound d
  refine ⟨A * M * (D+1), by positivity, ?_⟩
  rintro z h c pc ⟨u, r, a, j, g, b, e, s⟩
  have b' := (bf.smul z).sub b
  have pos : 0 ≤ |z| * D + c := by positivity
  have bx := est pos ((hf.ok.smul z).sub g) a e (outer p a s) b'
  refine (read a j).trans ((mul_le_mul_of_nonneg_left
    (samples_bound d (mul_nonneg pm.le pos) bx) pa.le).trans ?_)
  rw [mul_assoc (A*M), ← mul_assoc A]
  gcongr
  nlinarith only [pd, pc, abs_nonneg z]

end Relation

lemma truncated [BLTheory] [ReductionTheory] [ChartTheory]
    (ha : Goodα α) {D M : ℝ} (pd : 0 ≤ D) (pm : 0 < M)
    (p : 2 < R) (est : Estimate α R M)
    (hf : Stage d f) (bf : BBdY α 1 0 D f) (pε : 0 < ε) :
    ∃ u r, BOK .m 0 u ∧ BOK .m 0 r ∧ BBdY α 1 0 ε r ∧
      Engine.BEq .m 0 u (f-r) ∧ BBdX α 1 (R/2) (M*(D+ε)) u := by
  obtain ⟨_, _, _, le, u, r, a, _, g, b, e, s⟩ := shoot_approx (Relation α R f) Relation.add
    (fun c => Relation.smul c) (Relation.total ha p hf) (Relation.ker pd pm est p hf bf) ε pε
  simp only [one_smul] at e
  exact ⟨u, r, a, g, b.mono le, e, est (by positivity) (hf.ok.sub g) a e (outer p a s)
    (bf.sub (b.mono le))⟩

end Bolt
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot
