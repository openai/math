module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Grid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Pipe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerLayer
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite angular cell

Collocate V.C6 (linear response) on the angular grids and connect to
the radial solver. This file isolates the lower-order terms (including
the gas source and moment) as coefficient data. Later, verification
with actual spacetime fields only has to check the equations at live
momenta, and the *picked* Einstein residual. Once the residual is
known to vanish we will have more equations, at every frame (handy
for layer estimates).

Here also we obtain the layer estimates from full frame balance,
using the indicial calculation of the previous files for the metric
and the two gas speeds leading into the horizon (final result:
`Approach.gauge`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open scoped PipeFast

open Ray

/-- Metric grid values and slopes, grouped according to speed of
the next radial derivative. -/
abbrev Uv (m) := Mv m × Rv m
abbrev Tv (m) := Uv m × Sv m

/- Shortcut instances on particularly frequent concrete spaces.
Like `PipeFast`, intended only in the linear solver files. -/

namespace RowFast
variable (m : ℕ)
local macro "fast " E:term : command => `(
  @[reducible] scoped instance (priority := 1200) : NormedAddCommGroup $E := inferInstance
  @[reducible] scoped instance (priority := 1200) : NormedSpace ℝ $E := inferInstance
  scoped instance (priority := 1200) : FiniteDimensional ℝ $E := inferInstance)

fast (Mv m)
fast (Tv m)
fast (Fv m)
fast (M)
fast (Duo M)

end RowFast
open scoped RowFast

/-- The additional coefficients in one cell. They may depend on mode
frequency. -/
structure Cell (m : ℕ) extends Model where
  localK : ℝ → SO → Mv m →L[ℝ] Duo M
  kernel : ℝ × ℝ → SO → Fv m →L[ℝ] Duo M
  stim : ℝ × ℝ → Mv m × Mv m →L[ℝ] Fv m
  adv : ℝ × ℝ → Fv m →L[ℝ] Fv m

namespace Cell

variable {m : ℕ}

section Packing

open ContinuousLinearMap (fst snd)

def val : Tv m →L[ℝ] Mv m := (fst ..).comp (fst ..)

def slope : Tv m →L[ℝ] Mv m := ((snd ..).comp (fst ..)).prod (snd ..)

def both : Tv m →L[ℝ] Mv m × Mv m := val.prod slope

def put (v b : Mv m) : Tv m := ((v, b.1), b.2)

lemma put_both (v : Tv m) : put (val v) (slope v) = v := rfl

lemma val_put (v b : Mv m) : val (put v b) = v := rfl
lemma slope_put (v b : Mv m) : slope (put v b) = b := rfl

lemma put_add (v v' b b' : Mv m) :
    put (v+v') (b+b') = put v b + put v' b' := rfl

lemma put_smul (v b : Mv m) (c : ℝ) :
    put (c • v) (c • b) = c • put v b := rfl

lemma norm_put (v b : Mv m) : ‖put v b‖ = max ‖v‖ ‖b‖ := max_assoc ..

lemma norm_val (v : Tv m) : ‖val v‖ ≤ ‖v‖ := (norm_fst_le _).trans (norm_fst_le v)

lemma norm_slope (v : Tv m) : ‖slope v‖ ≤ ‖v‖ :=
  max_le ((norm_snd_le _).trans (norm_fst_le v)) (norm_snd_le v)

lemma val_diag (q) (v : Tv m) : val (Pipe.diag q v) = val v := rfl

lemma slope_diag (q) (v : Tv m) : slope (Pipe.diag q v) = Pipe.diag q (slope v) := rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma cd_put {k} {u v : P → Mv m} {p : P}
    (hu : ContDiffAt ℝ k u p) (hv : ContDiffAt ℝ k v p) :
    ContDiffAt ℝ k (fun p => put (u p) (v p)) p :=
  (hu.prodMk hv.fst).prodMk hv.snd

end Packing

/-! ### Building the pipe -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ∞ω}
  {n : ℕ}

section

variable (C : Cell m)

/-- Local residual from value and slope. -/
def effective (w y : ℝ) (g : SO) : Tv m →L[ℝ] Duo M :=
  (C.localK y g).comp val - (C.low w y g).comp both

lemma effective_apply (w y g v) :
    C.effective w y g v = C.localK y g (val v) - C.low w y g (val v, slope v) := rfl

@[no_expose] def gather {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] Mv m) (K : SO → E →L[ℝ] Duo M) :
    E →L[ℝ] Tv m :=
  clm (fun v => put (L v) (pick m (fun g => K g v))) {
    map_add := by
      intro v v'
      simp_rw [map_add]
      rw [← put_add, ← map_add (pick m)]; rfl
    map_smul := by
      intro c v
      simp_rw [map_smul]
      rw [← put_smul, ← map_smul (pick m)]; rfl
  }

def pipe (w : ℝ) : Pipe (Uv m) (Sv m) (Fv m) where
  q := C.q
  L y := gather slope (C.effective w y)
  K x := gather 0 (C.kernel x)
  H x := (C.stim x).comp both
  B := C.adv

def impulse (m : ℕ) (W : SO → Duo M) : Tv m := put 0 (pick m W)

lemma impulse_zero : impulse m 0 = 0 := by rw [impulse, map_zero]; rfl

lemma impulse_eq_zero {W : SO → Duo M} (h : ∀ g, W g = 0) :
    impulse m W = 0 := (show W = 0 from funext h) ▸ impulse_zero

lemma norm_impulse {W : SO → Duo M} {r} (h : ∀ g i, ‖W g i‖ ≤ r) :
    ‖impulse m W‖ ≤ max ‖regrow‖ ‖tf‖ * r := by
  rw [impulse, norm_put, norm_zero, max_eq_right (norm_nonneg _)]
  exact pick_norm h

lemma cd_impulse {W : P → SO → Duo M} {p}
    (h : ∀ g, ContDiffAt ℝ k (fun x => W x g) p) :
    ContDiffAt ℝ k (fun x => impulse m (W x)) p :=
  cd_put contDiffAt_const (cd_pick h)

lemma pipe_L (w y v) : (C.pipe w).L y v =
    put (slope v) (pick m (fun g => C.effective w y g v)) := by rfl

lemma pipe_K (w x v) : (C.pipe w).K x v =
    impulse m (fun g => C.kernel x g v) := by rfl

lemma pipe_K_zero {x} (h : ∀ g, C.kernel x g = 0) (w) : (C.pipe w).K x = 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [pipe_K, impulse_eq_zero]
    · rfl
    · simp [h]

end

/-- Coefficient regularity at a radial point, in a parameter family. -/
structure Family (k : ℕ∞ω) (C : P → Cell m) (p : P) (y : ℝ) : Prop where
  model : Model.Family (k+1+1) (fun p => (C p).toModel) p y
  localK : ∀ g, FrameAt k (fun x => (C x.1).localK x.2) (p, y) g
  kernel : ∀ z g, FrameAt k (fun x => (C x.1).kernel x.2) (p, y, z) g
  stim : ∀ z, ContDiffAt ℝ k (fun x => (C x.1).stim x.2) (p, y, z)
  adv : ∀ z, ContDiffAt ℝ k (fun x => (C x.1).adv x.2) (p, y, z)

structure Good (k : ℕ∞ω) (C : Cell m) (y : ℝ) : Prop where
  model : Model.Good (k+1+1) C.toModel y
  localK : ∀ g, FrameAt k C.localK y g
  kernel : ∀ z g, FrameAt k C.kernel (y, z) g
  stim : ∀ z, ContDiffAt ℝ k C.stim (y, z)
  adv : ∀ z, ContDiffAt ℝ k C.adv (y, z)

namespace Family

variable {C : P → Cell m} {p : P} {y : ℝ}

lemma good (d : Family k C p y) : Good k (C p) y :=
  ⟨d.model.good,
    fun g => cda (x := (y, g.1)) (show ContDiffAt .. from d.localK g)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd) rfl,
    fun z g => cda (x := ((y, z), g.1)) (show ContDiffAt .. from d.kernel z g)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd) rfl,
    fun z => (d.stim z).comp (y, z) (contDiffAt_const.prodMk contDiffAt_id),
    fun z => (d.adv z).comp (y, z) (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma low (d : Family k C p y) (w g) :
    ContDiffAt ℝ k (fun x => (C x.1).low (m := m) w x.2 g) (p, y) :=
  (d.model.comp (f := Prod.fst) (x := (p, y)) contDiffAt_fst).cd_low
    (g := fun _ => g) (y := Prod.snd) w contDiffAt_snd contDiffAt_const

lemma effective (d : Family k C p y) (w g) :
    ContDiffAt ℝ k (fun x => (C x.1).effective w x.2 g) (p, y) :=
  ((d.localK g).left.clm_comp contDiffAt_const).sub
    ((d.low w g).clm_comp contDiffAt_const)

lemma pipe_L (d : Family k C p y) (w) :
    ContDiffAt ℝ k (fun x => ((C x.1).pipe w).L x.2) (p, y) := by
  refine cd_clm fun v => ?_
  simp_rw [Cell.pipe_L]
  exact cd_put contDiffAt_const
    (cd_pick fun g => (d.effective w g).clm_apply contDiffAt_const)

lemma pipe_K (d : Family k C p y) (w z) :
    ContDiffAt ℝ k (fun x => ((C x.1).pipe w).K x.2) (p, y, z) := by
  refine cd_clm fun v => ?_
  simp_rw [Cell.pipe_K]
  exact cd_impulse fun g => (d.kernel z g).left.clm_apply contDiffAt_const

lemma pipe_cd {C : ℝ → Cell m} {p} (d : Family n C p y) (w) :
    Pipe.Cd n (fun p => (C p).pipe w) p y :=
  ⟨d.model.q.of_le (le_self_add.trans le_self_add), d.pipe_L w, d.pipe_K w,
    fun z => (d.stim z).clm_comp contDiffAt_const, d.adv⟩

end Family

variable {C : Cell m} {w y : ℝ}

lemma Good.const (d : Good k C y) (p : P) : Family k (fun _ => C) p y :=
  ⟨d.model.const p,
    fun g => cda (x := ((p, y), g.1)) (show ContDiffAt .. from d.localK g)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd) rfl,
    fun z g => cda (x := ((p, y, z), g.1)) (show ContDiffAt .. from d.kernel z g)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd) rfl,
    fun z => (d.stim z).comp (p, y, z) contDiffAt_snd,
    fun z => (d.adv z).comp (p, y, z) contDiffAt_snd⟩

lemma Good.regular (d : Good n C y) (w) : Pipe.Regular n (C.pipe w) y :=
  ((d.const 0).pipe_cd w).regular

lemma Good.of_le (d : Good k C y) {j} (hj : j ≤ k) : Good j C y :=
  ⟨d.model.of_le (by gcongr),
    fun g => (d.localK g).of_le hj, fun z g => (d.kernel z g).of_le hj,
    fun z => (d.stim z).of_le hj, fun z => (d.adv z).of_le hj⟩

lemma Good.base1 (d : Good k C y) : Model.Good 1 C.toModel y :=
  d.model.of_le le_add_self

/-! ### Crossing eligibility -/

structure AtRoot (n : ℕ) (C : Cell m) (w y : ℝ) : Prop where
  q : C.q y = 0
  κ : |deriv C.q y| < 1 / (1000 * (n + 1 : ℝ))
  stim : C.stim (y, 0) = 0
  adv : ∀ v, C.adv (y, 0) v = (1 - 2 * deriv C.q y) • v + w • J v

lemma AtRoot.indicial (r : AtRoot n C w y) (d : Good k C y) :
    Pipe.Indicial n (C.pipe w) y w JL JL := by
  refine ⟨r.κ, J_sq, norm_J_le, J_sq, norm_J_le, fun v => ?_, ?_, r.adv⟩
  · have h (g i) : tf (C.effective w y g (0, v) i) =
        (SG m).dval g ((1-deriv C.q y) • v + w • J v) i := by
      rw [effective_apply, show val (m := m) (0, v) = 0 from rfl,
        show slope (m := m) (0, v) = (0, v) from rfl, map_zero, zero_sub,
        Pi.neg_apply, map_neg, d.base1.sing r.q,
        show deriv C.q y - 1 = -(1 - deriv C.q y) from (neg_sub ..).symm,
        neg_smul, neg_smul, ← neg_add, map_neg, Pi.neg_apply, neg_neg]
    rw [pipe_L, put, pick_snd]
    simp_rw [h]
    exact (SG m).scan_dval _
  · change (C.stim (y, 0)).comp _ = _
    rw [r.stim]; rfl

/-! ### Radiation and moments -/

def radiation (C : Cell m) (y : ℝ) (a : Mv m) (f : ℝ × ℝ → Fv m) (g : SO) : Duo M :=
  C.localK y g a + moment (C.q y) (fun z => C.kernel (y, z) g (f (y, z)))

lemma moment_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace P] [CompleteSpace E] {q} {f : ℝ → P}
    (hf : ContinuousOn f {z | Live q z}) (L : P →L[ℝ] E) :
    L (moment q f) = moment q (fun z => L (f z)) := by
  rw [Ray.moment, Ray.moment,
    ← L.integral_comp_comm (polar_integrable hf).integrableOn]
  congr 1
  funext z
  have hi (w) : L ({z | Live q z}.indicator f w) =
      {z | Live q z}.indicator (fun z => L (f z)) w := by
    by_cases hw : Live q w <;> simp [indicator, hw]
  simp only [polar, map_smul, map_add, hi]

lemma moment_zero (q) : moment q (fun _ => (0 : P)) = 0 := by
  simp [Ray.moment, polar]

def GasCt (C : Cell m) (y : ℝ) (f : ℝ × ℝ → Fv m) : Prop :=
  ContinuousOn (fun z => f (y, z)) {z | Live (C.q y) z}

variable {f : ℝ × ℝ → Fv m}

lemma gasCt (hf : ∀ z, Live (C.q y) z → ContinuousAt f (y, z)) :
    GasCt C y f :=
  fun z hz => ((hf z hz).comp (f := fun z => (y, z))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma GasCt.kernel (hf : GasCt C y f) (d : Good k C y) (g) :
    ContinuousOn (fun z => C.kernel (y, z) g (f (y, z))) {z | Live (C.q y) z} :=
  ContinuousOn.clm_apply (fun z _ => ((d.kernel z g).left.comp z
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt) hf

lemma GasCt.pipe (hf : GasCt C y f) (d : Good k C y) (w) :
    ContinuousOn (fun z => (C.pipe w).K (y, z) (f (y, z))) {z | Live (C.q y) z} := by
  have d' : Good (0 : ℕ) C y := d.of_le (by simp)
  exact ContinuousOn.clm_apply (fun z _ => (((d'.regular w).K z).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt) hf

lemma radiation_apply (hf : GasCt C y f) (d : Good k C y) (a g i) :
    C.radiation y a f g i = C.localK y g a i +
      moment (C.q y) (fun z => C.kernel (y, z) g (f (y, z)) i) := by
  rw [radiation, Pi.add_apply]
  exact congrArg _ (moment_clm (hf.kernel d g)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => M) i))

lemma pipe_moment (hf : GasCt C y f) (d : Good k C y) (w) :
    moment (C.q y) (fun z => (C.pipe w).K (y, z) (f (y, z))) =
      impulse m (fun g => moment (C.q y) (fun z => C.kernel (y, z) g (f (y, z)))) := by
  rw [impulse, ← put_both (moment _ _)]
  congr 1
  · rw [moment_clm (hf.pipe d w)]
    simp only [pipe_K, impulse, val_put, moment_zero]
  · apply pick_ext
    intro L l g i test
    let v := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => M) i
    rw [test]
    change (L.comp slope) (moment _ _) = (l.comp v) (moment _ _)
    rw [moment_clm (hf.pipe d w), moment_clm (hf.kernel d g)]
    apply moment_congr
    intro z _
    simp only [ContinuousLinearMap.comp_apply, pipe_K, impulse, slope_put, test]
    rfl

/-! ### Running equations and full balance -/

def Run (n : ℕ) (C : Cell m) (w : ℝ) (W : ℝ → SO → Duo M)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) : Prop :=
  Pipe.At n (C.pipe w) (fun y => impulse m (W y)) 0 t f y

def value (t : ℝ → Tv m) (y) := val (t y)
def velocity (t : ℝ → Tv m) (y) := slope (t y)
def acceleration (t : ℝ → Tv m) := deriv (velocity t)

def net (C : Cell m) (w y : ℝ) (W : SO → Duo M) (v : Tv m)
    (f : ℝ × ℝ → Fv m) (g : SO) : Duo M :=
  W g + C.radiation y (val v) f g - C.low w y g (val v, slope v)

/-- Stronger than the picked rows: holds everywhere in frame space.
Will follow once we know our assembled spacetime solution solves
the actual equations. -/
structure Balance (C : Cell m) (w : ℝ) (W : ℝ → SO → Duo M)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) : Prop where
  regular : ∀ g i, regrow (C.net w y (W y) (t y) f g i) =
    (RG m).dval g (acceleration t y).1 i
  singular : ∀ g i, tf (C.net w y (W y) (t y) f g i) =
    C.q y • (SG m).dval g (acceleration t y).2 i

structure GasAt (C : Cell m) (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) : Prop where
  diff : ∀ z, Live (C.q y) z → DifferentiableAt ℝ f (y, z)
  eq : ∀ z, Live (C.q y) z → sweep C.q f y z =
    C.stim (y, z) (value t y, velocity t y) + C.adv (y, z) (f (y, z))

variable {t : ℝ → Tv m} {W : ℝ → SO → Duo M}

lemma GasAt.ct (g : GasAt C t f y) : GasCt C y f :=
  gasCt fun z hz => (g.diff z hz).continuousAt

namespace Run

variable (r : Run n C w W t f y)
include r

lemma unpack : Pipe.At n (C.pipe w) (fun y => impulse m (W y)) 0 t f y := r

lemma cd : ContDiffAt ℝ n t y := r.unpack.cd_t

lemma cd_gas (z) (hz : Live (C.q y) z) : ContDiffAt ℝ n f (y, z) :=
  r.unpack.cd_f z hz

lemma gas (hn : 0 < n) : GasAt C t f y := by
  refine ⟨fun z hz => (r.cd_gas z hz).differentiableAt (Nat.cast_ne_zero.mpr hn.ne'),
    fun z hz => ?_⟩
  exact (r.unpack.gas z hz).trans (add_zero _)

lemma cd_value : ContDiffAt ℝ n (value t) y := contDiffAt_const.clm_apply r.cd

lemma cd_velocity : ContDiffAt ℝ n (velocity t) y := contDiffAt_const.clm_apply r.cd

lemma eq (d : Good k C y) :
    Pipe.diag (C.q y) (deriv t y) =
      put (velocity t y) (pick m (C.net w y (W y) (t y) f)) := by
  have hf : GasCt C y f := gasCt fun z hz => (r.cd_gas z hz).continuousAt
  calc
    _ = (C.pipe w).L y (t y) +
        moment (C.q y) (fun z => (C.pipe w).K (y, z) (f (y, z))) +
        impulse m (W y) := r.unpack.metric
    _ = _ := by
      rw [pipe_moment hf d, pipe_L, impulse, impulse, ← put_add, ← put_add,
        ← map_add, ← map_add, add_zero, add_zero]
      congr 2
      funext g
      simp only [Pi.add_apply, effective_apply, net, radiation]
      abel

lemma deriv_value (d : Good k C y) (hn : 0 < n) :
    HasDerivAt (value t) (velocity t y) y := by
  have hv := congrArg (val (m := m)) (r.eq d)
  rw [val_diag, val_put] at hv
  rw [← hv]
  exact val.hasFDerivAt.comp_hasDerivAt y
    (r.cd.differentiableAt (Nat.cast_ne_zero.mpr hn.ne')).hasDerivAt

lemma deriv_velocity (hn : 0 < n) :
    HasDerivAt (velocity t) (acceleration t y) y :=
  (r.cd_velocity.differentiableAt (Nat.cast_ne_zero.mpr hn.ne')).hasDerivAt

lemma pick_net (d : Good k C y) (hn : 0 < n) :
    pick m (C.net w y (W y) (t y) f) = Pipe.diag (C.q y) (acceleration t y) := by
  have ha : acceleration t y = slope (deriv t y) :=
    (slope.hasFDerivAt.comp_hasDerivAt y
      (r.cd.differentiableAt (Nat.cast_ne_zero.mpr hn.ne')).hasDerivAt).deriv
  rw [ha, ← slope_diag, r.eq d, slope_put]

end Run

/-! ### Supremum estimates for the two speeds -/

section

variable {a d l : ℝ}

lemma damp_bound {f : ℝ → P} {c x₀ r : ℝ}
    (hc : 3/4 ≤ c) (hr : 0 ≤ r)
    (hf : ‖f a‖ ≤ x₀)
    (eq : ∀ x ∈ uIcc a d, DifferentiableAt ℝ f x ∧
      ∃ q : ℝ, (x-a)*q ≤ 0 ∧ ‖q • deriv f x - c • f x‖ ≤ r + ‖f x‖/4)
    (y) (hy : y ∈ uIcc a d) : ‖f y‖ ≤ x₀ + 2*r := by
  obtain ⟨x, hx, mx⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc)
    (show ContinuousOn (fun x => ‖f x‖) (uIcc a d) from
      fun x hx => (eq x hx).1.continuousAt.norm.continuousWithinAt)
  refine (mx hy).trans ?_
  by_cases h : x = a
  · subst x; exact hf.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hd, q, hq, hb⟩ := eq x hx
  obtain ⟨L, hL, e⟩ := exists_dual_vector'' ℝ (f x)
  have bound (v : P) : |L v| ≤ ‖v‖ := by simpa using L.le_of_opNorm_le hL v
  have ml : IsLocalMaxOn (fun y => L (f y)) (uIcc a d) x :=
    mem_of_superset self_mem_nhdsWithin fun y hy =>
      ((le_abs_self _).trans (bound (f y))).trans ((mx hy).trans e.ge)
  have htan := ml.hasFDerivWithinAt_nonpos
    (L.hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_uIcc ..).segment_subset hx left_mem_uIcc))
  change (a-x) * L (deriv f x) ≤ 0 at htan
  have hqv : q * L (deriv f x) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    calc
      _ = -((x-a)*q) * ((a-x)*L (deriv f x)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hq) htan
  have ha := (abs_le.mp ((bound _).trans hb)).1
  change L (f x) = ‖f x‖ at e
  rw [map_sub, map_smul, map_smul, e, smul_eq_mul, smul_eq_mul] at ha
  change ‖f x‖ ≤ _
  linarith only [ha, hqv, mul_le_mul_of_nonneg_right hc (norm_nonneg (f x)),
    (norm_nonneg _).trans hf]

lemma regular_bound {f : ℝ → P} {x₀ L r : ℝ}
    (hl : |d-a| ≤ l) (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : l*L ≤ 1/2)
    (hf : ‖f a‖ ≤ x₀)
    (eq : ∀ x ∈ uIcc a d, DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ L*r + L*‖f x‖)
    (y) (hy : y ∈ uIcc a d) : ‖f y‖ ≤ 2 * (x₀ + L*l*r) := by
  obtain ⟨x, hx, mx⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc)
    (show ContinuousOn (fun x => ‖f x‖) (uIcc a d) from
      fun x hx => (eq x hx).1.continuousAt.norm.continuousWithinAt)
  refine (mx hy).trans ?_
  have hb : ‖f x‖ ≤ (L*r + L*‖f x‖) * l + x₀ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add
      (((convex_uIcc a d).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (eq z hz).1)
        (fun z hz => (eq z hz).2.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mx hz) hL)))
        left_mem_uIcc hx).trans (mul_le_mul_of_nonneg_left
          ((abs_sub_left_of_mem_uIcc hx).trans hl) (by positivity))) hf)
  change ‖f x‖ ≤ _
  linarith only [hb, mul_le_mul_of_nonneg_right hs (norm_nonneg (f x))]

end

/-! ### Moment bound -/

open MeasureTheory

lemma moment_bound {q r Z : ℝ} {f : ℝ → P}
    (hr : 0 ≤ r) (hZ : 0 ≤ Z) (hf : ∀ z, Live q z → |z| ≤ Z ∧ ‖f z‖ ≤ r) :
    ‖moment q f‖ ≤ Z^2*r := by
  have hp (z) : ‖polar q f z‖ ≤ Z*r ∧ (Z < |z| → polar q f z = 0) := by
    have b (w) (hw : Live q w) : ‖polar q f w‖ ≤ Z*r := by
      obtain ⟨h₁, h₂⟩ := hf w hw
      rw [polar_live _ hw, norm_smul]
      exact mul_le_mul h₁ h₂ (norm_nonneg _) hZ
    by_cases hz : Live q z
    · exact ⟨b z hz, fun h => False.elim (h.not_ge (hf z hz).1)⟩
    by_cases hn : Live q (-z)
    · refine ⟨by rw [← norm_neg, ← polar_odd]; exact b _ hn, fun h => False.elim ?_⟩
      rw [← abs_neg] at h
      exact h.not_ge (hf _ hn).1
    rw [polar_dead _ hz hn, norm_zero]
    exact ⟨by positivity, fun _ => rfl⟩
  rw [moment]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := Ioc 0 Z)
    measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self]
  · refine (norm_setIntegral_le_of_norm_le_const (by simp)
      (fun z _ => (hp z).1)).trans ?_
    rw [Real.volume_real_Ioc, sub_zero, max_eq_left hZ]
    exact le_of_eq (by ring)
  · refine Eventually.of_forall fun z hz => (hp z).2
      (lt_of_not_ge fun h => hz.2 ⟨hz.1, (le_abs_self _).trans h⟩)

lemma bound_live_compact {A : Set ℝ} (hA : IsCompact A) {q : ℝ → ℝ} (hq : ContinuousOn q A) :
    ∃ Z > 0, ∀ y ∈ A, ∀ z, Live (q y) z → |z| ≤ Z := by
  obtain ⟨M,hM⟩ := hA.exists_bound_of_continuousOn hq
  refine ⟨2100 + Real.sqrt (2100^2 + 2*M), by positivity, fun y hy z hz => ?_⟩
  obtain ⟨s,e,he,rfl⟩ : ∃ s e, e ∈ Ray.band ∧ atZ s (q y) e = z :=
    ⟨_,_,hz,atZ_side _ hz.ne⟩
  have de : |e| ≤ 2100 := by rw [abs_of_pos (band_pos he)]; exact he.2
  have hd : |Radial.disc (q y) e| ≤ Real.sqrt (2100^2 + 2*M) := by
    rw [Radial.disc,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (band_pos he).le he.2 2)
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM y hy)) zero_le_two))
  cases s
  · exact (abs_add_le ..).trans (add_le_add de hd)
  · exact (abs_sub ..).trans (add_le_add de hd)

/-! ### Approach to a root

We will need quantitative layer estimates for zero frequency only. -/

variable {a h : ℝ}

structure Approach (C : Cell m) (a h : ℝ) : Prop where
  good : ∀ y ∈ uIcc a h, Good 1 C y
  range : ∀ y ∈ uIcc a h, -1 < C.q y
  root : AtRoot 1 C 0 h
  sign : ∀ y ∈ uIcc a h, y ≠ h → (y-h)*C.q y > 0

namespace Approach

open Ray.Side

variable (p : Approach C a h)
include p

lemma κ : |deriv C.q h| < 1/8 :=
  p.root.κ.trans (by norm_num)

lemma q_ne (hy : y ∈ uIcc a h) (hne : y ≠ h) : C.q y ≠ 0 :=
  right_ne_zero_of_mul (p.sign y hy hne).ne'

lemma q_cd (hy : y ∈ uIcc a h) : ContDiffAt ℝ 1 C.q y :=
  (p.good y hy).base1.q

variable {b x z e : ℝ}

lemma back (hb : b ∈ uIcc a h) (hy : y ∈ uIcc b h) :
    (y-b)*C.q y ≤ 0 := by
  by_cases he : y = h
  · rw [he, p.root.q, mul_zero]
  have hs := p.sign y (uIcc_subset_uIcc hb right_mem_uIcc hy) he
  rcases le_total b h with hbh|hhb
  · rw [uIcc_of_le hbh] at hy
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (le_of_not_gt fun q =>
      hs.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) q.le))
  · rw [uIcc_of_ge hhb] at hy
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (le_of_not_gt fun q =>
      hs.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) q.le))

lemma disc (hy : y ∈ uIcc a h) (he : e ∈ band) : 0 < e^2 + 2*C.q y :=
  band_disc he (p.range y hy)

lemma pass_live (hy : y ∈ uIcc a h) (he : e ∈ band) :
    Live (C.q y) (atZ pass (C.q y) e) := by
  rw [Live, energy_atZ (s := pass) (p.disc hy he) (Radial.plus_pos _ (band_pos he)).ne']
  exact he

lemma tail_live (hy : y ∈ uIcc a h) (he : e ∈ band) (hne : y ≠ h) :
    Live (C.q y) (atZ tail (C.q y) e) := by
  rw [Live, energy_atZ (p.disc hy he)]
  · exact he
  · rw [atZ, Radial.minus_eq (band_pos he) (p.disc hy he).le]
    exact div_ne_zero (mul_ne_zero (by norm_num) (p.q_ne hy hne))
      (Radial.plus_pos _ (band_pos he)).ne'

lemma live_bound : ∃ Z > 0, ∀ y ∈ uIcc a h, ∀ z, Live (C.q y) z → |z| ≤ Z := by
  have c : ContinuousOn C.q (uIcc a h) :=
    fun y hy => (p.q_cd hy).continuousAt.continuousWithinAt
  exact bound_live_compact isCompact_uIcc c

lemma radiation_bound :
    ∃ L > 0, ∀ y ∈ uIcc a h, ∀ (v : Mv m) (f : ℝ × ℝ → Fv m) (d : ℝ),
      0 ≤ d → (∀ z, Live (C.q y) z → ‖f (y, z)‖ ≤ d) →
      ∀ g, ‖C.radiation y v f g‖ ≤ L * (‖v‖ + d) := by
  obtain ⟨Z, hZ, hz⟩ := p.live_bound
  obtain ⟨A, hA⟩ := FrameAt.bound isCompact_uIcc fun y hy => (p.good y hy).localK
  obtain ⟨B, hB⟩ := FrameAt.bound (f := C.kernel) (s := uIcc a h ×ˢ Icc (-Z) Z)
    (isCompact_uIcc.prod
    (show IsCompact (Icc (-Z) Z) from isCompact_Icc))
    fun x hx => (p.good x.1 hx.1).kernel x.2
  let L := max (max 1 A) (Z^2 * |B|)
  refine ⟨L, lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans (le_max_left ..)),
    fun y hy v f d hd hf g => ?_⟩
  rw [radiation, mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact (C.localK y g).le_of_opNorm_le
      (((hA y hy g).trans (le_max_right ..)).trans (le_max_left ..)) _
  · refine (moment_bound (r := |B| * d) (by positivity) hZ.le ?_).trans ?_
    · intro z hl
      have hm := hz y hy z hl
      exact ⟨hm, ((C.kernel (y, z) g).le_of_opNorm_le
        ((hB _ ⟨hy, abs_le.mp hm⟩ g).trans (le_abs_self _)) _).trans
          (mul_le_mul_of_nonneg_left (hf z hl) (abs_nonneg _))⟩
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hd

/-! ### Gas estimate on a final interval -/

def coeff (C : Cell m) (s : Side) (x : ℝ × ℝ) :
    ((Mv m × Mv m) × Fv m) →L[ℝ] Fv m :=
  let v := (x.1, atZ s (C.q x.1) x.2)
  (factor s (C.q x.1) x.2)⁻¹ •
    ((C.stim v).comp (ContinuousLinearMap.fst ..) +
      (C.adv v).comp (ContinuousLinearMap.snd ..))

def branch (C : Cell m) (f : ℝ × ℝ → Fv m) (s : Side) (e y : ℝ) :=
  f (y, atZ s (C.q y) e)

omit p in
lemma coeff_apply (C : Cell m) (s y e u) :
    coeff C s (y, e) u = (factor s (C.q y) e)⁻¹ •
      (C.stim (y, atZ s (C.q y) e) u.1 + C.adv (y, atZ s (C.q y) e) u.2) :=
  rfl

lemma cd_coeff (s) : ContDiffOn ℝ 1 (coeff C s) (uIcc a h ×ˢ band) := by
  rintro ⟨y, e⟩ ⟨hy, he⟩
  have d := p.good y hy
  have hd := p.disc hy he
  have q := (p.q_cd hy).comp (y, e) contDiffAt_fst
  have v := contDiffAt_fst.prodMk (cd_atZ s q contDiffAt_snd hd)
  exact (((cd_factor s q contDiffAt_snd (band_pos he) hd).inv
    (factor_pos s (band_pos he) hd).ne').smul
      (((cda (d.stim _) v rfl).clm_comp contDiffAt_const).add
        ((cda (d.adv _) v rfl).clm_comp contDiffAt_const))).contDiffWithinAt

lemma branch_eq (hy : y ∈ uIcc a h) (he : e ∈ band) {s}
    (hl : Live (C.q y) (atZ s (C.q y) e)) (g : GasAt C t f y) :
    DifferentiableAt ℝ (branch C f s e) y ∧
    (if s = pass then (1 : ℝ) else C.q y) • deriv (branch C f s e) y =
      coeff C s (y, e) ((value t y, velocity t y), branch C f s e y) := by
  have hd := p.disc hy he
  obtain ⟨d, r⟩ := branch_sweep (p.q_cd hy).differentiableAt_one hd (g.diff _ hl)
  refine ⟨d, ?_⟩
  rw [speed_factor s (band_pos he) hd, mul_smul, g.eq _ hl] at r
  rw [coeff_apply]
  exact (eq_inv_smul_iff₀ (factor_pos s (band_pos he) hd).ne').mpr r

lemma coeff_tail (he : e ∈ band) (u) :
    coeff C tail (h, e) u = (1 - 2 * deriv C.q h) • u.2 := by
  rw [coeff_apply, p.root.q, factor_tail_zero (band_pos he), inv_one, one_smul,
    atZ, Radial.minus_zero (band_pos he).le, p.root.stim, p.root.adv]
  simp

structure Cost (C : Cell m) (a h L : ℝ) : Prop where
  pos : 0 < L
  pass : ∀ x ∈ uIcc a h ×ˢ band, ‖coeff C pass x‖ ≤ L
  tail : ∀ y ∈ uIcc a h, ∀ e ∈ band,
    ‖coeff C tail (y, e) - coeff C tail (h, e)‖ ≤ L * |y-h|

lemma cost : ∃ L, Cost C a h L := by
  have hc : IsCompact (uIcc a h ×ˢ band) := isCompact_uIcc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (p.cd_coeff pass).continuousOn
  obtain ⟨D, hD⟩ := (p.cd_coeff tail).exists_lipschitzOnWith one_ne_zero
    ((convex_uIcc ..).prod (convex_Icc ..)) hc
  refine ⟨max 1 (max B D), zero_lt_one.trans_le (le_max_left ..),
    fun x hx => ((hB x hx).trans (le_max_left ..)).trans (le_max_right ..),
    fun y hy e he => ?_⟩
  refine (hD.norm_sub_le ⟨hy, he⟩ ⟨right_mem_uIcc, he⟩).trans ?_
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_left (abs_nonneg (y-h)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (abs_nonneg (y-h))

/-- Final layer, gas hypotheses and a priori bounds on value and velocity. -/
structure Finish (C : Cell m) (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m)
    (b h H D E : ℝ) : Prop where
  gas : ∀ y ∈ uIcc b h, GasAt C t f y
  edge : ∀ z, Live (C.q b) z → ‖f (b, z)‖ ≤ E
  val : ∀ y ∈ uIcc b h, ‖value t y‖ ≤ H
  vel : ∀ y ∈ uIcc b h, ‖velocity t y‖ ≤ D
  nonneg : 0 ≤ E

variable {H D E l L : ℝ}

omit p in
lemma Finish.h0 (d : Finish C t f b h H D E) : 0 ≤ H :=
  (norm_nonneg _).trans (d.val _ left_mem_uIcc)

omit p in
lemma Finish.d0 (d : Finish C t f b h H D E) : 0 ≤ D :=
  (norm_nonneg _).trans (d.vel _ left_mem_uIcc)

omit p in
lemma Finish.bound (d : Finish C t f b h H D E) (hy : y ∈ uIcc b h) (v : Fv m) :
    ‖((value t y, velocity t y), v)‖ ≤ H+D+‖v‖ :=
  max_le ((max_le ((d.val y hy).trans (le_add_of_nonneg_right d.d0))
    ((d.vel y hy).trans (le_add_of_nonneg_left d.h0))).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (add_nonneg d.h0 d.d0))

section

variable (d : Finish C t f b h H D E) (hb : b ∈ uIcc a h) (hl : |h-b| ≤ l)
  (cost : Cost C a h L) (hs : L*l ≤ 1/4)
include d hb hl cost hs

lemma pass_est (hy : y ∈ uIcc b h) (he : e ∈ band) :
    ‖branch C f pass e y‖ ≤ 2 * (E + L*l*(H+D)) := by
  apply regular_bound hl cost.pos.le (add_nonneg d.h0 d.d0)
    (by rw [mul_comm]; exact hs.trans (by norm_num))
    (show ‖branch C f pass e b‖ ≤ E from d.edge _ (p.pass_live hb he)) _ y hy
  intro x hx
  have xm := uIcc_subset_uIcc hb right_mem_uIcc hx
  obtain ⟨dx, r⟩ := p.branch_eq xm he (p.pass_live xm he) (d.gas x hx)
  rw [ite_eq_left rfl, one_smul] at r
  refine ⟨dx, ?_⟩
  rw [r, ← mul_add]
  exact ((coeff C pass (x, e)).le_of_opNorm_le (cost.pass _ ⟨xm, he⟩) _).trans
    (mul_le_mul_of_nonneg_left (d.bound hx _) cost.pos.le)

lemma tail_est (hy : y ∈ uIcc b h) (hne : y ≠ h) (he : e ∈ band) :
    ‖branch C f tail e y‖ ≤ E + 2 * (L*l*(H+D)) := by
  have neq (x) (hx : x ∈ uIcc b y) : x ≠ h := fun hh => by
    subst x; exact hne (by
      rw [mem_uIcc] at hy hx
      rcases hy with hy|hy <;> rcases hx with hx|hx <;> order)
  have hn := mul_nonneg cost.pos.le ((abs_nonneg _).trans hl)
  apply damp_bound (d := y) (c := 1 - 2 * deriv C.q h)
    (by linarith only [(le_abs_self _).trans p.κ.le])
    (mul_nonneg hn (add_nonneg d.h0 d.d0))
    (show ‖branch C f tail e b‖ ≤ E from
      d.edge _ (p.tail_live hb he (neq b left_mem_uIcc))) _ y right_mem_uIcc
  intro x hx
  have xb := uIcc_subset_uIcc left_mem_uIcc hy hx
  have xm := uIcc_subset_uIcc hb right_mem_uIcc xb
  obtain ⟨dx, r⟩ := p.branch_eq xm he (p.tail_live xm he (neq x hx)) (d.gas x xb)
  rw [ite_eq_right (by decide)] at r
  refine ⟨dx, _, p.back hb xb, ?_⟩
  have xl : |x-h| ≤ l :=
    (abs_sub_left_of_mem_uIcc (uIcc_comm b h ▸ xb)).trans ((abs_sub_comm ..).le.trans hl)
  have hc := (cost.tail x xm e he).trans (mul_le_mul_of_nonneg_left xl cost.pos.le)
  rw [r, ← p.coeff_tail he ((value t x, velocity t x), branch C f tail e x)]
  let v := branch C f tail e x
  calc
    _ ≤ L*l*(H+D+‖v‖) := (((coeff C tail (x, e) - coeff C tail (h, e)).le_of_opNorm_le hc
      ((value t x, velocity t x), v))).trans
        (mul_le_mul_of_nonneg_left (d.bound xb v) hn)
    _ ≤ L*l*(H+D) + ‖v‖/4 := by
      linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg v)]

lemma gas_est (hy : y ∈ uIcc b h) (hz : Live (C.q y) z) :
    ‖f (y, z)‖ ≤ 2 * (E + L*l*(H+D)) := by
  obtain ⟨s, e, he, rfl⟩ : ∃ s e, e ∈ band ∧ atZ s (C.q y) e = z :=
    ⟨_, _, hz, atZ_side _ hz.ne⟩
  cases s
  · exact p.pass_est d hb hl cost hs hy he
  · have hne : y ≠ h := by
      rintro rfl
      apply hz.ne
      rw [p.root.q, atZ, Radial.minus_zero (band_pos he).le]
    exact (p.tail_est d hb hl cost hs hy hne he).trans (by linarith only [d.nonneg])

end

lemma layer :
    ∃ R > 0, ∃ A > 0, ∀ b ∈ uIcc a h, ∀ l ∈ Ioc 0 R, |h-b| ≤ l →
      ∀ t f H D E, Finish C t f b h H D E →
      ∀ y ∈ uIcc b h, ∀ g, ‖C.radiation y (value t y) f g‖ ≤ A * (E+H+l*D) := by
  obtain ⟨L, hL⟩ := p.cost
  obtain ⟨B, hB, bound⟩ := p.radiation_bound
  refine ⟨(1/4)/L, div_pos (by norm_num) hL.pos, B * (2 * (1 + L)),
    mul_pos hB (mul_pos zero_lt_two (add_pos zero_lt_one hL.pos)), ?_⟩
  intro b hb l hl he t f H D E d y hy g
  have hs := (le_div_iff₀' hL.pos).mp hl.2
  have hn := mul_nonneg (mul_nonneg hL.pos.le hl.1.le) (add_nonneg d.h0 d.d0)
  have gas := fun z => p.gas_est d hb he hL hs hy (z := z)
  refine (bound y (uIcc_subset_uIcc hb right_mem_uIcc hy) _ _ _
    (mul_nonneg zero_le_two (add_nonneg d.nonneg hn)) gas g).trans ?_
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB.le
  linarith only [d.val y hy, d.h0, mul_nonneg hl.1.le d.d0,
    mul_le_mul_of_nonneg_right hs d.h0,
    mul_nonneg hL.pos.le (add_nonneg d.nonneg d.h0)]

end Approach

/-! ### Metric layer estimate

Use full balance, for a solution duplicated to both sheets. The field
and its derivatives agree with grid decoding on the whole closed strip.
The stress driving term W may have a small error relative to T here:
this handles passing to the next radial chart after having cut off an
earlier solution.
-/

open Steer.Layer (Field dx idx Bounds AngBound LayerGauge strip)

structure Drawn (t : ℝ → Tv m) (v : Field) (y : ℝ) : Prop where
  val : ∀ g i, v y g = draw g (value t y) i
  vel : ∀ g i, HasDerivAt (fun x => v x g) (draw g (velocity t y) i) y
  continuous : ContinuousAt (velocity t) y
  acc : ∀ g i, HasDerivAt (fun x => dx v x g) (draw g (acceleration t y) i) y

structure Final (C : Cell m) (x h r : ℝ) (T v : Field)
    (W : ℝ → SO → Duo M) (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) : Prop where
  gas : ∀ y ∈ uIcc x h, GasAt C t f y
  balance : ∀ y ∈ uIcc x h, Balance C 0 W t f y
  drawn : ∀ y ∈ uIcc x h, Drawn t v y
  edge : ∀ g, ‖v x g‖ ≤ r ∧ ‖dx v x g‖ ≤ r
  edge_gas : ∀ z, Live (C.q x) z → ‖f (x, z)‖ ≤ r
  error : ∀ y ∈ uIcc x h, ∀ g i, ‖W y g i - T y g‖ ≤ r

variable {x r : ℝ} {T v : Field}

lemma Drawn.dx_eq (d : Drawn t v y) (g i) : dx v y g = draw g (velocity t y) i :=
  (d.vel g i).deriv

lemma Drawn.ddx (d : Drawn t v y) (g i) : dx (dx v) y g = draw g (acceleration t y) i :=
  (d.acc g i).deriv

lemma Final.bounded (s : Final C x h r T v W t f) :
    ∃ D, ∀ y ∈ uIcc x h, ∀ g, ‖dx v y g‖ ≤ D := by
  have c : ContinuousOn (fun z => draw z.2 (velocity t z.1)) (uIcc x h ×ˢ univ) :=
    fun z hz =>
      ((continuous_draw.continuousAt.comp continuousAt_snd).clm_apply
        ((s.drawn _ hz.1).continuous.comp continuousAt_fst)).continuousWithinAt
  obtain ⟨D, hD⟩ :=
    (isCompact_uIcc.prod isCompact_univ).exists_bound_of_continuousOn c
  refine ⟨D, fun y hy g => ?_⟩
  rw [(s.drawn y hy).dx_eq g 0]
  exact (norm_le_pi_norm _ 0).trans (hD (y, g) ⟨hy, trivial⟩)

namespace Last

lemma idx_ang (i : Fin 2) : Ang (idx i) := by fin_cases i <;> constructor <;> decide

lemma ang_idx {i} (hi : Ang i) : ∃ j, i = idx j := by
  rcases hi.cases with rfl|rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

structure LowBound (C : Cell m) (a h L : ℝ) : Prop where
  nonneg : 0 ≤ L
  size : ∀ y ∈ uIcc a h, ∀ g, ‖C.low (m := m) 0 y g‖ ≤ L
  diff : ∀ y ∈ uIcc a h, ∀ g,
    ‖C.low (m := m) 0 y g - C.low 0 h g‖ ≤ L * |y-h|

lemma low_bound (p : Approach C a h) : ∃ L, LowBound C a h L := by
  have b := fun y hy => (p.good y hy).model.frame_low (m := m) 0
  obtain ⟨B, hB⟩ := FrameAt.bound isCompact_uIcc b
  obtain ⟨D, hD⟩ := FrameAt.lipschitz isCompact_uIcc (convex_uIcc ..) b
  refine ⟨max 0 (max B D), le_max_left .., fun y hy g =>
    ((hB y hy g).trans (le_max_left ..)).trans (le_max_right ..), fun y hy g =>
    (hD y hy h right_mem_uIcc g).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (abs_nonneg (y-h)))⟩

lemma pair_bound {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {A B : ℝ} {a : X} {b : Y} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖(a, b)‖ ≤ A+B :=
  max_le (ha.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hb)))
    (hb.trans (le_add_of_nonneg_left ((norm_nonneg _).trans ha)))

variable {L H D R U Q l : ℝ}

lemma triple {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : E × E →L[ℝ] F} (hA : ‖A‖ ≤ L) (hB : ‖B‖ ≤ L) (hd : ‖A-B‖ ≤ L*l)
    {v w u : E} (hv : ‖v‖ ≤ H) (hw : ‖w‖ ≤ D) (hr : ‖w-u‖ ≤ R) :
    ‖A (v, w) - B (0, u)‖ ≤ L * (H+l*D+R) := by
  have hn := (norm_nonneg _).trans hA
  have e : A (v, w) - B (0, u) =
      A (v, 0) + (A-B) (0, w) + B (0, w-u) := by
    rw [show (0, w-u) = ((0 : E), w) - ((0 : E), u) by simp,
      map_sub, sub_apply, ← add_sub_assoc (A _), ← map_add,
      show (v, (0 : E)) + (0, w) = (v, w) by simp]
    abel
  rw [e, mul_add, mul_add, ← mul_assoc]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · exact (A.le_of_opNorm_le hA _).trans (mul_le_mul_of_nonneg_left
      (by simpa [Prod.norm_def] using hv) hn)
  · exact ((A-B).le_of_opNorm_le hd _).trans
      (mul_le_mul_of_nonneg_left (by simpa [Prod.norm_def] using hw)
        ((norm_nonneg _).trans hd))
  · exact (B.le_of_opNorm_le hB _).trans
      (mul_le_mul_of_nonneg_left (by simpa [Prod.norm_def] using hr) hn)

lemma row_bound (bv : Bounds (uIcc x h) v H D R U) (hy : y ∈ uIcc x h)
    (d : Drawn t v y) (hr : 0 ≤ R) (g i j) :
    |draw g (velocity t y) i 0 j| ≤ R := by
  obtain ⟨-, -, ss, sa, -⟩ := bv y hy g
  rw [d.dx_eq g i] at ss sa
  rcases ang_cases j with rfl|rfl|hj
  · exact ss
  · rw [(draw_gauge ..).col, abs_zero]; exact hr
  · obtain ⟨k, rfl⟩ := ang_idx hj; exact sa k

lemma finish (s : Final C x h r T v W t f) (bv : Bounds (uIcc x h) v H D R U)
    (hr : 0 ≤ r) : Approach.Finish C t f x h H D r := by
  refine ⟨s.gas, s.edge_gas, fun y hy => norm_le_draw fun g i => ?_,
    fun y hy => norm_le_draw fun g i => ?_, hr⟩
  · rw [← (s.drawn _ hy).val]
    exact (bv y hy g).1
  · rw [← (s.drawn _ hy).dx_eq]
    exact (bv y hy g).2.1

def weak (C : Cell m) (T : Field) (W : ℝ → SO → Duo M)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) (g : SO) : M :=
  C.net 0 y (W y) (t y) f g 0 - T y g

def sharp (C : Cell m) (h : ℝ) (T : Field) (W : ℝ → SO → Duo M)
    (t : ℝ → Tv m) (f : ℝ × ℝ → Fv m) (y : ℝ) (g : SO) : M :=
  weak C T W t f y g + C.low 0 h g (0, angular (velocity t y)) 0

lemma both_bounds (b : LowBound C a h L)
    (s : Final C x h r T v W t f) (hx : x ∈ uIcc a h) (xl : |x-h| ≤ l)
    (bv : Bounds (uIcc x h) v H D R U) (fin : Approach.Finish C t f x h H D r)
    (hr : 0 ≤ R) (hy : y ∈ uIcc x h) (g)
    {B} (rad : ‖C.radiation y (value t y) f g‖ ≤ B) :
    ‖weak C T W t f y g‖ ≤ r+B + L * (H+D) ∧
    ‖sharp C h T W t f y g‖ ≤ r+B + L * (H+l*D+R) := by
  let m₀ := W y g 0 - T y g + C.radiation y (value t y) f g 0
  have hm : ‖m₀‖ ≤ r+B :=
    (norm_add_le ..).trans (add_le_add (s.error y hy g 0) ((norm_le_pi_norm _ _).trans rad))
  have eq : weak C T W t f y g =
      m₀ - C.low 0 y g (value t y, velocity t y) 0 := by
    simp only [weak, m₀, net, value, velocity, Pi.add_apply, Pi.sub_apply]; abel
  have ya := uIcc_subset_uIcc hx right_mem_uIcc hy
  have yl : |y-h| ≤ l :=
    (abs_sub_left_of_mem_uIcc (uIcc_comm x h ▸ hy)).trans xl
  rw [sharp, eq, sub_add]
  constructor
  · refine (norm_sub_le ..).trans (add_le_add hm ((norm_le_pi_norm _ _).trans ?_))
    exact ((C.low 0 y g).le_of_opNorm_le (b.size y ya g) _).trans
      (mul_le_mul_of_nonneg_left (pair_bound (fin.val y hy) (fin.vel y hy)) b.nonneg)
  · rw [← Pi.sub_apply]
    exact (norm_sub_le ..).trans (add_le_add hm ((norm_le_pi_norm _ _).trans
      (triple (b.size y ya g) (b.size _ right_mem_uIcc g)
        ((b.diff y ya g).trans (mul_le_mul_of_nonneg_left yl b.nonneg)) (fin.val y hy) (fin.vel y hy)
        (norm_sub_angular _ (row_bound bv hy (s.drawn _ hy) hr)))))

section

variable (p : Approach C a h) (s : Final C x h r T v W t f)
include s

lemma reg_force (hy : y ∈ uIcc x h) (g) :
    tr (dx (dx v) y g) + 2*T y g 1 1 = -2*weak C T W t f y g 1 1 ∧
    ∀ j, j ≠ 1 → dx (dx v) y g 0 j + 2*T y g 1 j = -2*weak C T W t f y g 1 j := by
  have b := (s.balance y hy).regular g 0
  rw [(s.drawn _ hy).ddx g 0]
  constructor
  · rw [draw_tr, ← b, regrow_tr, weak, Matrix.sub_apply]
    ring
  · intro j hj
    rw [draw_row, ← b, regrow_entry _ hj, weak, Matrix.sub_apply]
    ring

include p

lemma ss_force (hy : y ∈ uIcc x h) (g) :
    dx (dx v) y g 0 0 - (1 - deriv C.q h) * tr (dx v y g) + 2*T y g 1 0 =
    -2*sharp C h T W t f y g 1 0 := by
  have b := (p.good _ right_mem_uIcc).base1.stat p.root.q (velocity t y) g 0
  rw [sharp, Matrix.add_apply, b.2, ← (s.drawn y hy).dx_eq]
  linarith only [(reg_force s hy g).2 0 (by decide)]

lemma tf_force (hy : y ∈ uIcc x h) (g) :
    C.q y • tf (dx (dx v) y g) - (1 - deriv C.q h) • tf (dx v y g) =
      tf (T y g) + tf (sharp C h T W t f y g) := by
  have b := (p.good _ right_mem_uIcc).base1.stat p.root.q (velocity t y) g 0
  rw [(s.drawn _ hy).ddx g 0, draw_tf, ← (s.balance _ hy).singular,
    sharp, weak, map_add, map_sub, b.1, ← (s.drawn _ hy).dx_eq,
    show deriv C.q h - 1 = -(1 - deriv C.q h) from (neg_sub ..).symm, neg_smul]
  abel

lemma tf_est (hx : x ∈ uIcc a h) (hq : 0 ≤ Q)
    (ha : AngBound (uIcc x h) T Q) (g) {B} (hb : 0 ≤ B)
    (hs : ∀ y ∈ uIcc x h, ‖sharp C h T W t f y g‖ ≤ B)
    (hy : y ∈ uIcc x h) :
    ‖tf (dx v y g)‖ ≤ r + 2*(Q+B) := by
  apply damp_bound (c := 1 - deriv C.q h) (f := fun y => tf (dx v y g))
    (by linarith only [(le_abs_self _).trans p.κ.le]) (add_nonneg hq hb)
    _ _ y hy
  · exact norm_tf_le fun _ _ _ _ => (entry_le ..).trans (s.edge g).2
  · intro z hz
    have dd : HasDerivAt (fun y => dx v y g) (dx (dx v) z g) z := by
      rw [(s.drawn z hz).ddx g 0]
      exact (s.drawn z hz).acc g 0
    have d : HasDerivAt (fun y => tf (dx v y g)) (tf (dx (dx v) z g)) z :=
      tf.hasFDerivAt.comp_hasDerivAt _ dd
    refine ⟨d.differentiableAt, _, p.back hx hz, ?_⟩
    rw [d.deriv, tf_force p s hz g]
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine (norm_add_le ..).trans (add_le_add (norm_tf_le ?_)
      (norm_tf_le fun _ _ _ _ => (entry_le ..).trans (hs z hz)))
    intro i j hi hj
    obtain ⟨i, rfl⟩ := ang_idx hi
    obtain ⟨j, rfl⟩ := ang_idx hj
    exact ha z hz g i j

lemma dx_est (hx : x ∈ uIcc a h) (bv : Bounds (uIcc x h) v H D R U)
    (hr : 0 ≤ R) (hu : 0 ≤ U) (hq : 0 ≤ Q)
    (ha : AngBound (uIcc x h) T Q) (g) {B} (hb : 0 ≤ B)
    (hs : ∀ y ∈ uIcc x h, ‖sharp C h T W t f y g‖ ≤ B)
    (hy : y ∈ uIcc x h) :
    ‖dx v y g‖ ≤ R+U + (r + 2*(Q+B)) := by
  have ht := tf_est p s hx hq ha g hb hs hy
  rw [(s.drawn y hy).dx_eq g 0] at ht ⊢
  refine norm_draw_split _ _ _ (fun j =>
    (row_bound bv hy (s.drawn _ hy) hr g 0 j).trans (le_add_of_nonneg_right hu)) ?_ ht
  rw [← (s.drawn y hy).dx_eq]
  rw [tr_apply]
  exact (bv y hy g).2.2.2.2.trans
    (by linarith only [hr, hu])

end

/-! Cost bookkeeping. -/

lemma both_error {A B p : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hp : 0 ≤ p) (hh : 0 ≤ H) (hd : 0 ≤ D) (hr : 0 ≤ R) (hn : 0 ≤ l) :
    let K := p + H + l*D
    let N := A + B*(A+1) + L
    A*p + B*(A*p+H+l*D) + L*(H+D) ≤ N*(K+D) ∧
    A*p + B*(A*p+H+l*D) + L*(H+l*D+R) ≤ N*(K+R) := by
  intro K N
  have hd' := mul_nonneg hn hd
  have kp : p ≤ K := by dsimp [K]; linarith only [hh, hd']
  have hs : A*p + H+l*D ≤ (A+1)*K := by
    rw [add_mul, one_mul, add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left kp ha)
      (by dsimp [K]; linarith only [hp])
  have ht {x : ℝ} (hx : 0 ≤ x) :
      A*p + B*(A*p+H+l*D) ≤ (A+B*(A+1))*(K+x) :=
    (show _ ≤ (A+B*(A+1))*K by
      rw [add_mul, mul_assoc B]
      exact add_le_add (mul_le_mul_of_nonneg_left kp ha)
        (mul_le_mul_of_nonneg_left hs hb)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by positivity))
  simp only [N, add_mul (A+B*(A+1))]
  exact ⟨add_le_add (ht hd) (mul_le_mul_of_nonneg_left
      (by dsimp [K]; linarith only [hp, hd']) hl),
    add_le_add (ht hr) (mul_le_mul_of_nonneg_left
      (by dsimp [K]; linarith only [hp]) hl)⟩

lemma cost_dx {p A N K : ℝ} (ha : 0 ≤ A) (hn : 0 ≤ N)
    (hk : 0 ≤ K) (hr : 0 ≤ R) (hu : 0 ≤ U) (hq : 0 ≤ Q)
    (hp : p ≤ K) :
    R+U + (A*p + 2*(Q+N*(K+R))) ≤ (2+A+2*N) * (K+R+U+Q) := by
  have h₁ : p ≤ K+R+U+Q := by linarith only [hp, hr, hu, hq]
  have h₂ : K+R ≤ K+R+U+Q := by linarith only [hu, hq]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ hn, hk, hr, hu]

lemma cost_err {w A N K : ℝ} (ha : 0 ≤ A) (hk : 0 ≤ K) (hw : |w| ≤ N * K) :
    |-2 * w| ≤ (2+A+2*N)*K := by
  rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
  linarith only [hw, hk, mul_nonneg ha hk]

end Last

lemma strip_eq {σ l : ℝ} (hs : σ = -1 ∨ σ = 1) (hl : 0 ≤ l) :
    strip σ h l = uIcc (h + σ*l) h := by
  ext y
  rcases hs with rfl|rfl
  · rw [uIcc_of_le (by linarith)]
    change (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · rw [uIcc_of_ge (by linarith)]
    change (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

open Last

/-- Uniform layer estimate, given edge and error estimates.
The whole strip must be in the approach region; the conclusion
concerns the actual fields on that closed strip. -/
theorem Approach.gauge (p : Approach C a h) {A : ℝ} (ha : 0 ≤ A) :
    ∃ cost > 0, ∃ rad > 0, ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      ∀ l ∈ Ioc 0 rad, h+σ*l ∈ uIcc a h →
      ∀ r ≥ 0, ∀ T v W t f, Final C (h+σ*l) h (A*r) T v W t f →
      LayerGauge σ h l (1-deriv C.q h) cost r T v := by
  obtain ⟨L, hL⟩ := low_bound p
  obtain ⟨rad, hr, B, hB, est⟩ := p.layer
  let N := A + B*(A+1) + L
  have hn : 0 ≤ N := add_nonneg (by positivity) hL.nonneg
  refine ⟨2+A+2*N, by positivity, rad, hr, ?_⟩
  intro σ hs l hl hx r hp T v W t f s
  let x := h+σ*l
  have l0 := hl.1.le
  have xl : |x-h| ≤ l := by
    rw [show x-h = σ*l by dsimp [x]; ring]
    rcases hs with rfl|rfl <;> simp [abs_of_nonneg l0]
  have strip' : strip σ h l = uIcc x h := strip_eq hs l0
  constructor
  · rw [strip']; intro y hy g
    have d := s.drawn y hy
    exact ⟨(d.vel g 0).differentiableAt, (d.acc g 0).differentiableAt⟩
  · rw [strip']; exact s.bounded
  · intro g
    have e : A*r ≤ (2+A+2*N)*r :=
      mul_le_mul_of_nonneg_right (by linarith only [hn]) hp
    exact ⟨(s.edge g).1.trans e, (s.edge g).2.trans e⟩
  · rw [strip']
    intro H D R U Q h₁ h₂ h₃ h₄ h₅ bv ang K y hy g
    have kp : r ≤ K := (le_add_of_nonneg_right h₁).trans
      (le_add_of_nonneg_right (mul_nonneg l0 h₂))
    have hk := hp.trans kp
    have fin := finish s bv (mul_nonneg ha hp)
    have rad_est := est _ hx l hl ((abs_sub_comm ..).le.trans xl) _ _ _ _ _ fin
    obtain ⟨cw, cs⟩ := both_error ha hB.le hL.nonneg hp h₁ h₂ h₃ l0
    have bw (z) (hz : z ∈ uIcc x h) :=
      both_bounds hL s hx xl bv fin h₃ hz g (rad_est z hz g)
    have hw : ‖weak C T W t f y g‖ ≤ N*(K+D) := (bw y hy).1.trans cw
    have hs' (z) (hz : z ∈ uIcc x h) : ‖sharp C h T W t f z g‖ ≤ N*(K+R) :=
      (bw z hz).2.trans cs
    simp_rw [show Steer.Layer.tr = fun v => tr v from funext fun _ => (tr_apply _).symm]
    refine ⟨?_, ?_, fun i => ?_, ?_⟩
    · exact (dx_est p s hx bv h₃ h₄ h₅ ang g (by positivity) hs' hy).trans
        (cost_dx ha hn hk h₃ h₄ h₅ kp)
    · rw [(reg_force s hy g).1]
      exact cost_err ha (by positivity) ((entry_le ..).trans hw)
    · rw [(reg_force s hy g).2 _ (idx_ang i).2]
      exact cost_err ha (by positivity) ((entry_le ..).trans hw)
    · rw [ss_force p s hy g]
      exact cost_err ha (by positivity) ((entry_le ..).trans (hs' y hy))

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
