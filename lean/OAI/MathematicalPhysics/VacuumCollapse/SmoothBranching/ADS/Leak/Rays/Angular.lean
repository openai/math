module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Marks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysAngular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar

/-!
# Rotations near a mark (ADS ysetup; angular interpolation)

Geometry for the angular interpolation. On a polar patch we use
the three spherical rotations that preserve wall height. On
a Cartesian patch, we also have full control: the patch is away
from both cone sheets. We express three polar-to-transverse
rotations in terms of the generators at the patch scale.

We also construct the vector fields and coordinates used in
the integration by parts proof of interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open Real RM
open scoped ContDiff

/-- Spatial rotation in frame components. -/
def wheel (i j : Fin 4) (q : S3) : V 3 :=
  q.1 i • zGrad j (0, q) - q.1 j • zGrad i (0, q)

/-! ## Cartesian patches -/

namespace Cart

structure Patch (R : ℝ) (p : ESU) : Prop where
  pos : 0 < R
  top : R ≤ 1
  thin : axis p ≤ 0.012*R
  early : 0.08*R ≤ |sin p.1|
  late : |sin p.1| ≤ 5*R

variable {R : ℝ} {p : ESU}

lemma isPatch [Request] [Design] [Moment] {c : ESU}
    (h : Edge c R) (hc : ¬ Polar c R) (hp : cdist p c ≤ 0.001*R) : Patch R p :=
  ⟨h.pos, h.top, (cart h hp hc).1, (cart h hp hc).2,
    (sin_width p).trans (by linarith only [h.pos, h.hi, hp,
      (abs_le.mp (width_dist p c)).2])⟩

def X (R : ℝ) (p : ESU) : V 3 := R⁻¹ • x p
def T (R : ℝ) (p : ESU) : ℝ := R⁻¹ * sin p.1
def gap (R : ℝ) (p : ESU) := T R p * T R p - X R p ⬝ᵥ X R p

def a (R : ℝ) (p : ESU) := z p / T R p
def b (R : ℝ) (i : Fin 3) (p : ESU) := a R p * X R p i / gap R p
def d (R : ℝ) (i : Fin 3) (p : ESU) := -cos p.1 * (X R p i / z p) / gap R p

def cf (R : ℝ) (i : Fin 3) : ZIdx → ESU → ℝ
  | .inl (.inl j) => fun p => a R p * delta j i + b R i p * X R p j
  | .inl (.inr _) => fun _ => 0
  | .inr _ => d R i

namespace Patch
variable (h : Patch R p)
include h

lemma zlo : 1/2 ≤ |z p| := by linarith only [h.top, h.thin, z_gap p]

lemma Tlo : 2/25 ≤ |T R p| := by
  rw [T, abs_mul, abs_inv, abs_of_pos h.pos, le_inv_mul_iff₀ h.pos]
  linarith only [h.early]

lemma gaplo : 1/200 ≤ gap R p := by
  have xhi : rad (X R p) ≤ 1/50 := by
    rw [X, rad_smul, abs_inv, abs_of_pos h.pos, inv_mul_le_iff₀ h.pos]
    exact h.thin.trans (by linarith only [h.pos])
  unfold gap
  rarith [sq_abs (T R p), rad_sq (X R p), pow_le_pow_left₀ (rad_nonneg _) xhi 2,
    pow_le_pow_left₀ (by norm_num) h.Tlo 2]

lemma eqT : R * T R p = sin p.1 := mul_inv_cancel_left₀ h.pos.ne' _

lemma eqX : R • X R p = x p := smul_inv_smul₀ h.pos.ne' _

lemma gap_eq : R^2 * gap R p = z p * z p - cos p.1 * cos p.1 := by
  have e : R^2 * (X R p ⬝ᵥ X R p) = axis p ^ 2 := by
    rw [axis, show S3.xyz p.2 = _ from h.eqX.symm,
      rad_sq, smul_dotProduct, dotProduct_smul, sq, mul_assoc]; rfl
  unfold gap
  rarith [e, congrArg (· ^ 2) h.eqT, sin_sq_add_cos_sq p.1, axis_sq p]

lemma system (i : Fin 3) :
    a R p * T R p = z p ∧
    z p * (T R p * b R i p + cos p.1 * d R i p) = R^2 * X R p i ∧
    cos p.1 * (a R p * X R p i + b R i p * (X R p ⬝ᵥ X R p)) +
      d R i p * T R p * z p ^ 2 = 0 := by
  have nt := abs_pos.mp (lt_of_lt_of_le (by norm_num) h.Tlo)
  have nz := abs_pos.mp (lt_of_lt_of_le (by norm_num) h.zlo)
  have ng : gap R p ≠ 0 := (lt_of_lt_of_le (by norm_num) h.gaplo).ne'
  refine ⟨div_mul_cancel₀ _ nt, ?_, ?_⟩ <;> unfold b d a <;> field_simp
  · rarith [h.gap_eq * X R p i]
  · unfold gap
    rarith

lemma sumBoost :
    ∑ j : Fin 3, X R p j • boost p j =
      vecT ((cos p.1 * R) * (X R p ⬝ᵥ X R p))
        ((-T R p * z p) • zGrad 3 p) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Finset.sum_apply, Pi.smul_apply, boost, vecT_zero, smul_eq_mul]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h.eqX, Pi.smul_apply, smul_eq_mul]
    rarith
  | succ k =>
    simp only [Finset.sum_apply, Pi.smul_apply, boost, vecT_succ, smul_eq_mul]
    have hb : ∑ j : Fin 3, x p j * zGrad j.castSucc p k + z p * zGrad 3 p k = 0 := by
      have e := S3.dot_basis p.2 (Pi.single k 1)
      rw [dot_Q, dotProduct] at e
      exact e
    rw [add_eq_zero_iff_eq_neg] at hb
    apply Eq.trans (b := T R p * ∑ j : Fin 3, x p j * zGrad j.castSucc p k)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h.eqX, Pi.smul_apply, smul_eq_mul, ← h.eqT]
      rarith
    · rw [hb]; rarith

lemma gen (i : Fin 3) :
    vecT 0 (R • wheel 3 i.castSucc p.2) = ∑ k, cf R i k p • Z k p := by
  have rhs : ∑ k, cf R i k p • Z k p =
      a R p • boost p i + b R i p • (∑ j : Fin 3, X R p j • boost p j) +
      d R i p • z p • dil p := by
    simp only [Fintype.sum_sum_type, cf, add_smul, Finset.sum_add_distrib, zero_smul,
      Finset.sum_const_zero, add_zero, delta, mul_ite, mul_one, mul_zero, ite_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_smul, Fintype.sum_unique]
    rw [Finset.smul_sum]; rfl
  change vecT 0 (R • (z p • zGrad i.castSucc p - x p i • zGrad 3 p)) = _
  obtain ⟨ea, eb, ed⟩ := h.system i
  rw [rhs, h.sumBoost]
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Pi.add_apply, Pi.smul_apply, boost, dil, vecT_zero, smul_eq_mul]
    rw [← h.eqX, Pi.smul_apply, smul_eq_mul, ← h.eqT]
    rarith [ed * R]
  | succ k =>
    simp only [Pi.add_apply, Pi.smul_apply, boost, dil, vecT_succ, Pi.sub_apply, smul_eq_mul]
    rw [← h.eqX, Pi.smul_apply, smul_eq_mul, ← h.eqT]
    rarith [ea * (R * zGrad i.castSucc p k), eb * zGrad 3 p k]
end Patch

lemma cycle (R : ℝ) (i : Fin 3) (k : ZIdx) : TwoPi (cf R i k) := by
  intro p; rcases k with (j|j)|⟨⟩ <;>
    simp only [cf, d, b, gap, a, T, X, ESU.shift, sin_add_two_pi, cos_add_two_pi]

structure Cell where
  r : ℝ
  q : ESU
  h : Patch r q

def w : Window Cell := ⟨Cell.q, Cell.r, fun t => t.h.pos, fun t => t.h.top⟩

lemma focus (i : Fin 3) (k : ZIdx) : w.Focus fun t => cf t.r i k := by
  have Xf : w.Focus fun t => X t.r :=
    w.magnify xy_smooth 1 fun t => by
      rw [mul_one]
      exact (x_axis _).trans (t.h.thin.trans (mul_le_of_le_one_left t.h.pos.le (by norm_num)))
  have Xi (i : Fin 3) : w.Focus fun t p => X t.r p i :=
    Xf.apply (fun v => v i) (by fun_prop)
  have Tf : w.Focus fun t => T t.r :=
    w.magnify sin_smooth 5 fun t => by rw [mul_comm]; exact t.h.late
  have gf : w.Focus fun t => gap t.r :=
    (Tf.mul Tf).sub (Xf.apply (fun v => v ⬝ᵥ v) (by unfold dotProduct; fun_prop))
  have div {f g} (a : w.Focus f) (b : w.Focus g) (c : ℝ) (hc : 0 < c)
      (he : ∀ t, c ≤ |g t (w.p t)|) : w.Focus fun t p => (f t p : ℝ) / g t p := by
    have e := b.map_closed {r | c ≤ |r|} (isClosed_le continuous_const continuous_abs)
      he Inv.inv (fun r hr => contDiffAt_inv ℝ (abs_pos.mp (hc.trans_le hr)))
    simpa only [div_eq_mul_inv] using a.mul e
  have gz (t : Cell) : 1/200 ≤ |gap t.r (w.p t)| := t.h.gaplo.trans (le_abs_self _)
  rcases k with (j|j)|⟨⟩
  · have af := div (w.smooth wall_smooth) Tf (2/25) (by norm_num) fun t => t.h.Tlo
    exact (af.mul (w.const (delta j i))).add
      ((div (af.mul (Xi i)) gf _ (by norm_num) gz).mul (Xi j))
  · exact w.const 0
  · exact div ((w.smooth cos_smooth).neg.mul (div (Xi i) (w.smooth wall_smooth)
      (1/2) (by norm_num) fun t => t.h.zlo)) gf _ (by norm_num) gz

lemma cost (l : List (Fin 4)) : ∃ C, ∀ {p R}, Patch R p → ∀ i k,
    R^l.length * |Ederivs l (cf R i k) p| ≤ C := by
  choose A h using fun (t : Fin 3 × ZIdx) => (focus t.1 t.2).bound l
  obtain ⟨C, hc⟩ := (Set.finite_range A).bddAbove
  exact ⟨C, fun {p R} hp i k => (h (i,k) ⟨R,p,hp⟩).trans (hc ⟨_, rfl⟩)⟩

end Cart

theorem yCoeff :
    ∃ A, ∀ [Request] [Design] [Moment], ∀ (c : ESU) (R : ℝ), Edge c R →
      ∀ i : Fin 3, ∃ a, TurnCoeff A c R i a := by
  choose B b using Cart.cost
  refine ⟨fun l => max 1 (B l), ?_⟩
  intro _ _ _ c R h i
  by_cases hc : Polar c R
  · refine ⟨fun k _ => if k = .rot i then 1 else 0, ?_, fun _ _ _ => cmAt_const,
      ?_, fun _ _ => rfl⟩
    · intro p hp
      rw [Y, ite_eq_left hc]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Z, space_vecT]
      rfl
    · intro p _ k l; apply le_max_of_le_left
      by_cases hl : l = []
      · simp only [hl, List.length_nil, pow_zero, one_mul, Ederivs_nil]
        split <;> simp
      · simp [Ederivs, frDs_const _ hl]
  refine ⟨Cart.cf R i, ?_, ?_, ?_, fun k => (Cart.cycle R i k).per⟩
  · intro p hp; rw [Y, ite_eq_right hc]
    exact (Cart.isPatch h hc hp).gen i
  · exact fun p hp k => (Cart.focus i k).cm ⟨R,p,Cart.isPatch h hc hp⟩
  · exact fun _ hp k l => le_max_of_le_right (b l (Cart.isPatch h hc hp) i k)

/-! ## The spatial rotations -/

def coord (i : Fin 4) (q : S3) := q.1 i

def gradQ (i : Fin 4) (q : S3) := zGrad i (0,q)

lemma cm_coord (i) : Cm S3 ∞ (coord i) :=
  fun q => (dCoord (0,q) 0 i).cm.slice_right S3.reg

lemma cm_gradQ (i) : Cm S3 ∞ (gradQ i) :=
  fun q => (dGrad (0,q) 0 i).cm.slice_right S3.reg

lemma cm_wheel (i j) : Cm S3 ∞ (wheel i j) := fun q =>
  ((cm_coord i q).smul (cm_gradQ j q)).sub ((cm_coord j q).smul (cm_gradQ i q))

lemma space_unit (a : Fin 3) :
    space (Pi.single a.succ 1 : V 4) = Pi.single a 1 := by
  funext b; simp [space, Pi.single_apply]

lemma coord_d (i) (q) (a : Fin 3) : Qderiv a (coord i) q = gradQ i q a := by
  have d := dCoord (0,q) (Pi.single a.succ 1) i
  have e := d.col
  rw [Ederiv_space d.cm1, space_unit, dotProduct_single, mul_one] at e
  exact e

lemma grad_d (i) (q) (a : Fin 3) :
    Qderiv a (gradQ i) q a = -coord i q := by
  have d := dGrad (0,q) (Pi.single a.succ 1) i
  have e := d.col
  rw [Ederiv_space d.cm1, space_unit] at e
  have h (v : V 3) : cross3 (Pi.single a 1) v a = 0 := by
    have s := cross3_dot (Pi.single a 1) (Pi.single a 1) v
    rw [single_dotProduct, cross3_self, zero_dotProduct, one_mul] at s
    exact s.symm
  unfold gradQ
  rw [e, Pi.sub_apply, h, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, zero_sub]
  rfl

structure Rotating (v : S3 → V 3) : Prop where
  cm : Cm S3 ∞ v
  diag (a : Fin 3) (q : S3) : Qderiv a v q a = 0

lemma wheel_rotating (i j) : Rotating (wheel i j) where
  cm := cm_wheel i j
  diag a q := by
    have c i : CmAt S3 1 (coord i) q := (cm_coord i q).of_le (by simp)
    have g i : CmAt S3 1 (gradQ i) q := (cm_gradQ i q).of_le (by simp)
    change frD _ _ _ (fun q => coord i q • gradQ j q - coord j q • gradQ i q) _ _ = _
    rw [frD_sub _ ((c i).smul (g j)) ((c j).smul (g i)),
      frD_smul _ (c i) (g j), frD_smul _ (c j) (g i)]
    simp only [← Qderiv.eq_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      coord_d, grad_d]
    rarith

lemma Rotating.scale {v : S3 → V 3} (h : Rotating v) (r : ℝ) :
    Rotating fun q => r • v q where
  cm q := cmAt_const.smul (h.cm q)
  diag a q := by
    rw [Qderiv, frD_const_smul _ ((h.cm q).of_le (by simp)), ← Qderiv, Pi.smul_apply, h.diag,
      smul_zero]

lemma Rotating.flat {v : S3 → V 3} (h : Rotating v) (a : Fin 3) (q : S3) :
    Qderiv a (fun x => v x a) q = 0 := by
  rw [Qderiv, frD_apply _ ((h.cm q).of_le (by simp)), ← Qderiv, h.diag]

lemma coord_bound (i) (q) : |coord i q| ≤ 1 :=
  (coord_le _ _).trans ((norm_le_rad _).trans (rad_eq_one.mpr q.2).le)

lemma coord_dist (i) (q r) : |coord i q - coord i r| ≤ dist q r := by
  change _ ≤ dist q.1 r.1
  rw [dist_eq_norm]
  exact coord_le (q.1 - r.1) _

lemma wheel_le (i j q) : ‖wheel i j q‖ ≤ 2 := by
  have h (i j : Fin 4) : ‖q.1 i • zGrad j (0,q)‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (grad_le ..)).trans (coord_bound ..)
  exact (norm_sub_le ..).trans (by
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (h ..) (h ..))

def vder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : S3 → V 3) (f : S3 → E) (q : S3) : E :=
  ∑ j, v q j • Qderiv j f q

lemma vder_coord (v : S3 → V 3) (i) (q) : vder v (coord i) q = v q ⬝ᵥ gradQ i q := by
  simp only [vder, coord_d, smul_eq_mul]
  rfl

lemma wheel_coord (i j k) (q) : vder (wheel i j) (coord k) q =
    coord i q * (if j = k then 1 else 0) - coord j q * (if i = k then 1 else 0) := by
  rw [vder_coord]
  simp only [wheel, coord, gradQ, sub_dotProduct, smul_dotProduct, grad_dot, smul_eq_mul]
  rarith

lemma wheel_swap (i j q) : wheel i j q = - wheel j i q := by
  unfold wheel; rw [neg_sub]

section
variable {c : ESU} {R : ℝ}

lemma yCart (h : ¬ Polar c R) (i : Fin 3) :
    Y c R i = fun q => R • wheel 3 i.castSucc q := by
  funext q; rw [Y, ite_eq_right h]; rfl

lemma yPolar (h : Polar c R) (i : Fin 3) :
    Y c R i = wheel (i+1).castSucc (i+2).castSucc := by
  funext q; rw [Y, ite_eq_left h, Z, space_vecT]; rfl

lemma yRot (c : ESU) (R : ℝ) (i : Fin 3) : Rotating (Y c R i) := by
  by_cases h : Polar c R
  · rw [yPolar h]; exact wheel_rotating ..
  · rw [yCart h]; exact (wheel_rotating ..).scale R

lemma yPerp (h : Polar c R) (i : Fin 3) (p : ESU) (a : Sense) :
    Y c R i p.2 ⬝ᵥ nun a p = 0 := by
  have e := dz_rot p (i+1) (i+2)
  rw [rot, space_vecT, grad_wall, neg_dotProduct, neg_eq_zero, dotProduct_comm] at e
  rw [yPolar h, nun, dir, dotProduct_smul, dotProduct_smul,
    show wheel _ _ _ ⬝ᵥ _ = 0 from e, smul_zero, smul_zero]

def Here (c : ESU) (R : ℝ) (q : S3) := dist q c.2 ≤ 0.001 * R

lemma hereX (h : Edge c R) {q : S3} (hq : Here c R q) : ‖x (0,q)‖ ≤ 5*R := by
  have e : ‖x (0,q) - x c‖ ≤ dist q c.2 := by
    change _ ≤ dist q.1 c.2.1
    rw [dist_eq_norm]
    exact imQ_le (q.1 - c.2.1)
  unfold Here at hq
  linarith only [hq, e, h.pos, h.hi, x_width c, norm_sub_norm_le (x (0,q)) (x c)]

lemma y_here (h : Edge c R) {q : S3} (hq : Here c R q) (i : Fin 3) :
    ‖Y c R i q‖ ≤ 10 * R := by
  by_cases hc : Polar c R
  · have e (i j : Fin 3) : ‖q.1 i.castSucc • zGrad j.castSucc (0,q)‖ ≤ 5*R := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (grad_le ..)).trans
        ((coord_le (x (0,q)) i).trans (hereX h hq))
    rw [yPolar hc, wheel]
    exact (norm_sub_le ..).trans ((add_le_add (e ..) (e ..)).trans (by rarith))
  · rw [yCart hc, norm_smul, Real.norm_of_nonneg h.pos.le]
    exact (mul_le_mul_of_nonneg_left (wheel_le ..) h.pos.le).trans (by rarith [h.pos])
end

lemma costY (w : List (Fin 3)) :
    ∃ C, ∀ (c : ESU) (R : ℝ), Edge c R → ∀ i : Fin 3, ∀ q : S3,
      ‖Qderivs w (Y c R i) q‖ ≤ C ∧ (Here c R q → ‖Y c R i q‖ ≤ C * R) := by
  have core (a : Fin 4 × Fin 4) : ∃ C, ∀ q, ‖Qderivs w (wheel a.1 a.2) q‖ ≤ C := by
    have hc := ((cm_wheel a.1 a.2).frDs_infty S3.isDFrame w).continuous
    obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun q => h q trivial⟩
  choose A ha using core
  obtain ⟨C, hc⟩ := (Set.finite_range A).bddAbove
  refine ⟨max C 10, fun c R h i q => ⟨le_max_of_le_left ?_,
    fun hq => (y_here h hq _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) h.pos.le)⟩⟩
  have hw i j : ‖Qderivs w (wheel i j) q‖ ≤ C := (ha (i,j) q).trans (hc ⟨_, rfl⟩)
  by_cases hp : Polar c R
  · rw [yPolar hp]; exact hw ..
  · rw [yCart hp, Qderivs, S3.isDFrame.frDs_const_smul _ ((cm_wheel _ _ q).order _),
      norm_smul, Real.norm_of_nonneg h.pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.top).trans (hw ..)

/-! ## A transverse triple -/

/-- Angular directions `Y i` and `Y j` preserve `b` but have positive
speed in `u` resp. `v`. A third rotation `W` is transverse in `b`. -/
structure Slice (c : ESU) (R : ℝ) where
  b : S3 → ℝ
  u : S3 → ℝ
  v : S3 → ℝ
  i : Fin 3
  j : Fin 3
  W : S3 → V 3
  rot : Rotating W
  small (q : S3) : ‖W q‖ ≤ 2
  cm_b : Cm S3 ∞ b
  cm_u : Cm S3 ∞ u
  cm_v : Cm S3 ∞ v
  db {q r} : Here c R q → dist q r ≤ R → |b q - b r| ≤ 100 * dist q r
  du (q r) : |u q - u r| ≤ dist q r
  dv (q r) : |v q - v r| ≤ dist q r
  bu (q) : vder (Y c R i) b q = 0
  bv (q) : vder (Y c R j) b q = 0
  iv (q) : vder (Y c R i) v q = 0
  iu {q} : Here c R q → R / 1000 ≤ vder (Y c R i) u q
  jv {q} : Here c R q → R / 1000 ≤ vder (Y c R j) v q
  speed {q} : Here c R q → 1 / 1000 ≤ |vder W b q|
  second (q) : R * |vder W (vder W b) q| ≤ 1

namespace Slice

def proj (i : Fin 4) (s : ℝ) (q : S3) := s * coord i q

lemma cm_proj (i s) : Cm S3 ∞ (proj i s) := fun q => cmAt_const.mul (cm_coord i q)

lemma dist_proj (i s) (q r) : |proj i s q - proj i s r| ≤ |s| * dist q r := by
  rw [proj, proj, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (coord_dist ..) (abs_nonneg _)

lemma v_proj (v : S3 → V 3) (i s q) :
    vder v (proj i s) q = s * vder v (coord i) q := by
  rw [vder, vder, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Qderiv j (proj i s) q = s • Qderiv j (coord i) q :=
    frD_const_smul _ ((cm_coord i q).of_le (by simp)) s _
  rw [e, smul_comm]; rfl

lemma turn_proj (a b s i d q) :
    vder (fun q => d • wheel a b q) (proj i s) q =
    (s*d) * (coord a q * (if b = i then 1 else 0) - coord b q * (if a = i then 1 else 0)) := by
  rw [v_proj, ← wheel_coord, vder_coord, smul_dotProduct, vder_coord, smul_eq_mul, mul_assoc]

variable {c : ESU} {R : ℝ}

lemma of_coords (hR : 0 < R) (a b u v : Fin 4)
    (hd : a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ u ≠ v ∧ u ≠ b ∧ v ≠ b)
    (i j : Fin 3) (k m : ℝ) (hk : |k| = 1)
    (hm : R * |m| ≤ 1) (hdom : 1/200 ≤ |proj a m c.2|)
    (hi : Y c R i = fun q => (R*m) • wheel a u q)
    (hj : Y c R j = fun q => (k*(R*m)) • wheel a v q)
    (hl : ∀ {q r}, Here c R q → dist q r ≤ R →
      |proj b m q - proj b m r| ≤ 100 * dist q r) :
    Nonempty (Slice c R) := by
  obtain ⟨hab, hau, hav, huv, hub, hvb⟩ := hd
  have dom {q} (hq : Here c R q) :
      |proj a m q - proj a m c.2| ≤ 0.001 :=
    (dist_proj ..).trans <| (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans
      (by linarith only [hm])
  obtain ⟨s, hs, dom_s⟩ : ∃ s : ℝ, |s| = 1 ∧
      ∀ q, Here c R q → 1/1000 ≤ s * proj a m q := by
    rcases le_abs.mp hdom with h|h
    · exact ⟨1, by simp, fun q hq => by linarith only [h, (abs_le.mp (dom hq)).1]⟩
    · exact ⟨-1, by simp, fun q hq => by linarith only [h, (abs_le.mp (dom hq)).2]⟩
  have w : vder (wheel a b) (proj b m) = proj a m := by
    funext q; rw [v_proj, wheel_coord, ite_eq_left rfl, ite_eq_right hab, mul_zero,
      sub_zero, mul_one, proj]
  refine ⟨⟨proj b m, proj u s, proj v (s*k), i, j, wheel a b,
    wheel_rotating a b, wheel_le a b, cm_proj _ _, cm_proj _ _, cm_proj _ _,
    hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q r; exact (dist_proj ..).trans (by rw [hs, one_mul])
  · intro q r; exact (dist_proj ..).trans (by rw [abs_mul, hs, hk, one_mul, one_mul])
  · intro q; rw [hi, turn_proj]; simp [hub, hab]
  · intro q; rw [hj, turn_proj]; simp [hvb, hab]
  · intro q; rw [hi, turn_proj]; simp [huv, hav]
  · intro q hq
    rw [hi, turn_proj, ite_eq_left rfl, ite_eq_right hau]
    have e := mul_le_mul_of_nonneg_left (dom_s q hq) hR.le
    unfold proj at e; rarith [e]
  · intro q hq
    rw [hj, turn_proj, ite_eq_left rfl, ite_eq_right hav]
    have e := mul_le_mul_of_nonneg_left (dom_s q hq) hR.le
    have k2 : k ^ 2 = 1 := by rw [← sq_abs, hk, one_pow]
    unfold proj at e
    rarith [e, k2 * (s*R*m*coord a q)]
  · intro q hq; rw [w]
    exact (dom_s q hq).trans ((le_abs_self _).trans (by rw [abs_mul, hs, one_mul]))
  · intro q
    rw [w, v_proj, wheel_coord, ite_eq_right hab.symm, ite_eq_left rfl, mul_zero, mul_one, zero_sub,
      abs_mul, abs_neg, ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hR.le (abs_nonneg _)) (coord_bound ..)).trans hm

lemma pole_lip (h : Edge c R) {q r : S3} (hq : Here c R q) (hd : dist q r ≤ R) :
    |proj 3 R⁻¹ q - proj 3 R⁻¹ r| ≤ 100 * dist q r := by
  rw [proj, proj, ← mul_sub, abs_mul, abs_inv, abs_of_pos h.pos, inv_mul_le_iff₀ h.pos]
  -- Write height difference as quadratic chord terms from the closest pole.
  let n : S3 := north (0,q)
  have dn : dist q n ≤ 10 * R := (north_dist (0,q)).trans ((rad_three _).trans
    ((mul_le_mul_of_nonneg_left (hereX h hq) (by norm_num)).trans (by rarith)))
  have chord (x y : S3) : rad (x.1 - y.1) ≤ 2 * dist x y := by
    change _ ≤ 2 * dist x.1 y.1
    rw [dist_eq_norm]
    refine (rad_le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num [sqrt_le_iff]
  have dot (v : V 4) : |v 3| = |v ⬝ᵥ n.1| := by
    have e : v ⬝ᵥ (1 : S3).1 = v 3 := by
      change _ ⬝ᵥ oneQ = _
      rw [← threeQ, dotProduct_single, mul_one]
    unfold n
    rcases north_cases (0,q) with en|en
    · rw [en, e]
    · rw [en]
      change _ = |v ⬝ᵥ -(1 : S3).1|
      rw [dotProduct_neg, e, abs_neg]
  have c2 : (q.1 - r.1) ⬝ᵥ q.1 = rad (q.1 - r.1)^2 / 2 := by
    rw [rad_sq, dotProduct_sub, sub_dotProduct, sub_dotProduct, q.2, r.2,
      dotProduct_comm r.1]
    rarith
  have e : rad (q.1 - n.1) ≤ 20*R := by rarith [dn, chord q n]
  have d := abs_dotProduct_le (q.1 - r.1) (q.1 - n.1)
  rw [dotProduct_sub, c2] at d
  have s := abs_le.mp (d.trans (mul_le_mul (chord q r) e (rad_nonneg _) (by positivity)))
  have f := mul_le_mul (chord q r) (show rad (q.1 - r.1) ≤ 2*R by rarith [chord q r, hd])
    (rad_nonneg _) (by positivity)
  change |(q.1 - r.1) 3| ≤ _
  rw [dot, abs_le]
  constructor <;> rarith [s.1, s.2, f, sq_nonneg (rad (q.1 - r.1))]

lemma exists_slice (h : Edge c R) : Nonempty (Slice c R) := by
  by_cases hp : Polar c R
  · obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image
      (fun i : Fin 3 => |x c i|) Finset.univ_nonempty
    have : ‖x c‖ ≤ |x c a| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ha i (Finset.mem_univ _)
    have dom : R/200 ≤ |x c a| := by
      have r : axis c ≤ 2 * ‖x c‖ := rad_three _
      unfold Polar at hp
      rarith [hp, this, r]
    obtain ⟨w,x',y,z⟩ : (a+2)+1 = a ∧ (a+2)+2 = a+1 ∧
        (a+1)+1 = a+2 ∧ (a+1)+2 = a := by fin_cases a <;> decide
    refine of_coords h.pos a.castSucc 3 (a+1).castSucc (a+2).castSucc
      (by fin_cases a <;> decide) (a+2) (a+1) (-1) R⁻¹ (by simp) ?_ ?_ ?_ ?_ (pole_lip h)
    · rw [abs_inv, abs_of_pos h.pos, mul_inv_cancel₀ h.pos.ne']
    · rw [proj, abs_mul, abs_inv, abs_of_pos h.pos, le_inv_mul_iff₀ h.pos]
      exact (show R * (1/200) ≤ R/200 by rarith).trans dom
    · funext q; rw [yPolar hp, w, x', mul_inv_cancel₀ h.pos.ne', one_smul]
    · funext q; rw [yPolar hp, y, z, mul_inv_cancel₀ h.pos.ne', mul_one, neg_one_smul]
      exact wheel_swap ..
  · refine of_coords h.pos 3 0 1 2 (by decide) 1 2 1 1
      (by simp) (by simpa using h.top) ?_ ?_ ?_ ?_
    · rw [proj, one_mul]
      change _ ≤ |z c|
      have d := lt_of_not_ge hp
      rarith [d, h.top, z_gap c]
    · rw [yCart hp, mul_one]; rfl
    · rw [yCart hp, mul_one, one_mul]; rfl
    · intro q r _ _; exact (dist_proj ..).trans
        (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

end Slice

/-! ## Integration by parts -/

open MeasureTheory

lemma int3 {E : Type} [NormedAddCommGroup E] {f : S3 → E}
    (hf : Continuous f) : Integrable f area3 :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

variable {v : S3 → V 3}
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S3 → E}

lemma Qderiv_cont (h : Cm S3 1 f) (j : Fin 3) : Continuous (Qderiv j f) :=
  (h.frD S3.isDFrame j (r := 0) (by simp)).continuous

lemma Rotating.v_cm {k n : ℕ∞ω} (hv : Rotating v) (hf : Cm S3 k f)
    (h : n ≤ ∞) (hk : n + 1 ≤ k) : Cm S3 n (vder v f) :=
  Cm.sum fun j _ => ((hv.cm.apply j).of_le h).smul (hf.frD S3.isDFrame j hk)

lemma Rotating.v_cont (hv : Rotating v) (hf : Cm S3 1 f) :
    Continuous (vder v f) :=
  (hv.v_cm (n := 0) hf (by simp) (by simp)).continuous

lemma Rotating.v_one (hv : Rotating v) (hf : Cm S3 2 f) : Cm S3 1 (vder v f) :=
  hv.v_cm hf (by simp) (by decide)

lemma Rotating.ibp [FiniteDimensional ℝ E] (hv : Rotating v) (hf : Cm S3 1 f) :
    ∫ q, vder v f q ∂area3 = 0 := by
  unfold vder
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hj := (hv.cm.apply j).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
    refine Eq.trans ?_ (integral_Qderiv_eq_zero (hj.smul hf) j)
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change _ = frD _ _ j (fun q => v q j • f q) q
    rw [frD_smul _ (hj q) (hf q), ← Qderiv, hv.flat, zero_smul, zero_add]
  · exact fun j _ => int3 ((hv.cm.apply j).continuous.smul (Qderiv_cont hf j))
end

structure VD (v : S3 → V 3) (a b : S3 → ℝ) : Prop where
  cm : Cm S3 1 a
  eqn (q) : vder v a q = b q

namespace VD
variable {a b a' b' : S3 → ℝ}

lemma cong (h : VD v a b) (e : ∀ q, b q = b' q) : VD v a b' :=
  (funext e) ▸ h

lemma const (r : ℝ) : VD v (fun _ => r) (fun _ => 0) :=
  ⟨fun _ => cmAt_const, fun q => by simp [vder, Qderiv, frD_const]⟩

lemma mul (h : VD v a b) (k : VD v a' b') :
    VD v (fun q => a q * a' q) (fun q => b q * a' q + a q * b' q) where
  cm := h.cm.mul k.cm
  eqn q := by
    rw [← h.eqn, ← k.eqn]
    unfold vder Qderiv
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [frD_mul _ (h.cm q) (k.cm q)]
    simp only [smul_eq_mul]; rarith

lemma comp (h : VD v a b) (φ d : ℝ → ℝ) (hc : ContDiff ℝ 1 φ)
    (hd : ∀ x, HasDerivAt φ (d x) x) :
    VD v (fun q => φ (a q)) (fun q => d (a q) * b q) where
  cm := h.cm.postcomp hc
  eqn q := by
    rw [← h.eqn]
    unfold vder Qderiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frD_postcomp _ (h.cm q) (hd _).differentiableAt, (hd _).hasFDerivAt.fderiv]
    change _ * (_ * d (a q)) = _ * (_ * _)
    rarith

lemma zero_mean (h : VD v a b) (hv : Rotating v) :
    ∫ q, b q ∂area3 = 0 := by
  rw [← funext h.eqn]
  exact hv.ibp h.cm

lemma innerD {f g : S3 → ℂ} (hf : Cm S3 1 f) (hg : Cm S3 1 g) :
    VD v (fun q => inner ℝ (f q) (g q))
      (fun q => inner ℝ (vder v f q) (g q) + inner ℝ (f q) (vder v g q)) where
  cm := by
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
    exact (hf.prodMk hg).postcomp ((B.contDiff.comp contDiff_fst).clm_apply contDiff_snd)
  eqn q := by
    unfold vder Qderiv
    rw [sum_inner, inner_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := frD_bilin (fr := S3.frame) (hf q) (hg q) (innerSL ℝ) j
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_add]
    exact congrArg (fun x => v q j * x) h

lemma sqD {f : S3 → ℂ} (hf : Cm S3 1 f) :
    VD v (fun q => ‖f q‖ ^ 2)
      (fun q => 2 * inner ℝ (f q) (vder v f q)) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  refine (innerD hf hf).cong fun q => ?_
  rw [two_mul, real_inner_comm]
end VD

/-! ## Weighted norm -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def N (w : S3 → ℝ) (f : S3 → E) :=
  √(∫ q, w q * ‖f q‖ ^ 2 ∂area3)

lemma N_nonneg (w : S3 → ℝ) (f : S3 → E) : 0 ≤ N w f :=
  sqrt_nonneg _

structure Weight (w : S3 → ℝ) : Prop where
  cont : Continuous w
  pos (q) : 0 ≤ w q

namespace Weight
variable {w w' : S3 → ℝ}

lemma one : Weight fun _ => 1 := ⟨continuous_const, fun _ => zero_le_one⟩

lemma mul (h : Weight w) (k : Weight w') : Weight fun q => w q * w' q :=
  ⟨h.cont.mul k.cont, fun q => mul_nonneg (h.pos q) (k.pos q)⟩

lemma sq (h : Weight w) (f : S3 → E) :
    N w f ^ 2 = ∫ q, w q * ‖f q‖ ^ 2 ∂area3 :=
  sq_sqrt (integral_nonneg fun q => mul_nonneg (h.pos q) (sq_nonneg _))

variable {f : S3 → E} {g : S3 → F}

lemma sq_Int (h : Weight w) (cf : Continuous f) :
    Integrable (fun q => w q * ‖f q‖ ^ 2) area3 :=
  int3 (h.cont.mul (cf.norm.pow 2))

lemma cr_Int (h : Weight w) (cf : Continuous f) (cg : Continuous g) :
    Integrable (fun q => w q * (‖f q‖ * ‖g q‖)) area3 :=
  int3 (h.cont.mul (cf.norm.mul cg.norm))

lemma cs (h : Weight w) (cf : Continuous f) (cg : Continuous g) :
    ∫ q, w q * (‖f q‖ * ‖g q‖) ∂area3 ≤ N w f * N w g := by
  let a := ∫ q, w q * (‖f q‖ * ‖g q‖) ∂area3
  have e : discrim (N w f ^ 2) (2*a) (N w g ^ 2) ≤ 0 := by
    apply discrim_le_zero
    intro x
    unfold a
    rw [h.sq, h.sq, ← integral_const_mul, ← integral_mul_const, ← integral_mul_const,
      ← integral_add ((h.sq_Int cf).mul_const _)
        (((h.cr_Int cf cg).const_mul _).mul_const _),
      ← integral_add _ (h.sq_Int cg)]
    · apply integral_nonneg; intro q
      dsimp only [Pi.zero_apply]
      rarith [mul_nonneg (h.pos q) (sq_nonneg (x * ‖f q‖ + ‖g q‖))]
    · exact ((h.sq_Int cf).mul_const _).add (((h.cr_Int cf cg).const_mul _).mul_const _)
  unfold discrim at e
  change a ≤ _
  exact le_of_sq_le_sq (by rarith [e]) (mul_nonneg (N_nonneg ..) (N_nonneg ..))

lemma envelope (h : Weight w) (cf : Continuous f)
    {ι : Type} [Fintype ι] {g : ι → S3 → F} (cg : ∀ i, Continuous (g i))
    (C : ℝ) (hc : 0 ≤ C)
    (e : ∀ q, ‖f q‖ ≤ C * ∑ i, ‖g i q‖) : N w f ≤ C * ∑ i, N w (g i) := by
  rcases (N_nonneg w f).eq_or_lt with h0|h0
  · rw [← h0]; exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => N_nonneg ..)
  apply le_of_mul_le_mul_left _ h0
  rw [← pow_two, h.sq, mul_left_comm, Finset.mul_sum (a := N w f)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => h.cs cf (cg i))) hc)
  rw [← integral_finsetSum _ (fun i _ => h.cr_Int cf (cg i)), ← integral_const_mul]
  refine integral_mono (h.sq_Int cf)
    ((integrable_finsetSum _ (fun i _ => h.cr_Int cf (cg i))).const_mul C) ?_
  intro q
  dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rarith [mul_le_mul_of_nonneg_left (e q) (mul_nonneg (h.pos q) (norm_nonneg (f q)))]
end Weight

lemma N_lp {f : S3 → E} (cf : Continuous f) :
    N (fun _ => 1) f = lpNorm f 2 area3 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) cf.aestronglyMeasurable]
  simp [N, sqrt_eq_rpow]
end

namespace Weight
variable {f : S3 → ℂ} {w a b : S3 → ℝ}

lemma sweep (h : Weight w) (hv : Rotating v)
    (ha : VD v a b) (C : ℝ) (hc : 0 ≤ C) (small : ∀ q, |a q| ≤ C * w q)
    (hf : Cm S3 1 f) :
    ∫ q, b q * ‖f q‖ ^ 2 ∂area3 ≤ (2*C) * (N w f * N w (vder v f)) := by
  have cf := hf.continuous
  have cg := hv.v_cont hf
  have cb : Continuous b := by rw [← funext ha.eqn]; exact hv.v_cont ha.cm
  have i : Integrable (fun q => b q * ‖f q‖ ^ 2) area3 := int3 (cb.mul (cf.norm.pow 2))
  have j : Integrable (fun q => a q * (2 * inner ℝ (f q) (vder v f q))) area3 :=
    int3 (ha.cm.continuous.mul (continuous_const.mul (cf.inner cg)))
  have e := (ha.mul (VD.sqD hf)).zero_mean hv
  rw [integral_add i j, add_eq_zero_iff_eq_neg] at e
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.cs cf cg) (by positivity))
  rw [← integral_neg, ← integral_const_mul]
  apply integral_mono j.neg ((h.cr_Int cf cg).const_mul _)
  intro q; dsimp only
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (mul_le_mul (small q)
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) zero_le_two)
    (by positivity) (mul_nonneg hc (h.pos q))).trans (by rarith)

lemma interp (h : Weight w) (hv : Rotating v)
    (hw : VD v w (fun _ => 0)) (hf : Cm S3 2 f) :
    N w (vder v f) ^ 2 ≤ N w f * N w (vder v (vder v f)) := by
  have hx : Cm S3 1 f := hf.of_le (by decide)
  let g := vder v f
  have hg : Cm S3 1 g := hv.v_one hf
  let b (q) := inner ℝ (f q) (vder v g q)
  have cg := hv.v_cont hg
  have d : VD v (fun q => w q * inner ℝ (f q) (g q))
      (fun q => w q * ‖g q‖ ^ 2 + w q * b q) := by
    refine (hw.mul (VD.innerD hx hg)).cong fun q => ?_
    change 0 * _ + w q * (inner ℝ (g q) (g q) + b q) = _
    rw [zero_mul, zero_add, real_inner_self_eq_norm_sq, mul_add]
  have j : Integrable (fun q => w q * b q) area3 :=
    int3 (h.cont.mul (hf.continuous.inner cg))
  have e := d.zero_mean hv
  rw [integral_add (h.sq_Int hg.continuous) j, add_eq_zero_iff_eq_neg] at e
  change N w g ^ 2 ≤ _
  rw [h.sq, e, ← integral_neg]
  refine le_trans ?_ (h.cs hf.continuous cg)
  apply integral_mono j.neg (h.cr_Int hf.continuous cg)
  intro q
  change -(w q * b q) ≤ _
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm ..)) (h.pos q)

end Weight

/-! ## Sweeping twice -/

def bellK (h x : ℝ) := (1 + (x / h)^2)⁻¹ / h

lemma kernel_pos {h : ℝ} (hh : 0 < h) (x) : 0 < bellK h x := by unfold bellK; positivity

lemma kernel_lo {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ h) : (2*h)⁻¹ ≤ bellK h x := by
  have : (x/h)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (by rw [abs_div, abs_of_pos hh, div_le_one hh]; exact hx)
  rw [bellK, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) (by gcongr; rarith [this])

lemma kernel_neg (h x : ℝ) : bellK h (-x) = bellK h x := by
  rw [bellK, bellK, neg_div, neg_sq]

lemma cm_kernel (h : ℝ) : ContDiff ℝ 1 (bellK h) := by
  unfold bellK; fun_prop (disch := intro; positivity)

def primitive (h u x : ℝ) := arctan ((x-u)/h)

lemma prim_bound (h u x) : |primitive h u x| ≤ 2 := by
  unfold primitive
  exact (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩).trans
    (by rarith [pi_le_four])

lemma VD.primitiveD {a b} (d : VD v a b) (h u) :
    VD v (fun q => primitive h u (a q)) (fun q => bellK h (a q - u) * b q) := by
  refine d.comp (primitive h u) (fun x => bellK h (x-u)) ((contDiff_arctan).comp
    ((contDiff_id.sub contDiff_const).div_const h)) (fun x => ?_)
  unfold primitive
  simpa [bellK, div_eq_mul_inv] using (((hasDerivAt_id' x).sub_const u).div_const h).arctan

lemma VD.null_comp {a} (d : VD v a (fun _ => 0)) {φ : ℝ → ℝ} (hc : ContDiff ℝ 1 φ) :
    VD v (fun q => φ (a q)) (fun _ => 0) :=
  (d.comp φ (deriv φ) hc (fun x => (hc.differentiable (by simp) x).hasDerivAt)).cong
    fun _ => mul_zero _

def bell (h u : ℝ) (x : S3 → ℝ) (q : S3) := bellK h (x q - u)

lemma bellWt {h} (hh : 0 < h) (u) {x} (cx : Continuous x) : Weight (bell h u x) :=
  ⟨(cm_kernel h).continuous.comp (cx.sub continuous_const), fun _ => (kernel_pos hh _).le⟩

lemma VD.bell_null {x} (d : VD v x (fun _ => 0)) (h u) : VD v (bell h u x) (fun _ => 0) :=
  d.null_comp ((cm_kernel h).comp (contDiff_id.sub contDiff_const))

open Filter

def LocalF (c : ESU) (R : ℝ) (f : S3 → ℂ) := ∀ q, f q ≠ 0 → Here c R q

lemma LocalF.der {c R f} (hf : LocalF c R f) (v) : LocalF c R (vder v f) := by
  intro q hq
  by_contra h
  apply hq
  have e : f =ᶠ[nhds q] fun _ => 0 := by
    have o : IsOpen {q | ¬ Here c R q} :=
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).isOpen_compl
    filter_upwards [o.mem_nhds h] with x hx
    exact of_not_not fun k => hx (hf x k)
  unfold vder Qderiv
  exact Finset.sum_eq_zero fun i _ => by rw [frD_congr _ _ e, frD_const, smul_zero]

lemma single_sweep {h} (hh : 0 < h) (hv : Rotating v)
    {w} (hw : Weight w) (nw : VD v w (fun _ => 0))
    {x} (cx : Cm S3 1 x) {f} (hf : Cm S3 1 (f : S3 → ℂ))
    {L : ℝ} (spd : ∀ q, f q ≠ 0 → L ≤ vder v x q) (u) :
    L * N (w * bell h u x) f ^ 2 ≤ 4 * (N w f * N w (vder v f)) := by
  have d : VD v x (vder v x) := ⟨cx, fun _ => rfl⟩
  have k := nw.mul (d.primitiveD h u)
  let p := w * bell h u x
  have hp : Weight p := hw.mul (bellWt hh u cx.continuous)
  have k' : VD v _ (fun q => p q * vder v x q) :=
    k.cong fun q => by simp [p, bell, mul_assoc]
  rw [show (4:ℝ) = 2*2 by norm_num]
  refine le_trans ?_ (hw.sweep hv k' 2 zero_le_two (fun q => ?_) hf)
  · change L * N p f ^ 2 ≤ _
    rw [hp.sq, ← integral_const_mul]
    apply integral_mono ((hp.sq_Int hf.continuous).const_mul _)
      (int3 ((hp.cont.mul (hv.v_cont cx)).mul (hf.continuous.norm.pow 2)))
    intro q; dsimp only [Pi.mul_apply, Pi.pow_apply]
    by_cases hq : f q = 0
    · simp [hq]
    · rarith [mul_le_mul_of_nonneg_left (spd q hq)
        (mul_nonneg (hp.pos q) (sq_nonneg ‖f q‖))]
  · rw [abs_mul, abs_of_nonneg (hw.pos q), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (prim_bound ..) (hw.pos q)

private lemma chain {L t a b x y z w : ℝ}
    (L0 : 0 ≤ L) (t0 : 0 ≤ t) (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (w0 : 0 ≤ w)
    (ht : L*t ≤ 4*(a*b)) (ha : L*a^2 ≤ 4*(x*y)) (hb : L*b^2 ≤ 4*(z*w))
    (hy : y^2 ≤ x*w) (hz : z^2 ≤ x*w) :
    L^2*t ≤ 16*(x*w) := by
  have yz : y*z ≤ x*w := by rarith [hy, hz, sq_nonneg (y-z)]
  have mw := mul_le_mul_of_nonneg_left yz (mul_nonneg x0 w0)
  have m := mul_le_mul ha hb (by positivity) (by positivity)
  have n := pow_le_pow_left₀ (mul_nonneg L0 t0) ht 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rarith [mw, m, mul_le_mul_of_nonneg_left n (sq_nonneg L)]

namespace Slice
variable {c : ESU} {R : ℝ} (s : Slice c R)

lemma double (hR : 0 < R) {h} (hh : 0 < h)
    {w} (hw : Weight w)
    (wi : VD (Y c R s.i) w (fun _ => 0)) (wj : VD (Y c R s.j) w (fun _ => 0))
    {f} (hf : Cm S3 2 f) (loc : LocalF c R f)
    {B : ℝ} (bound : ∀ i j, N w (turn c R i (turn c R j f)) ≤ B)
    (u v : ℝ) :
    (R/1000)^2 * N (w * bell h v s.v * bell h u s.u) f ^ 2 ≤
      16 * (N w f * B) := by
  have cx := yRot c R s.i
  have cy := yRot c R s.j
  have cf : Cm S3 1 f := hf.of_le (by decide)
  have cv : Cm S3 1 s.v := s.cm_v.of_le (by simp)
  have ww : Weight (w * bell h v s.v) := hw.mul (bellWt hh v cv.continuous)
  have vx : VD (Y c R s.i) s.v (fun _ => 0) := ⟨cv, s.iv⟩
  have vw : VD (Y c R s.i) (w * bell h v s.v) (fun _ => 0) :=
    (wi.mul (vx.bell_null h v)).cong fun _ => by simp
  refine chain (by positivity) (sq_nonneg _) (N_nonneg ..)
    (y := N w (vder (Y c R s.j) f)) (z := N w (vder (Y c R s.i) f))
    (N_nonneg ..) ((N_nonneg ..).trans (bound 0 0))
    (single_sweep hh cx ww vw (s.cm_u.of_le (by simp)) cf
      (fun q hq => s.iu (loc q hq)) u)
    (single_sweep hh cy hw wj cv cf (fun q hq => s.jv (loc q hq)) v) ?_ ?_ ?_
  · exact (single_sweep hh cy hw wj cv (cx.v_one hf)
      (fun q hq => s.jv ((loc.der _) q hq)) v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (bound s.j s.i) (N_nonneg ..)) (by norm_num))
  · exact (hw.interp cy wj hf).trans (mul_le_mul_of_nonneg_left
      (bound s.j s.j) (N_nonneg ..))
  · exact (hw.interp cx wi hf).trans (mul_le_mul_of_nonneg_left
      (bound s.i s.i) (N_nonneg ..))

end Slice

end

/-!
# Angular interpolation

Uses `Slice.double` (angular Sobolev by two integrations by parts). A
third rotation sweeps radially. We can use it to control the remaining
radial density; or, in a product estimate, we can ask for the radial
estimate on the *other* factor.
-/

open Real MeasureTheory
open scoped ContDiff

lemma level_nonneg {R : ℝ} (hR : 0 < R) (g) : 0 ≤ level R g := by
  unfold level
  have nn (f : S3 → ℂ) : 0 ≤ lpNorm f 2 area3 := lpNorm_nonneg
  exact mul_nonneg (nn _) (add_nonneg (Finset.sum_nonneg fun _ _ => nn _)
    (div_nonneg (nn _) hR.le))

lemma levelY_nonneg (c R f) : 0 ≤ levelY c R f :=
  mul_nonneg lpNorm_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => lpNorm_nonneg)

namespace Slice

/-! ## The radial estimate -/

def amp (x : ℝ) := 2000000 * (x / (1+x^2))
def slope (x : ℝ) := 2000000 * ((1-x^2)/(1+x^2)^2)

lemma amp_bound (x) : |amp x| ≤ 2000000 := by
  have h : |x / (1+x^2)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> rarith [sq_nonneg (x+1/2), sq_nonneg (x-1/2)]
  rw [amp, abs_mul, abs_of_pos (by norm_num)]
  rarith [h]

lemma slope_bound (x) : |slope x| ≤ 2000000 := by
  have h : |(1-x^2)/(1+x^2)^2| ≤ 1 := by
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> rarith [sq_nonneg x, sq_nonneg (x^2)]
  rw [slope, abs_mul, abs_of_pos (by norm_num)]
  rarith [h]

lemma amp_diff : ContDiff ℝ 1 amp := by
  unfold amp; fun_prop (disch := intro; positivity)

lemma amp_der (x) : HasDerivAt amp (slope x) x := by
  have d := (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).const_add 1)
    (by dsimp; positivity)
  convert d.const_mul 2000000 using 1
  · rfl
  all_goals first | rfl | simp [slope]; rarith

variable {c : ESU} {R : ℝ} (s : Slice c R)

def D := vder s.W s.b

lemma cm_b1 : Cm S3 1 s.b := s.cm_b.of_le (by simp)

lemma cm_D : Cm S3 1 s.D :=
  s.rot.v_cm s.cm_b (by simp) (by decide)

def ρ (q : S3) := amp (s.D q) * s.D q

lemma ρ_eq (q) : s.ρ q = 2000000 * (s.D q)^2 / (1+(s.D q)^2) := by
  unfold ρ amp; rarith

lemma ρ_here {q} (hq : Here c R q) : 1 ≤ s.ρ q := by
  rw [ρ_eq, le_div_iff₀ (by positivity)]
  have h : 1/1000 ≤ |s.D q| := s.speed hq
  rarith [pow_le_pow_left₀ (by norm_num) h 2, sq_abs (s.D q)]

lemma wρ : Weight s.ρ :=
  ⟨(amp_diff.continuous.comp s.cm_D.continuous).mul s.cm_D.continuous,
    fun q => by rw [ρ_eq]; positivity⟩

def band (h : ℝ) (q : S3) := bell h (s.b q) s.b

lemma wt {h} (hh : 0 < h) (q) : Weight (s.band h q) := bellWt hh _ s.cm_b.continuous

lemma probe (hR : 0 < R) (h q) :
    ∃ a b : S3 → ℝ, VD s.W a b ∧ (∀ x, |a x| ≤ 4000000) ∧
      ∀ x, s.band h q x * s.ρ x ≤ b x + 4000000/R := by
  have u : VD s.W s.b s.D := ⟨s.cm_b1, fun _ => rfl⟩
  have v : VD s.W s.D (vder s.W s.D) := ⟨s.cm_D, fun _ => rfl⟩
  refine ⟨_, _, (u.primitiveD h (s.b q)).mul (v.comp _ _ amp_diff amp_der),
    fun x => ?_, fun x => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (prim_bound ..) (amp_bound ..) (abs_nonneg _) zero_le_two).trans
      (by norm_num)
  · have d1 : |vder s.W s.D x| ≤ 1/R := (le_div_iff₀' hR).mpr (s.second x)
    have d2 := mul_le_mul (prim_bound h (s.b q) (s.b x))
      (mul_le_mul (slope_bound (s.D x)) d1 (abs_nonneg _) (by norm_num))
      (by positivity) zero_le_two
    rw [← abs_mul, ← abs_mul] at d2
    unfold band bell ρ
    rarith [(abs_le.mp d2).1]

lemma vert_bound {g : S3 → ℂ} (hg : Cm S3 1 g) :
    N 1 (vder s.W g) ≤ 2 * ∑ j, lpNorm (Qderiv j g) 2 area3 := by
  simp_rw [← N_lp (Qderiv_cont hg _)]
  refine Weight.one.envelope (s.rot.v_cont hg) (Qderiv_cont hg) _ zero_le_two fun q => ?_
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((coord_le _ _).trans (s.small q)) (norm_nonneg _)

lemma radial (hR : 0 < R) {h} (hh : 0 < h) (q)
    {g : S3 → ℂ} (hg : Cm S3 1 g) :
    N (s.band h q * s.ρ) g ^ 2 ≤ 4000^2 * level R g := by
  obtain ⟨a,b,d,m,k⟩ := s.probe hR h q
  have cb : Continuous b := by rw [← funext d.eqn]; exact s.rot.v_cont d.cm
  have e := Weight.one.sweep s.rot d 4000000 (by norm_num)
    (fun x => by rw [mul_one]; exact m x) hg
  have i : Integrable (fun q => b q * ‖g q‖ ^ 2) area3 :=
    int3 (cb.mul (hg.continuous.norm.pow 2))
  have w : Weight (s.band h q * s.ρ) := (s.wt hh q).mul s.wρ
  let L := N (fun _ => 1) g
  apply le_trans (b := 2*4000000 * (L * N 1 (vder s.W g)) + 4000000/R * L^2)
  · refine le_trans ?_ (add_le_add_left e _)
    have j := (Weight.one.sq_Int hg.continuous).const_mul (4000000/R)
    unfold L
    rw [w.sq, Weight.one.sq, ← integral_const_mul, ← integral_add i j]
    refine integral_mono (w.sq_Int hg.continuous) (i.add j) fun x => ?_
    simp only [Pi.mul_apply, one_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (k x) (sq_nonneg _)
  · rw [level, ← N_lp hg.continuous]
    change _ ≤ _ * (L * (_ + L/R))
    have hL : 0 ≤ L := N_nonneg ..
    rarith [mul_le_mul_of_nonneg_left (s.vert_bound hg) hL,
      div_nonneg (sq_nonneg L) hR.le]

def rootMass (R : ℝ) (g) := 4000 * √(level R g)

lemma mass_pos (R g) : 0 ≤ rootMass R g := by unfold rootMass; positivity

lemma mass_sq (hR : 0 < R) (g) : rootMass R g ^ 2 = 4000^2 * level R g := by
  rw [rootMass, mul_pow, sq_sqrt (level_nonneg hR g)]

lemma radial' (hR : 0 < R) {h} (hh : 0 < h) (q)
    {g} (hg : Cm S3 1 g) :
    N (s.band h q * s.ρ) g ≤ rootMass R g :=
  le_of_sq_le_sq ((s.radial hR hh q hg).trans (mass_sq hR _).ge) (mass_pos ..)

/-! ## Weighted angular ball estimate -/

variable {f : S3 → ℂ}

def bend (c : ESU) (R : ℝ) (f : S3 → ℂ) (k : Fin 3 × Fin 3) : S3 → ℂ :=
  turn c R k.1 (turn c R k.2 f)

lemma bend_cont (hf : Cm S3 2 f) (k) : Continuous (bend c R f k) :=
  (yRot ..).v_cont ((yRot ..).v_one hf)

lemma y_sum (hf : Cm S3 2 f) :
    levelY c R f = N (fun _ => 1) f * ∑ k, N (fun _ => 1) (bend c R f k) := by
  simp_rw [N_lp hf.continuous, N_lp (bend_cont hf _), Fintype.sum_prod_type]
  rfl

def Covers (c R) (f) (w) (B) := ∀ k, N w (bend c R f k) ≤ B

lemma Covers.nonneg {w B} (h : Covers c R f w B) : 0 ≤ B :=
  (N_nonneg ..).trans (h (0,0))

lemma Covers.sum (w) : Covers c R f w (∑ k, N w (bend c R f k)) :=
  fun k => Finset.single_le_sum (f := fun k => N w (bend c R f k))
    (fun _ _ => N_nonneg ..) (Finset.mem_univ k)

lemma ball_weight (hR : 0 < R) (hf : Cm S3 2 f) (loc : LocalF c R f)
    {w} (hw : Weight w)
    (wi : VD (Y c R s.i) w (fun _ => 0)) (wj : VD (Y c R s.j) w (fun _ => 0))
    {B} (cov : Covers c R f w B) {h} (hh : 0 < h) (q) :
    R^2 * ∫ x in Metric.closedBall q h, w x * ‖f x‖^2 ∂area3 ≤
      64000000 * h^2 * (N w f * B) := by
  let z := w * bell h (s.v q) s.v * bell h (s.u q) s.u
  have wz : Weight z := (hw.mul (bellWt hh _ s.cm_v.continuous)).mul
    (bellWt hh _ s.cm_u.continuous)
  have a : (R/1000)^2 * N z f ^ 2 ≤ 16 * (N w f * B) :=
    s.double hR hh hw wi wj hf loc (fun i j => cov (i,j)) _ _
  refine le_trans (b := R^2 * ((2*h)^2 * N z f ^ 2)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [wz.sq, ← integral_const_mul]
    have ix := ((wz.sq_Int hf.continuous).const_mul ((2*h)^2))
    refine le_trans (setIntegral_mono_on (hw.sq_Int hf.continuous).integrableOn
      ix.integrableOn measurableSet_closedBall (fun x hx => ?_))
      (setIntegral_le_integral ix (.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (wz.pos x) (sq_nonneg _))))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← inv_mul_le_iff₀ (by positivity), ← inv_pow, sq, mul_comm _ (w x), ← mul_assoc]
    have p := hw.pos x
    have kv := kernel_lo hh ((s.dv x q).trans hx)
    exact mul_le_mul (mul_le_mul_of_nonneg_left kv p)
      (kernel_lo hh ((s.du x q).trans hx)) (by positivity)
      (mul_nonneg p ((by positivity : 0 ≤ (2*h)⁻¹).trans kv))
  · rarith [mul_le_mul_of_nonneg_left a (sq_nonneg (2*h))]

lemma ball_est (edge : Edge c R) (hf : Cm S3 2 f) (loc : LocalF c R f)
    {C : ℝ} (hc : 64000000 ≤ C) (q) (h) (hh : 0 < h) :
    ∫ x in Metric.closedBall q h, ‖f x‖^2 ∂area3 ≤ C * (h/R)^2 * levelY c R f := by
  obtain ⟨s⟩ := exists_slice edge
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀' (pow_pos edge.pos 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (levelY_nonneg ..))
  rw [y_sum hf]
  simpa only [one_mul] using s.ball_weight edge.pos hf loc Weight.one
    (VD.const _) (VD.const _) (Covers.sum _) hh q

/-! ## Approximate trace at a point -/

structure Volume (d : ℝ) : Prop where
  pos : 0 < d
  lower (q : S3) {r : ℝ} : 0 < r → r ≤ 1 → d*r^3 ≤ area3.real (Metric.closedBall q r)

lemma volume : ∃ d, Volume d := by
  refine ⟨1 / 4, by norm_num, fun q r p h => ?_⟩
  rw [one_div_mul_eq_div]
  exact (S3.area_closedBall q p.le h).1

def fee (d : ℝ) := 200 * 64000000 / d

lemma fee_pos {d} (h : Volume d) : 0 < fee d := div_pos (by norm_num) h.pos

variable {d : ℝ}

def bill (R d : ℝ) := fee d / R^2

lemma bill_pos (hR : 0 < R) (hd : Volume d) : 0 < bill R d :=
  div_pos (fee_pos hd) (pow_pos hR _)

lemma trace (edge : Edge c R) (vol : Volume d)
    (hf : Cm S3 2 f) (loc : LocalF c R f) (ε : ℝ) (he : 0 < ε) :
    ∃ h > 0, ∀ q B, Covers c R f (s.band h q) B →
      ‖f q‖^2 - ε ≤ bill R d * (N (s.band h q) f * B) := by
  obtain ⟨δ,hδ,g⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hf.continuous.norm.pow 2)) ε he
  let r := min R (δ/2)
  have hr : 0 < r := lt_min edge.pos (by positivity)
  have le : r ≤ R := min_le_left ..
  let h := 100*r
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h, hh, fun q B cov => ?_⟩
  let n := ‖f q‖^2 - ε
  let w := s.band h q
  by_cases hn : n ≤ 0
  · exact hn.trans (mul_nonneg (bill_pos edge.pos vol).le (mul_nonneg (N_nonneg ..) cov.nonneg))
  have hp : Here c R q := loc q (fun e => hn (by unfold n; simpa [e] using he.le))
  have wt : Weight w := s.wt hh q
  have di : VD (Y c R s.i) s.b _ := ⟨s.cm_b1, s.bu⟩
  have dj : VD (Y c R s.j) s.b _ := ⟨s.cm_b1, s.bv⟩
  have lo : d*r^3*n ≤ (2*h) * ∫ x in Metric.closedBall q r, w x * ‖f x‖^2 ∂area3 := by
    refine (mul_le_mul_of_nonneg_right (vol.lower q hr (le.trans edge.top))
      (le_of_not_ge hn)).trans ?_
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_const_mul]
    refine setIntegral_mono_on (integrable_const n)
      ((wt.sq_Int hf.continuous).const_mul _).integrableOn measurableSet_closedBall fun x hx => ?_
    have qr : dist q x ≤ r := (dist_comm q x).le.trans hx
    have e := g (qr.trans_lt ((min_le_right ..).trans_lt (half_lt_self hδ)))
    have b : |s.b x - s.b q| ≤ h := (abs_sub_comm ..).le.trans ((s.db hp (qr.trans le)).trans
      (mul_le_mul_of_nonneg_left qr (by norm_num)))
    rw [Real.dist_eq] at e
    refine le_trans (b := ‖f x‖^2) ?_ ?_
    · exact sub_le_comm.mp ((le_abs_self _).trans e.le)
    · rw [← inv_mul_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right (kernel_lo hh b) (sq_nonneg _)
  have hi := s.ball_weight edge.pos hf loc wt
    (di.bell_null ..) (dj.bell_null ..) cov hr q
  change n ≤ bill R d * (N w f * B)
  rw [bill, fee, ← div_mul_eq_div_div]
  rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos vol.pos (pow_pos edge.pos _))]
  apply le_of_mul_le_mul_left _ (pow_pos hr 3)
  have lt := mul_le_mul_of_nonneg_left lo (sq_nonneg R)
  have rt := mul_le_mul_of_nonneg_left hi hr.le
  dsimp only [h] at lt
  rarith [lt,rt]

/-! ## Envelope version -/

lemma liftρ {w} (h : Weight w) (hf : Continuous f) (loc : LocalF c R f) :
    N w f ≤ N (w * s.ρ) f := by
  have m : Weight (w * s.ρ) := h.mul s.wρ
  refine le_of_sq_le_sq ?_ (N_nonneg ..)
  rw [h.sq, m.sq]
  refine integral_mono (h.sq_Int hf) (m.sq_Int hf) fun q => ?_
  by_cases e : f q = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (h.pos q) (s.ρ_here (loc q e))) (sq_nonneg _)

def subtotal (d : ℝ) := fee d * 4000^2

lemma point_est (edge : Edge c R) (vol : Volume d)
    (hf : Cm S3 2 f) (loc : LocalF c R f)
    {C : ℝ} (hc : subtotal d ^ 2 ≤ C)
    {ι : Type} [Fintype ι] (g : ι → S3 → ℂ) (hg : ∀ i, Cm S3 1 (g i))
    (dom : ∀ k x, ‖bend c R f k x‖ ≤ ∑ i, ‖g i x‖)
    (q : S3) :
    ‖f q‖ ^ 4 ≤ C / R^4 * level R f * (∑ i, √(level R (g i)))^2 := by
  obtain ⟨s⟩ := exists_slice edge
  have b := (bill_pos edge.pos vol).le
  have lt : ‖f q‖^2 ≤ bill R d * (rootMass R f * ∑ i, rootMass R (g i)) := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨h, hh, T⟩ := s.trace edge vol hf loc ε he
    have w := s.wt hh q
    have z : Weight (s.band h q * s.ρ) := w.mul s.wρ
    have cov : Covers c R f (s.band h q) (∑ i, rootMass R (g i)) := by
      intro k
      refine (s.liftρ w (bend_cont hf k) ((loc.der _).der _)).trans ?_
      refine le_trans (z.envelope (bend_cont hf k) (fun i => (hg i).continuous) 1 zero_le_one
        (by simpa only [one_mul] using dom k)) ?_
      rw [one_mul]
      exact Finset.sum_le_sum fun i _ => s.radial' edge.pos hh q (hg i)
    rw [← sub_le_iff_le_add]
    exact (T q _ cov).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((s.liftρ w hf.continuous loc).trans (s.radial' edge.pos hh q (hf.of_le (by decide))))
      cov.nonneg) b)
  rw [show 4 = 2*2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) lt 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hc (pow_nonneg edge.pos.le (2*2))) (level_nonneg edge.pos f))
    (sq_nonneg _))
  rw [mul_pow, mul_pow, mass_sq edge.pos, subtotal]
  simp only [rootMass, ← Finset.mul_sum, bill]
  rw [div_pow, pow_mul]
  rarith

/-! ## Product estimate: testing the band mass in the radial variable -/

variable {g : S3 → ℂ}

def massFn (h : ℝ) (f : S3 → ℂ) (q) := N (s.band h q) f

lemma band_cont (h) : Continuous (Function.uncurry (s.band h)) :=
  (cm_kernel h).continuous.comp
    ((s.cm_b.continuous.comp continuous_snd).sub (s.cm_b.continuous.comp continuous_fst))

lemma band_swap (h q x) : s.band h q x = s.band h x q := by
  unfold band bell
  rw [← kernel_neg, neg_sub]

lemma mass_cont (h) (hf : Continuous f) : Continuous (s.massFn h f) := by
  unfold massFn N
  apply Continuous.sqrt
  rw [← Measure.restrict_univ (μ := area3)]
  exact continuous_parametric_integral_of_continuous
    ((s.band_cont h).mul ((hf.comp continuous_snd).norm.pow 2)) isCompact_univ

def test (g : S3 → ℂ) (q) := s.ρ q * ‖g q‖^2

lemma test_wt (hg : Continuous g) : Weight (s.test g) :=
  ⟨s.wρ.cont.mul (hg.norm.pow 2), fun q => mul_nonneg (s.wρ.pos q) (sq_nonneg _)⟩

lemma test_norm (hR : 0 < R) {h} (hh : 0 < h)
    (hg : Cm S3 1 g) (hf : Continuous f) :
    N (s.test g) (s.massFn h f) ≤ rootMass R g * N (fun _ => 1) f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (mass_pos ..) (N_nonneg ..))
  have w := s.test_wt hg.continuous
  have c : Continuous (Function.uncurry fun q x => s.test g q * (s.band h q x * ‖f x‖^2)) :=
    (w.cont.comp continuous_fst).mul
      ((s.band_cont h).mul ((hf.comp continuous_snd).norm.pow 2))
  have i := c.integrable_of_hasCompactSupport (μ := area3.prod area3) (.of_compactSpace _)
  rw [w.sq, mul_pow]
  simp_rw [massFn, Real.norm_eq_abs, sq_abs, (s.wt hh _).sq, ← integral_const_mul]
  rw [integral_integral_swap i, Weight.one.sq, ← integral_const_mul]
  apply integral_mono i.integral_prod_right ((Weight.one.sq_Int hf).const_mul _)
  intro x
  dsimp only [Function.uncurry_apply_pair]
  rw [one_mul]
  have e := s.radial' hR hh x hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (N_nonneg ..) e 2) (sq_nonneg _))
  have wx : Weight (s.band h x * s.ρ) := (s.wt hh x).mul s.wρ
  rw [wx.sq, ← integral_mul_const]
  refine le_of_eq (integral_congr_ae (.of_forall fun q => ?_))
  dsimp only [test, Pi.mul_apply]
  rw [band_swap]
  rarith

open Filter Topology

lemma integrated (edge : Edge c R) (vol : Volume d)
    (hf : Cm S3 2 f) (loc : LocalF c R f) (hg : Cm S3 1 g) :
    ∫ q, s.test g q * ‖f q‖^2 ∂area3 ≤
      bill R d * (rootMass R g ^ 2 * levelY c R f) := by
  have b := (bill_pos edge.pos vol).le
  have w := s.test_wt hg.continuous
  have l : Tendsto (fun ε : ℝ => (∫ q, s.test g q * ‖f q‖^2 ∂area3) -
        (∫ q, s.test g q ∂area3) * ε) (𝓝[>] 0) (𝓝 (∫ q, s.test g q * ‖f q‖^2 ∂area3)) := by
    have t : Tendsto (fun ε : ℝ => (∫ q, s.test g q ∂area3) * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul
        (∫ q, s.test g q ∂area3)
    simpa using t.const_sub (∫ q, s.test g q * ‖f q‖^2 ∂area3)
  apply le_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨h, hh, T⟩ := s.trace edge vol hf loc ε he
  let m := s.massFn h f
  let k j := s.massFn h (bend c R f j)
  let M q := ∑ j, k j q
  have cm : Continuous m := s.mass_cont h hf.continuous
  have ck j : Continuous (k j) := s.mass_cont h (bend_cont hf _)
  have cM : Continuous M := continuous_finsetSum _ (fun j _ => ck j)
  have t := mul_le_mul_of_nonneg_left (w.cs cm cM) b
  refine le_trans ?_ (t.trans (mul_le_mul_of_nonneg_left ?_ b))
  · have i := w.sq_Int hf.continuous
    have j := (int3 w.cont).mul_const ε
    rw [← integral_mul_const, ← integral_sub i j, ← integral_const_mul]
    apply integral_mono (i.sub j) ((w.cr_Int cm cM).const_mul _)
    intro q; dsimp only [Pi.sub_apply]
    rw [← mul_sub, mul_left_comm (bill ..)]
    apply mul_le_mul_of_nonneg_left _ (w.pos q)
    rw [Real.norm_of_nonneg (show 0 ≤ m q from N_nonneg ..),
      Real.norm_of_nonneg (show 0 ≤ M q from Finset.sum_nonneg fun _ _ => N_nonneg ..)]
    exact T q (M q) (Covers.sum _)
  · rw [y_sum hf, sq, mul_mul_mul_comm]
    refine mul_le_mul (s.test_norm edge.pos hh hg hf.continuous) ?_
      (N_nonneg ..) (mul_nonneg (mass_pos ..) (N_nonneg ..))
    refine (w.envelope cM ck 1 zero_le_one (fun q => ?_)).trans ?_
    · rw [one_mul]
      exact norm_sum_le ..
    · rw [one_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => s.test_norm edge.pos hh hg (bend_cont hf j)

lemma pair_est (edge : Edge c R) (vol : Volume d)
    (hf : Cm S3 2 f) (loc : LocalF c R f)
    {C} (hc : subtotal d ≤ C)
    (g : S3 → ℂ) (hg : Cm S3 1 g) :
    ∫ q, ‖f q‖^2 * ‖g q‖^2 ∂area3 ≤ C/R^2 * levelY c R f * level R g := by
  obtain ⟨s⟩ := exists_slice edge
  refine le_trans ?_ ((s.integrated edge vol hf loc hg).trans ?_)
  · apply integral_mono (int3 ((hf.continuous.norm.pow 2).mul (hg.continuous.norm.pow 2)))
      ((s.test_wt hg.continuous).sq_Int hf.continuous)
    intro q
    dsimp only [test]
    by_cases e : f q = 0
    · simp [e]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _)
        (s.ρ_here (loc q e))) (sq_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc (sq_nonneg _)) (levelY_nonneg ..))
      (level_nonneg edge.pos _))
    rw [mass_sq edge.pos, bill, subtotal]
    rarith

end Slice

theorem makeAngular : Angular where
  est := by
    obtain ⟨d,v⟩ := Slice.volume
    let a := Slice.subtotal d
    refine ⟨max 64000000 (max a (a^2)), lt_max_of_lt_left (by norm_num), ?_⟩
    intro c R edge f hf loc
    refine ⟨Slice.pair_est edge v hf loc (le_max_of_le_right (le_max_left ..)),
      Slice.ball_est edge hf loc (le_max_left ..), ?_⟩
    exact fun g hg dom => Slice.point_est edge v hf loc
      (le_max_of_le_right (le_max_right ..)) g hg (fun k => dom k.1 k.2)
  coeff := yCoeff
  cm c R i := (yRot c R i).cm
  cost := costY
  div c R i q := Finset.sum_eq_zero fun j _ => (yRot c R i).flat j q
  integral c R i _ hf := (yRot c R i).ibp hf
  perp := yPerp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeAngular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
