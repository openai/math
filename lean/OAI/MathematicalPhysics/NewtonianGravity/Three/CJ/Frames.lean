module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CJExpansion
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Analytic prefix frames (§CJ)

Local calculations for interpreting routes. A frame maps (base, offset)
to ideal state at an instant of the program. Control is by:

* a bound on a complex ball around the successful input;
* extra room in the pad at its center;
* a determinant lower bound there.

`Good` has a small *level*, the cost in these estimates. It increases
by 1 for a sensor and 2 for a lifted operation. We do **not** incur this
over long words. Each frame we need has its own description of level ≤ 5:

* lift from origin to a cell with offset and maybe reorient by a linear
  symplectic map (`anchor`, level 2);
* optionally a sensor;
* an arbitrary Baker prefix lift.

We also control local defects at Baker ghost steps via the tiny shift
bound. These estimates make no reference to the packet recipe or the
measurement construction itself.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

open Filter Metric Set
open scoped FastNormed

/-! ## Jacobian facts -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jac (f : E → E) (x : E) : ℝ := |(fderiv ℝ f x).det|

theorem jac_id (x : E) : jac id x = 1 := by
  rw [jac, fderiv_id]
  exact (congrArg abs (LinearMap.det_id)).trans abs_one

theorem jac_comp {x : E} {f g : E → E}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jac (g ∘ f) x = jac g (f x) * jac f x := by
  rw [jac, jac, jac, fderiv_comp x hg hf, ← abs_mul]
  exact congrArg abs (LinearMap.det_comp _ _)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open LinearMap Matrix Module

theorem det_upper (L : E × F →ₗ[ℝ] E × F) (A : E →ₗ[ℝ] E) (D : F →ₗ[ℝ] F)
    (ha : ∀ v, (L (v, 0)).1 = A v) (hc : ∀ v, (L (v, 0)).2 = 0)
    (hd : ∀ w, (L (0, w)).2 = D w) :
    L.det = A.det * D.det := by
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ F
  let F₀ := LinearMap.toMatrix (b.prod c) (b.prod c) L
  rw [← LinearMap.det_toMatrix (b.prod c), ← LinearMap.det_toMatrix b A,
    ← LinearMap.det_toMatrix c D, ← Matrix.det_fromBlocks_zero₂₁ _ F₀.toBlocks₁₂]
  refine congrArg Matrix.det (Matrix.ext ?_)
  rintro (i | i) (j | j)
  case inl.inr => rfl
  all_goals
    simp only [toMatrix_apply, Basis.prod_apply, coe_inl, coe_inr,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Basis.prod_repr_inl, Basis.prod_repr_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      ha, hc, hd, map_zero, Finsupp.coe_zero, Pi.zero_apply, Matrix.zero_apply]

theorem jac_upper (f : E × F → E) (g : F → F) (x : E × F)
    (h : DifferentiableAt ℝ (fun y => (f y, g y.2)) x) :
    jac (fun y => (f y, g y.2)) x = jac (fun b => f (b, x.2)) x.1 * jac g x.2 := by
  have hl := h.hasFDerivAt.comp (f := fun e => (e, x.2)) x.1 (hasFDerivAt_prodMk_left x.1 x.2)
  have hr := h.hasFDerivAt.comp (f := fun z => (x.1, z)) x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  unfold jac
  rw [← abs_mul]
  refine congrArg abs (det_upper _ _ _ ?_ ?_ ?_)
  · exact fun v => DFunLike.congr_fun hl.fst.fderiv.symm v
  · exact fun v => DFunLike.congr_fun (hl.snd.unique (hasFDerivAt_const (g x.2) x.1)) v
  · exact fun v => DFunLike.congr_fun hr.snd.fderiv.symm v

end

/-- Condition on dimension constants. -/
def DetSafe (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℝ) : Prop :=
  ∀ L : E →L[ℝ] E, ‖L - .id ℝ E‖ ≤ H⁻¹ → (1 : ℝ) / 2 ≤ |L.det|

theorem eventually_detSafe (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ᶠ H in atTop, DetSafe E H := by
  let I := ContinuousLinearMap.id ℝ E
  have hi : (1 : ℝ) / 2 < |I.det| := by
    rw [show I.det = 1 from LinearMap.det_id]
    norm_num
  have ev := ContinuousLinearMap.continuous_det.abs.continuousAt.eventually (lt_mem_nhds hi)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ev
  filter_upwards [tendsto_inv_atTop_zero (gt_mem_nhds hr)] with H hH
  intro L hL
  have hm : L ∈ ball I r :=
    (dist_eq_norm ..).trans_lt (hL.trans_lt hH)
  exact le_of_lt (h hm)

theorem DetSafe.rel {H ε : ℝ} (h : DetSafe E H) (hH : 0 < H)
    (hε : ε ≤ H⁻¹ * H⁻¹) {f : E → E} {x}
    (hf : ABound H⁻¹ (f - id) x ε) : DifferentiableAt ℝ f x ∧ 1 / 2 ≤ jac f x := by
  have hp := inv_pos.mpr hH
  have hd := ((hf.analyticAt hp).differentiableAt).add
    (show DifferentiableAt ℝ id x from differentiableAt_id)
  rw [sub_add_cancel] at hd
  have hnorm := hf.norm_fderiv_le hp
  rw [fderiv_sub hd differentiableAt_id, fderiv_id] at hnorm
  exact ⟨hd, h _ (hnorm.trans ((div_le_iff₀ hp).mpr hε))⟩

/-! ## Setting -/

variable {d : ℕ}

def area (d : ℕ) : Pairs d ℝ →L[ℝ] Pairs d ℝ →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • Pairs.bracketCLM d ℝ

theorem area_apply (u z : Pairs d ℝ) :
    area d u z = Pairs.bracket u z / 2 :=
  (div_eq_inv_mul ..).symm

def Board.size (B : Board d) : ℝ := (2 : ℝ) ^ B.side

/-- Radius at level `i`. -/
def rad (M : ℝ) (i : ℕ) : ℝ := ((M ^ 3)⁻¹) ^ i

/-- Numerical hypotheses for the local frame arguments. -/
structure Sized (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Board d) (r : Bounds) (R : Allowance) (N : ℕ) (M : ℝ) : Prop where
  dim : 2 ≤ d
  ready : B.Ready
  safe_base : DetSafe E r.H
  safe : DetSafe (State d E) r.H
  tall : 1024 ≤ r.H
  large : r.H ≤ M
  one_le : (1 : ℝ) ≤ N
  scope : N * B.size + 1 ≤ R.reach
  reach : R.reach ≤ r.H / 16
  area : ‖area d‖ * B.size ≤ r.H / 16
  bound : R.bound ≤ r.H / 16
  tube : M⁻¹ ≤ R.tube
  error : 0 ≤ R.error
  tiny : R.error ≤ r.H⁻¹ / 4
  eps : 0 ≤ r.eps
  gap : R.gap ≤ r.digitMargin
  digit : 0 ≤ r.digitMargin
  mesh : 4 * r.H * r.H * B.grid.mesh ≤ r.binMargin
  bin : r.binMargin ≤ 1

/-- Work at one successful input. -/
structure Scene (d : ℕ) [NeZero d] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : Board d
  r : Bounds
  R : Allowance
  N : ℕ
  M : ℝ
  size : Sized E B r R N M
  x : State d E
  m : Model d E
  reg : m.Regular r.H B.count x.1
  margins : Margins B m r.binMargin r.digitMargin x.1 x.2

namespace Scene

variable [NeZero d] (s : Scene d E)

local notation "H" => s.r.H

def η : ℝ := (H ^ 10)⁻¹

theorem pos : 0 < H := by est [s.size.tall]

theorem big : 1 ≤ s.M := by est [s.size.tall, s.size.large]

theorem inv_pos : 0 < s.M⁻¹ := by est [s.big]

theorem hi : 0 < H⁻¹ := by est [s.pos]

theorem rad_pos (i) : 0 < rad s.M i :=
  pow_pos (by est [s.big]) _

theorem rad_anti : Antitone (rad s.M) := by
  have hn : 0 ≤ (s.M ^ 3)⁻¹ := by est [s.big]
  have hu : (s.M ^ 3)⁻¹ ≤ 1 := by est [s.big]
  exact fun _ _ h => pow_le_pow_of_le_one hn hu h

theorem η_small : s.η ≤ H⁻¹ * H⁻¹ := by
  have hone : 1 ≤ H := by est [s.size.tall]
  rw [η, ← sq, inv_pow]
  exact inv_anti₀ (pow_pos s.pos _) (pow_le_pow_right₀ hone (by decide))

theorem η_nonneg : 0 ≤ s.η :=
  inv_nonneg_of_nonneg (pow_nonneg s.pos.le _)

theorem η_le : s.η ≤ H⁻¹ / 64 := by
  est [s.η_small, s.size.tall]

theorem η_one : s.η ≤ 1 := by est [s.η_le, s.size.tall]

theorem inv_le : s.M⁻¹ ≤ H⁻¹ := by est [s.pos, s.size.large]

theorem board_size : 1024 ≤ s.B.size :=
  show (1024 : ℝ) ≤ s.B.size from ((by norm_num : (1024 : ℝ) = 2 ^ 10)).trans_le
    (pow_le_pow_right₀ (by norm_num) s.size.ready.side)

theorem center_norm (l : s.B.Cell) : ‖s.B.padded.center l‖ ≤ s.B.size / 2 :=
  s.B.norm_padded_center ((by decide : 0 < 10).trans_le s.size.ready.side) l

theorem mesh_pos : 0 < s.B.grid.mesh := s.B.grid.mesh_pos

theorem mesh_le_one : s.B.grid.mesh ≤ 1 :=
  (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem offset_lt_half : ‖s.x.2‖ < s.B.grid.mesh / 2 :=
  s.margins.offset.trans_le (sub_le_self _ s.size.digit)

theorem offset_le_one : ‖s.x.2‖ ≤ 1 := by est [s.offset_lt_half, s.mesh_le_one]

theorem norm_x : ‖s.x‖ ≤ H :=
  max_le s.reg.size (s.offset_le_one.trans (by est [s.size.tall]))

/-- Pay one level to shrink analytic variation. -/
theorem shrink {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : State d E → Z} {i} (hf : ABound (rad s.M i) f s.x (4 * H)) :
    ABound (rad s.M (i + 1)) (fun y => f y - f s.x) s.x (s.M⁻¹ / 4) := by
  refine (hf.variation (s.rad_anti (Nat.le_succ i))).mono ?_
  rw [show rad s.M (i + 1) = rad s.M i * (s.M ^ 3)⁻¹ from pow_succ ..,
      mul_left_comm, mul_div_cancel_left₀ _ (s.rad_pos i).ne']
  est [s.size.tall, s.size.large]

/-! ## Good frames -/

abbrev Frame (d : ℕ) (E : Type) := State d E → State d E

structure Good (i : ℕ) (F : Frame d E) : Prop where
  bound : ABound (rad s.M i) F s.x (2 * H + i)
  base : dist (F s.x).1 s.x.1 ≤ i * s.η
  virtual : ‖(F s.x).2‖ ≤ H / 16 + i
  det : (1 / 2) ^ i ≤ jac F s.x

theorem good_id : s.Good 0 id where
  bound := ABound.id.mono (by
    rw [rad, pow_zero, Nat.cast_zero]
    est [s.norm_x, s.size.tall])
  base := by simp
  virtual := s.offset_le_one.trans (by est [s.size.tall])
  det := by rw [pow_zero, jac_id]

namespace Good

variable {s} {F : Frame d E} {i : ℕ}

theorem mono (h : s.Good i F) {j} (le : i ≤ j) : s.Good j F where
  bound := (h.bound.shrink (s.rad_anti le)).mono (by gcongr)
  base := h.base.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) s.η_nonneg)
  virtual := h.virtual.trans (by gcongr)
  det := (pow_le_pow_of_le_one (by norm_num) (by norm_num) le).trans h.det

private theorem budget (s : Scene d E) {i : ℕ} (hi : i ≤ 6) :
    2 * s.r.H + i ≤ 4 * s.r.H := by
  have : (i : ℝ) ≤ 6 := by exact_mod_cast hi
  est [this, s.size.tall]

theorem diff (h : s.Good i F) : DifferentiableAt ℝ F s.x :=
  (h.bound.analyticAt (s.rad_pos i)).differentiableAt

theorem variation (h : s.Good i F) (hi : i ≤ 6) :
    ABound (rad s.M (i + 1)) (fun y => F y - F s.x) s.x (s.M⁻¹ / 4) :=
  s.shrink (h.bound.mono (budget s hi))

theorem pad_of_close (h : s.Good i F) (hi : i ≤ 6) {z}
    (hz : dist z (F s.x) ≤ H⁻¹ / 2) : z ∈ pad H s.x.1 := by
  obtain ⟨ha, hb⟩ := max_le_iff.mp hz
  constructor
  · refine (dist_triangle ..).trans ((add_le_add ha (h.mono hi).base).trans ?_)
    rw [Nat.cast_ofNat]
    est [s.hi, s.η_le]
  · refine (norm_le_norm_add_norm_sub (F s.x).2 z.2).trans ?_
    rw [← dist_eq_norm, dist_comm]
    refine (add_le_add (h.mono hi).virtual hb).trans ?_
    rw [Nat.cast_ofNat]
    est [s.size.tall]

theorem pad_ball (h : s.Good i F) (hi : i ≤ 6) {y}
    (hy : y ∈ ball s.x (rad s.M (i + 1))) : F y ∈ pad H s.x.1 := by
  apply h.pad_of_close hi
  rw [dist_eq_norm]
  exact ((h.variation hi).bound _ hy).trans (by est [s.inv_le, s.hi])

theorem mem (h : s.Good i F) (hi : i ≤ 6) : F s.x ∈ pad H s.x.1 :=
  h.pad_ball hi (mem_ball_self (s.rad_pos _))

end Good

/-! ## Positive sensor step -/

theorem sensor_est {j} (hj : j < s.B.count) {z} (hz : z ∈ pad H s.x.1) :
    ABound H⁻¹ (s.m.M j true - id) z s.η :=
  s.reg.sensor_est hj hz

theorem sensor_dist {j} (hj : j < s.B.count) {z} (hz : z ∈ pad H s.x.1) :
    dist (s.m.M j true z) z ≤ s.η :=
  (dist_eq_norm ..).trans_le ((s.sensor_est hj hz).norm_le s.hi)

theorem Good.sensor {s : Scene d E} {i F} (h : s.Good i F) (hi : i ≤ 6)
    {j} (hj : j < s.B.count) : s.Good (i + 1) (s.m.M j true ∘ F) := by
  have ha := s.sensor_est hj (h.mem hi)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (s.sensor_dist hj (h.mem hi))
  constructor
  · have hb := (ha.comp_lt (h.variation hi) (by est [s.inv_le, s.hi])).add
      (h.bound.shrink (s.rad_anti (Nat.le_succ i)))
    refine (hb.mono ?_).congr (fun y _ => (sub_add_cancel (s.m.M j true (F y)) _).symm)
    rw [Nat.cast_add, Nat.cast_one]
    est [s.η_one]
  · refine (dist_triangle ..).trans ((add_le_add h₁ h.base).trans ?_)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  · refine (norm_le_norm_add_norm_sub (F s.x).2 _).trans ?_
    rw [← dist_eq_norm, dist_comm]
    refine (add_le_add h.virtual h₂).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    est [s.η_one]
  · obtain ⟨hd, hd'⟩ := s.size.safe.rel s.pos s.η_small ha
    rw [pow_succ', jac_comp hd h.diff]
    exact mul_le_mul hd' h.det (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hd')

/-! ## Lifted prefixes -/

/-- Base displacement of the action shift. -/
def shift (p : ℝ × E) : E := s.m.C p.1 p.2 - p.2

theorem shift_est {t b} (hb : dist b s.x.1 ≤ H⁻¹) (ht : |t| ≤ H) :
    ABound H⁻¹ s.shift (t, b) s.η :=
  s.reg.C_est hb ht

theorem shift_rel {t b} (hb : dist b s.x.1 ≤ H⁻¹) (ht : |t| ≤ H) :
    1 / 2 ≤ jac (s.m.C t) b := by
  refine (s.size.safe_base.rel s.pos s.η_small
    ((s.shift_est hb ht).comp (f := fun z => (t, z)) ?_ s.hi)).2
  exact ((ABound.const (t - t)).prodMk ABound.sub_center).mono
    (max_le (by simpa using s.hi.le) le_rfl)

def over (L : Lift d ℝ) : Frame d E :=
  L.over s.m.C

/-- Bundle cumulative time with base. -/
def input (L : Lift d ℝ) (z : State d E) : ℝ × E :=
  (L.k z.2, z.1)

structure Local (z : Pairs d ℝ) (L : Lift d ℝ) : Prop where
  bound : ABound s.M⁻¹ (Baker.pairFn L) z (H / 16)
  det : jac L.f z = 1

namespace Local
variable {s} {z : State d E} {L : Lift d ℝ}

theorem time {v} (h : s.Local v L) : |L.k v| ≤ H :=
  (h.bound.snd.norm_le s.inv_pos).trans (by est [s.pos])

theorem diff (h : s.Local z.2 L) (hz : z ∈ pad H s.x.1) :
    DifferentiableAt ℝ (s.over L) z := by
  have hu : DifferentiableAt ℝ (input L) z :=
    (((h.bound.snd.analyticAt s.inv_pos).differentiableAt).comp z differentiableAt_snd).prodMk
      differentiableAt_fst
  have hc : DifferentiableAt ℝ (fun p : ℝ × E => s.m.C p.1 p.2) (input L z) := by
    have hd := (((s.shift_est hz.1 h.time).analyticAt s.hi).differentiableAt).add
      differentiableAt_snd
    rw [show s.shift + Prod.snd = _ from funext fun p => sub_add_cancel (s.m.C p.1 p.2) p.2] at hd
    exact hd
  exact (hc.comp z hu).prodMk
    (((h.bound.fst.analyticAt s.inv_pos).differentiableAt).comp z differentiableAt_snd)

theorem jac_over [FiniteDimensional ℝ E] (h : s.Local z.2 L) (hz : z ∈ pad H s.x.1) :
    1 / 2 ≤ jac (s.over L) z := by
  refine le_trans ?_ (jac_upper (fun y => s.m.C (L.k y.2) y.1) L.f z (h.diff hz)).symm.le
  rw [h.det, mul_one]
  exact s.shift_rel hz.1 h.time

variable {i : ℕ} {F : Frame d E}

theorem through (h : s.Local (F s.x).2 L) (g : s.Good i F) (hi : i ≤ 6) :
    ABound (rad s.M (i + 1)) (fun y => Baker.pairFn L (F y).2) s.x (H / 16) :=
  h.bound.comp_lt (f := fun y => (F y).2) (g.variation hi).snd (by est [s.inv_pos])

theorem time_ball (h : s.Local (F s.x).2 L) (g : s.Good i F) (hi : i ≤ 6) {y}
    (hy : y ∈ ball s.x (rad s.M (i + 1))) : |L.k (F y).2| ≤ H / 16 :=
  (h.through g hi).snd.bound y hy

theorem input_var (h : s.Local (F s.x).2 L) (g : s.Good i F) (hi : i ≤ 6) :
    ABound (rad s.M (i + 2)) (fun y => input L (F y) - input L (F s.x)) s.x (s.M⁻¹ / 4) :=
  s.shrink (((h.through g hi).snd.prodMk
    (g.bound.shrink (s.rad_anti (Nat.le_succ _))).fst).mono
      (max_le (by est [s.pos]) (Good.budget s hi)))

theorem good [FiniteDimensional ℝ E] (h : s.Local (F s.x).2 L) (g : s.Good i F) (hi : i ≤ 6) :
    s.Good (i + 2) (s.over L ∘ F) := by
  have hz := g.mem hi
  have ha := s.shift_est hz.1 h.time
  constructor
  · have hs : ABound (rad s.M (i + 2)) (fun y => s.shift (input L (F y))) s.x s.η :=
      ha.comp_lt (h.input_var g hi) (by est [s.inv_le, s.hi])
    have hb := hs.add (g.bound.shrink (s.rad_anti (Nat.le_add_right i 2))).fst
    refine ((hb.prodMk ((h.through g hi).fst.shrink (s.rad_anti (Nat.le_succ _)))).mono ?_).congr
      (fun y _ => Prod.ext (sub_add_cancel (s.over L (F y)).1 (F y).1).symm rfl)
    rw [Nat.cast_add, Nat.cast_ofNat]
    est [s.η_one, s.pos]
  · refine (dist_triangle _ (F s.x).1 _).trans ?_
    rw [dist_eq_norm]
    refine (add_le_add (ha.norm_le s.hi) g.base).trans ?_
    rw [Nat.cast_add, Nat.cast_ofNat]
    est [s.η_nonneg]
  · exact (h.bound.fst.norm_le s.inv_pos).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · rw [jac_comp (h.diff hz) g.diff, pow_add, mul_comm _ ((1 / 2 : ℝ) ^ 2)]
    exact mul_le_mul ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans (h.jac_over hz)) g.det
      (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (h.jac_over hz))

/-- Transfer a Baker ghost defect without amplifying it. -/
theorem defect {L' : Lift d ℝ}
    (h : s.Local (F s.x).2 L) (g : s.Good i F) (hi : i ≤ 6)
    (he : ABound s.R.tube (Baker.pairFn L - Baker.pairFn L') (F s.x).2 s.R.error) :
    ABound (rad s.M (i + 2)) (fun y => s.over L (F y) - s.over L' (F y)) s.x s.R.error := by
  have hx := (he.comp_lt (f := fun y => (F y).2) (g.variation hi).snd
    (by est [s.inv_pos, s.size.tube])).shrink (s.rad_anti (Nat.le_succ _))
  have hdiff : ABound (rad s.M (i + 2)) (fun y => input L (F y) - input L' (F y)) s.x s.R.error :=
    ((hx.snd.prodMk ABound.zero).mono (max_le le_rfl s.size.error)).congr
      (fun y _ => Prod.ext rfl (sub_self _))
  have hu := h.input_var g hi
  have hv : ABound (rad s.M (i + 2)) (fun y => input L' (F y) - input L (F s.x))
      s.x (H⁻¹ / 2) :=
    ((hu.sub hdiff).mono (by est [s.inv_le, s.size.tiny])).congr
      (fun y _ => (sub_sub_sub_cancel_left ..).symm)
  have ha := (s.shift_est (g.mem hi).1 h.time).comp_sub
    (f := fun y => input L (F y)) (f' := fun y => input L' (F y))
    (hu.mono (by est [s.inv_le, s.hi])) hv hdiff (by est [s.hi])
  refine ((ha.prodMk hx.fst).mono (max_le ?_ le_rfl)).congr ?_
  · exact mul_le_of_le_one_left s.size.error (by est [s.η_le, s.hi])
  · intro y _
    exact Prod.ext (sub_sub_sub_cancel_right (s.over L (F y)).1
      (s.over L' (F y)).1 (F y).1).symm rfl

end Local

theorem over_one {z} (hz : z ∈ pad H s.x.1) :
    s.over 1 z = z :=
  Prod.ext (s.reg.C_zero hz.1) rfl

/-- Combine lifts using bounds on cumulative times. -/
theorem over_mul (L : Lift d ℝ) {A A'} (e : L * A = A') {z}
    (hz : z ∈ pad H s.x.1)
    (h : |A.k z.2| ≤ H / 16) (h' : |A'.k z.2| ≤ H / 16) :
    s.over L (s.over A z) = s.over A' z := by
  subst A'
  rw [Lift.k_mul, add_comm] at h'
  refine Prod.ext ?_ rfl
  change s.m.C (L.k _) (s.m.C _ _) = s.m.C ((L * A).k _) _
  rw [Lift.k_mul, add_comm]
  apply s.reg.C_add hz.1
  · change |L.k (A.f z.2)| ≤ H
    est [h', h]
  · exact h.trans (by est [s.pos])
  · exact h'.trans (by est [s.pos])

omit [NeZero d] in
theorem time_translate (v z : Pairs d ℝ) :
    (Lift.translate v).k z = area d v z := by
  rw [Lift.k_translate, area_apply, Rat.smul_def, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, one_div, div_eq_inv_mul]

theorem over_translate (v) :
    s.over (Lift.translate v) = s.m.lift v := by
  funext y
  rw [over, Lift.over, time_translate, area_apply, Lift.f_translate, add_comm]
  rfl

/-! ## Anchor frames -/

abbrev mid (l : s.B.Cell) := s.B.padded.center l

def launch (l : s.B.Cell) (P : Sp d ℝ) : Lift d ℝ :=
  Lift.linear P * Lift.translate (s.mid l)

def anchor (l : s.B.Cell) (P : Sp d ℝ) : Frame d E :=
  s.over (s.launch l P)

theorem launch_one (l) :
    s.launch l 1 = Lift.translate (s.mid l) := by
  rw [launch, map_one, one_mul]

theorem anchor_one (l) :
    s.anchor l 1 = s.m.lift (s.mid l) := by
  rw [anchor, launch_one, over_translate]

theorem time (l P z) :
    (s.launch l P).k z = area d (s.mid l) z := by
  rw [launch, Lift.k_mul, Lift.k_linear, add_zero, time_translate]

theorem anchor_apply (l P y) :
    s.anchor l P y = ((s.anchor l 1 y).1, P (s.anchor l 1 y).2) := by
  refine Prod.ext ?_ rfl
  change s.m.C ((s.launch _ _).k _) _ = s.m.C ((s.launch _ _).k _) _
  rw [time, time]

theorem area_norm (l) : ‖area d (s.mid l)‖ ≤ H / 32 := by
  refine ((area d).le_opNorm_of_le (s.center_norm l)).trans ?_
  est [s.size.area]

private theorem small_offset : ‖s.x.2‖ + s.M⁻¹ ≤ 2 := by
  est [s.offset_le_one, s.big]

private theorem small_virtual (l) (P : Sp d ℝ) (hp : ‖P.clm‖ ≤ s.N) :
    ‖P.clm‖ * (‖s.x.2‖ + s.M⁻¹ + ‖s.mid l‖) ≤ s.N * s.B.size := by
  refine mul_le_mul hp ?_ ?_ (Nat.cast_nonneg _)
  · apply (add_le_add s.small_offset (s.center_norm l)).trans
    est [s.board_size]
  · est [s.inv_pos]

private theorem virtual_bound (l) (P : Sp d ℝ) (hp : ‖P.clm‖ ≤ s.N) :
    ABound s.M⁻¹ (s.launch l P).f s.x.2 (s.N * s.B.size) :=
  ((ABound.id.add (ABound.const (s.mid l))).clm P.clm).mono (s.small_virtual l P hp)

theorem anchor_virtual (l) (P : Sp d ℝ) (hp : ‖P.clm‖ ≤ s.N) :
    ‖(s.anchor l P s.x).2‖ ≤ s.N * s.B.size :=
  (s.virtual_bound l P hp).norm_le s.inv_pos

theorem local_launch (l) (P : Sp d ℝ) (hp : ‖P.clm‖ ≤ s.N) :
    s.Local s.x.2 (s.launch l P) where
  bound := by
    have ht : ABound s.M⁻¹ (s.launch l P).k s.x.2 (H / 16) := by
      rw [funext (s.time l P)]
      exact (ABound.id.clm _).mono (by est [s.area_norm l, s.small_offset, s.inv_pos])
    exact ((s.virtual_bound l P hp).prodMk ht).mono
      (max_le (by est [s.size.scope, s.size.reach]) le_rfl)
  det := by
    change jac (fun z => P.clm (z + s.mid l)) s.x.2 = _
    rw [jac, fderiv_comp_add_right, P.clm.fderiv]
    exact Pairs.norm_det P.clm P.bracket_apply

theorem good_anchor [FiniteDimensional ℝ E] (l) {P : Sp d ℝ} (hp : ‖P.clm‖ ≤ s.N) :
    s.Good 2 (s.anchor l P) :=
  (s.local_launch l P hp).good s.good_id (by decide)

theorem norm_one : ‖(1 : Sp d ℝ).clm‖ ≤ s.N :=
  Sp.norm_clm_one_le.trans s.size.one_le

theorem norm_sign_le (β) : ‖(sign β : Sp d ℝ).clm‖ ≤ s.N :=
  (norm_sign β).trans s.size.one_le

abbrev disk := ball s.x (rad s.M 6)

theorem self_mem : s.x ∈ s.disk :=
  mem_ball_self (s.rad_pos _)

theorem pad_disk {F} (g : s.Good 5 F) {y} (hy : y ∈ s.disk) :
    F y ∈ pad H s.x.1 :=
  g.pad_ball (by decide) hy

theorem launch_time (l P) {y} (hy : y ∈ s.disk) :
    |(s.launch l P).k y.2| ≤ H / 16 := by
  rw [time, ← s.time l 1]
  exact (s.local_launch l 1 s.norm_one).time_ball (s.good_id.mono (show 0 ≤ 5 from by decide))
    (by decide) hy

theorem transfer (l l' P P' L)
    (e : L * s.launch l P = s.launch l' P') {y} (hy : y ∈ s.disk) :
    s.over L (s.anchor l P y) = s.anchor l' P' y :=
  s.over_mul L e (s.pad_disk (s.good_id.mono (by decide)) hy)
    (s.launch_time l P hy) (s.launch_time l' P' hy)

theorem undo (l) {y} (hy : y ∈ s.disk) :
    s.m.lift (-s.mid l) (s.anchor l 1 y) = y := by
  have hz := s.pad_disk (s.good_id.mono (by decide)) hy
  have e : Lift.translate (-s.mid l) * s.launch l 1 = 1 := by
    rw [s.launch_one, Lift.translate_neg, inv_mul_cancel]
  rw [← s.over_translate]
  exact (s.over_mul _ e hz (s.launch_time l 1 hy)
    (by rw [Lift.k_one, abs_zero]; est [s.pos])).trans (s.over_one hz)

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
