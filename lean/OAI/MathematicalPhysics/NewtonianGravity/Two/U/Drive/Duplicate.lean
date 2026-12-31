module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Leg
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Model
import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Duplication

Passing from scalar Hénon to the uncoupled product at the reference
parameters of a cascade arrow. We obtain saddle data and station
branches with parameter dependence, courtesy of transmission.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

open Filter Scalar Transmit Stage
open scoped Topology ContDiff

/-! ### Scalar projection at uniform parameters -/

/-- Projection of position. -/
def pos (j : Fin 2) : P4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ Q Q)

/-- Projection of phase point, with optional momentum sign change. -/
def slice (rev : Bool) (j : Fin 2) : P4 →L[ℝ] ℝ × ℝ :=
  (pos j).prod (side rev ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ Q Q)))

theorem slice_apply (rev : Bool) (j : Fin 2) (z : P4) :
    slice rev j z = (z.1 j, side rev z.2 j) := by
  cases rev <;> rfl

section

variable {n : ℕ} (m : Mode) (A : ℝ)

theorem half_base (i : ZMod n) (x : Q) (j) :
    (m.dyn (base n A)).half i x j = half A (x j) := by
  simp only [Dyn.half, Dyn.grad, Mode.A_base, Mode.c_base, Mode.b_base, zero_smul, add_zero]
  change 1/2 * ((x j)^2 - A) = _
  rw [one_div, ← div_eq_inv_mul]
  rfl

theorem hop_slice (rev : Bool) (i : ZMod n) (j) (z : P4) :
    slice rev j ((m.dyn (base n A)).hop rev i z) = step A (slice rev j z) := by
  generalize e : (m.dyn (base n A)).hop rev i z = w
  rw [Dyn.hop_eq_iff' _ _ _ (m.b_base _), Dyn.wt_eq _ (m.good_base _),
    Mode.t_base, one_smul, one_smul, side_not] at e
  rw [slice_apply, slice_apply, e.1, neg_eq_iff_eq_neg.mp e.2, step_eq]
  simp only [PiLp.neg_apply, PiLp.add_apply, half_base]
  rw [add_sub_cancel_left, neg_add_rev, sub_eq_add_neg]

theorem walk_slice (rev : Bool) (i : ZMod n) (j) (k : ℕ) (z : P4) :
    slice rev j ((m.dyn (base n A)).walk rev i k z) = (step A)^[k] (slice rev j z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Dyn.walk_succ, Equiv.trans_apply, hop_slice, ih, Function.iterate_succ_apply']

end

/-! ### Saddle frame -/

def pin (A : ℝ) : P4 := (diag (fixedQ A), 0)

private theorem slice_ext {x y : P4} (h : ∀ j, slice false j x = slice false j y) :
    x = y :=
  Prod.ext (PiLp.ext fun j => congrArg Prod.fst (h j)) (PiLp.ext fun j => congrArg Prod.snd (h j))

private theorem slice_basis (A : ℝ) (j) (x y : Q) :
    slice false j (basisMap Q A (x,y)) = basisMap ℝ A (x j, y j) := rfl

section Project

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {g : G → H} {x : E}

/-- Project derivative to derivative. -/
theorem project (L : E →L[ℝ] G) (M : F →L[ℝ] H)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (L x))
    (e : ∀ᶠ y in 𝓝 x, M (f y) = g (L y)) (v : E) :
    M (fderiv ℝ f x v) = fderiv ℝ g (L x) (L v) :=
  DFunLike.congr_fun ((M.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hg.hasFDerivAt.comp x L.hasFDerivAt).congr_of_eventuallyEq e)) v

private theorem project2 (L : E →L[ℝ] G) (M : F →L[ℝ] H)
    (hf : ContDiffAt ℝ ω f x) (hg : ContDiffAt ℝ ω g (L x))
    (e : ∀ᶠ y in 𝓝 x, M (f y) = g (L y)) (v : E) :
    M (fderiv ℝ (fderiv ℝ f) x v v) = fderiv ℝ (fderiv ℝ g) (L x) (L v) (L v) := by
  have nz : (ω : ℕ∞ω) ≠ 0 := WithTop.top_ne_coe
  have u : (ω : ℕ∞ω) ≠ ∞ := WithTop.top_ne_coe
  have a := (M.comp (ContinuousLinearMap.apply ℝ F v)).hasFDerivAt.comp x
    ((hf.fderiv_right le_top).differentiableAt nz).hasFDerivAt
  have b := ((ContinuousLinearMap.apply ℝ H (L v)).hasFDerivAt.comp _
    ((hg.fderiv_right le_top).differentiableAt nz).hasFDerivAt).comp x L.hasFDerivAt
  refine DFunLike.congr_fun (a.unique (b.congr_of_eventuallyEq ?_)) v
  filter_upwards [hf.eventually u, (L.continuous.tendsto x).eventually (hg.eventually u),
    e.eventually_nhds] with y af ag ey
  exact project L M (af.differentiableAt nz) (ag.differentiableAt nz) ey v

end Project

variable {A : ℝ} {n : ℕ}

private theorem d_step (A : ℝ) : Differentiable ℝ (step A) :=
  (step_smooth A).differentiable (by simp)

private theorem frame_iter (h : Band A) (k : ℕ) (x y : ℝ) :
    fderiv ℝ ((step A)^[k]) (origin A) (basisMap ℝ A (x, rate A ^ k * y)) =
      basisMap ℝ A (rate A ^ k * x, y) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul, one_mul, Function.iterate_zero, fderiv_id]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ, fderiv_comp _ ((d_step A).iterate k _) (d_step A _),
      ContinuousLinearMap.comp_apply, show step A (origin A) = _ from h.fixed_step,
      pow_succ', mul_assoc, h.step_basis]
    rw [← pow_succ', pow_succ, mul_assoc]
    exact ih _

private theorem frame (m : Mode) (n : ℕ) (h : Band A) :
    Frame (m.dyn (base n A)).full (pin A) (basisMap Q A) (rate A ^ n • 1) where
  fixed := slice_ext fun j =>
    (walk_slice m A false 0 j n _).trans (Function.IsFixedPt.iterate h.fixed_step n)
  preserves := h.basis_preserves Q
  intertwine x y := by
    rw [adj_smul, adj_one]
    refine slice_ext fun j => (project (slice false j) (slice false j)
      ((m.dyn _).full_isChart.differentiable _) ((d_step A).iterate n _)
      (Eventually.of_forall (walk_slice m A false 0 j n)) _).trans ?_
    rw [slice_basis, slice_basis]
    exact frame_iter h n _ _

variable [NeZero n]

/-- Functions used to complete the saddle data near the reference parameter. -/
structure Rig (m : Mode) (n : ℕ) (A : ℝ) where
  o : Par n → P4
  L : Par n → Op P4
  d : Par n → Op Q

variable {m : Mode}

def Rig.saddle (R : Rig m n A) : Saddle (Par n) Q :=
  ⟨base n A, fun p => (m.dyn p).full, R.o, R.L, R.d, rate A ^ n⟩

/-- Valid saddle data available for transmission. -/
structure Kit (m : Mode) (n : ℕ) [NeZero n] (A : ℝ) extends Rig m n A where
  scalar : Scalar.Setup A
  valid : Valid toRig.saddle
  pin_eq : o (base n A) = pin A
  basis_eq : L (base n A) = basisMap Q A
  block : d (base n A) = rate A ^ n • 1
  T : TransmissionAt toRig.saddle

theorem coeff_fst (m : Mode) (A : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : Coeff (fun z => m.dyn z.1) (base n A, x) :=
  Coeff.comp (f := Prod.fst) (m.coeff_base A) contDiffAt_fst

theorem kit (T : Transmission) (m : Mode) (n : ℕ) [NeZero n] (h : Band A) :
    Nonempty (Kit m n A) := by
  have fam : Family (base n A) (fun p => (m.dyn p).full) :=
    ⟨Eventually.of_forall fun _ => (m.dyn _).full_isChart, fun _ =>
      (coeff_fst m A _).full contDiffAt_snd⟩
  have pos := pow_pos h.rate_pos n
  have scale (v : Q) : ‖(rate A ^ n • (1 : Op Q)) v‖ = rate A ^ n * ‖v‖ := by
    change ‖rate A ^ n • v‖ = _
    rw [norm_smul, Real.norm_of_nonneg pos.le]
  obtain ⟨o, L, d, eo, eL, ed, hv⟩ := T.extend fam (frame m n h) pos
    (pow_lt_one₀ h.rate_pos.le h.rate_lt (NeZero.ne n)) scale
  exact ⟨⟨⟨o,L,d⟩, h.setup T, hv, eo, eL, ed, T.forSaddle hv⟩⟩

/-! ### Shift of phase -/

/-- Walk length accounting for the station chart. -/
private def age (rev : Bool) (i : ZMod n) (k : ℕ) :=
  if rev then i.val + n*k else n*k - i.val

variable (rev : Bool) (i : ZMod n)

omit [NeZero n] in
theorem either_full (D : Dyn n) : either rev D.full = D.walk rev 0 n := by
  cases rev
  · rfl
  · exact D.full_rev

private theorem phase_iter (D : Dyn n) {k : ℕ} (hk : i.val ≤ n*k) (z : P4) :
    (either rev D.full)^[k] (D.enter i z) = D.walk rev i (age rev i k) z := by
  rw [either_full, ← D.walk_mul, Dyn.enter]
  cases rev
  · change _ = D.walk false i (n*k-i.val) z
    conv => lhs; rw [← Nat.add_sub_of_le hk]
    rw [D.walk_add, sign_false, ZMod.natCast_zmod_val, zero_add,
      Equiv.trans_apply, Equiv.apply_symm_apply]
  · change _ = D.walk true i (i.val+n*k) z
    rw [D.symm_walk, D.walk_add, Bool.not_false, sign_false, sign_true,
      ZMod.natCast_zmod_val, zero_add, add_neg_cancel, Equiv.trans_apply]

private theorem length : Tendsto (fun k => n*k) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (NeZero.pos _)) tendsto_id

private theorem age_top : Tendsto (age rev i) atTop atTop := by
  cases rev
  · exact (tendsto_sub_atTop_nat _).comp length
  · exact tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) length

/-- Phase factor on amplitudes. -/
def weight (A : ℝ) (rev : Bool) (i : ZMod n) :=
  if rev then rate A ^ i.val else (rate A ^ i.val)⁻¹

omit [NeZero n] in
theorem weight_pos (h : Band A) : 0 < weight A rev i := by
  unfold weight
  split
  · exact pow_pos h.rate_pos _
  · exact inv_pos.mpr (pow_pos h.rate_pos _)

omit [NeZero n] in
theorem weight_zero (A : ℝ) : weight A rev (0 : ZMod n) = 1 := by
  rw [weight, ZMod.val_zero, pow_zero, inv_one, ite_self]

omit [NeZero n] in
private theorem age_rate (h : Band A) {k : ℕ} (hk : i.val ≤ n*k) :
    weight A rev i * (rate A ^ age rev i k)⁻¹ = ((rate A ^ n) ^ k)⁻¹ := by
  rw [← pow_mul]
  cases rev
  · change (_ ^ i.val)⁻¹ * (_ ^ (n*k-i.val))⁻¹ = _
    rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hk]
  · change _ ^ i.val * (_ ^ (i.val+n*k))⁻¹ = _
    rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ h.rate_pos.ne')]

/-! ### Continuing doubled branches -/

def dup (f : ℝ → ℝ) (x : Q) : Q :=
  WithLp.toLp 2 fun j => f (x j)

def orientGraph (rev : Bool) (f : ℝ → ℝ) (x : Q) :=
  side rev (dup f x)

theorem slice_graph (f : ℝ → ℝ) (x : Q) (j) :
    slice rev j (x, orientGraph rev f x) = (x j, f (x j)) := by
  rw [slice_apply]
  change (_, side rev (side rev (dup f x)) j) = _
  rw [side_side]
  rfl

private theorem tendsto_Q {ι : Type} {l : Filter ι} {x : Q} {f : ι → Q}
    (h : ∀ j, Tendsto (fun t => f t j) l (𝓝 (x j))) : Tendsto f l (𝓝 x) :=
  ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h)

private theorem tendsto_pin {ι : Type} {l : Filter ι} {f : ι → P4}
    (h : ∀ j, Tendsto (fun t => slice rev j (f t)) l (𝓝 (origin A))) :
    Tendsto f l (𝓝 (pin A)) := by
  refine Tendsto.prodMk_nhds (mx := fun t => (f t).1) (my := fun t => (f t).2)
    (tendsto_Q fun j => (h j).fst_nhds) (tendsto_Q fun j => ?_)
  cases rev
  · exact (h j).snd_nhds
  · have t := (h j).snd_nhds.neg
    rw [origin, neg_zero] at t
    exact t.congr (fun _ => neg_neg _)

variable {rev i}

private def refOrbit (m : Mode) (A : ℝ) (rev : Bool) (i : ZMod n)
    (f : ℝ → ℝ) (k : ℕ) (x : Q) : P4 :=
  let D := m.dyn (base n A)
  (either rev D.full)^[k] (D.enter i (x, orientGraph rev f x))


variable {f : ℝ → ℝ} {x : Q}

private theorem ref_slice (j : Fin 2) {k} (hk : i.val ≤ n*k) :
    slice rev j (refOrbit m A rev i f k x) = (step A)^[age rev i k] (x j, f (x j)) := by
  dsimp only [refOrbit]
  rw [phase_iter _ _ _ hk, walk_slice, slice_graph]

abbrev coord (j : Fin 2) : Q →L[ℝ] ℝ := EuclideanSpace.proj j

private theorem ref_tends (hf : ∀ j, Stable A f (x j)) :
    Tendsto (fun z : ℕ × Q => refOrbit m A rev i f z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (pin A)) := by
  refine tendsto_pin rev (fun j => ((hf j).tends.comp (((age_top rev i).comp tendsto_fst).prodMk
    (((coord j).continuous.tendsto x).comp tendsto_snd))).congr' ?_)
  exact (tendsto_fst.eventually (length.eventually (eventually_ge_atTop i.val))).mono
    (fun _ hk => (ref_slice j hk).symm)

private theorem bounded_graph (hf : ∀ j, Stable A f (x j)) :
    ∃ C, ∀ᶠ y in 𝓝 x, dist (orientGraph rev f y) (orientGraph rev f x) ≤ C * dist y x := by
  have cd : ContDiffAt ℝ ω (dup f) x :=
    cdQ_iff.mpr fun j => (hf j).smooth.comp x (coord j).contDiff.contDiffAt
  have co : ContDiffAt ℝ ω (orientGraph rev f) x := by
    cases rev
    · exact cd
    · exact cd.neg
  simp only [dist_eq_norm]
  exact (co.differentiableAt (by simp)).isBigO_sub.bound

namespace Kit

variable (K : Kit m n A)

/-- Continued branch at any phase. -/
def port (i : ZMod n) (rev : Bool) (f : ℝ → ℝ) : Station (Par n) Q :=
  continuation K.saddle rev (fun p => (m.dyn p).enter i) (orientGraph rev f)

theorem port_ref (i : ZMod n) (rev : Bool) (hf : ∀ j, Stable A f (x j)) :
    Branch K.saddle rev (K.port i rev f) x ∧
      (K.port i rev f).v (base n A) =ᶠ[𝓝 x] orientGraph rev f := by
  obtain ⟨_, hl⟩ := bounded_graph (rev := rev) hf
  refine K.T.continue_branch ⟨Eventually.of_forall (fun p => (m.dyn p).enter_isChart i),
    fun z => (coeff_fst m A z).enter i contDiffAt_snd⟩ hl ?_
  rw [show K.saddle.o K.saddle.p0 = _ from K.pin_eq]
  exact ref_tends hf

/-! ### Amplitudes -/

private theorem basis_pos (A : ℝ) (j) (rev : Bool) (v : Q) :
    pos j (basisMap Q A (axis rev v)) = unit A * v j := by
  rw [basis_apply]
  cases rev
  · rw [axis, show (v,(0:Q)).1+(v,(0:Q)).2 = v from add_zero v]
    rfl
  · rw [axis, show ((0:Q),v).1+((0:Q),v).2 = v from zero_add v]
    rfl

private theorem port_amp_val (i : ZMod n) (rev : Bool) (hf : ∀ j, Stable A f (x j)) (j) :
    amp K.saddle rev (K.port i rev f) K.saddle.p0 x j =
      weight A rev i * amplitude A f (x j) := by
  obtain ⟨br, e⟩ := K.port_ref i rev hf
  have t := (((K.T.branch br).orbit_base K.block).clm (pos j)).tendsto_center
  rw [show K.saddle.o K.saddle.p0 = _ from K.pin_eq,
    show K.saddle.L K.saddle.p0 = _ from K.basis_eq, basis_pos] at t
  have s := (((hf j).leading K.scalar).tendsto_center.comp (age_top rev i)).const_mul
    (weight A rev i)
  rw [mul_left_comm _ (unit A)] at s
  refine mul_left_cancel₀ K.scalar.toBand.unit_pos.ne' (tendsto_nhds_unique t (s.congr' ?_))
  filter_upwards [(length (n := n)).eventually (eventually_ge_atTop i.val)] with k hk
  rw [map_smul, map_sub, saddleOrbit, Station.point,
    show (K.port i rev f).v K.saddle.p0 x = _ from e.self_of_nhds]
  change weight A rev i * ((rate A ^ age rev i k)⁻¹ * _) =
    _ * ((slice rev j (refOrbit m A rev i f k x)).1 - _)
  rw [← mul_assoc, age_rate rev i K.scalar.toBand hk, ref_slice j hk]
  rfl

variable {q : ℝ}

theorem port_amp_d (i : ZMod n) (rev : Bool) (hf : Stable A f q) :
    ampD K.saddle rev (K.port i rev f) K.saddle.p0 (diag q) =
      (weight A rev i * deriv (amplitude A f) q) • 1 := by
  let U := amp K.saddle rev (K.port i rev f) K.saddle.p0
  let V := fun t => weight A rev i * amplitude A f t
  have br := (K.port_ref (x := diag q) i rev (fun _ => hf)).1
  have cu : ContDiffAt ℝ ω U (diag q) := (K.T.branch br).amp_smooth.comp _
    (contDiffAt_const.prodMk contDiffAt_id)
  have d : HasDerivAt V _ q :=
    ((hf.amplitude_smooth K.scalar).differentiableAt (by simp)).hasDerivAt.const_mul _
  refine ContinuousLinearMap.ext fun r => PiLp.ext fun j => ?_
  have e : ∀ᶠ x in 𝓝 (diag q), coord j (U x) = V (coord j x) :=
    (eventually_all.mpr fun j => ((coord j).continuous.tendsto (diag q)).eventually
      (hf.near K.scalar)).mono fun _ hx => K.port_amp_val i rev hx j
  refine (project (coord j) (coord j) (cu.differentiableAt (by simp)) d.differentiableAt e r).trans ?_
  change fderiv ℝ V q _ = _
  rw [fd_apply, d.deriv]
  rfl

end Kit

/-! ### Duplicated contacts and crossings -/

variable {C : Joint}

namespace Scalar

def Joint.halfGraph (C : Joint) (rev : Bool) := if rev then C.g else C.f

theorem Meets.halfGraph (hc : Meets A C) (rev : Bool) :
    Stable A (C.halfGraph rev) C.q := by
  cases rev
  · exact hc.left
  · exact hc.right

private def flipped (C : Joint) : Joint := ⟨C.g, C.f, C.q⟩

private theorem gap_flip (C : Joint) : (flipped C).gap = C.gap :=
  funext fun _ => add_comm ..

private theorem Meets.flip (hc : Meets A C) : Meets A (flipped C) :=
  ⟨hc.right, hc.left, by rw [gap_flip]; exact hc.zero⟩

private theorem Touch.flip (hc : Touch A C) : Touch A (flipped C) where
  toMeets := hc.toMeets.flip
  slope := by rw [Joint.tilt, gap_flip]; exact hc.slope
  quadratic := by rw [gap_flip]; exact hc.quadratic
  s_pos := hc.u_pos
  u_pos := hc.s_pos
  ds_neg := hc.du_neg
  du_neg := hc.ds_neg

private theorem Crossing.flip (hc : Crossing A C) : Crossing A (flipped C) :=
  ⟨hc.toMeets.flip, by rw [Joint.tilt, gap_flip]; exact hc.ne⟩

private theorem either_cross (hc : Touch A C) (h : Setup A) (rev : Bool) {s : ℝ} (hs : s ≠ 0) :
    ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ J, Crossing A J ∧ J.halfGraph rev = C.halfGraph rev ∧
      J.q = C.q + ε*s := by
  cases rev
  · exact (hc.flip.crossings h hs).mono (by rintro ε ⟨_, hj, e, q⟩; exact ⟨_, hj.flip, e, q⟩)
  · exact hc.crossings h hs

end Scalar

/-- Scalar coefficient in the amplitude derivative at a duplicated graph. -/
def gain (A : ℝ) (i : ZMod n) (C : Joint) (rev : Bool) :=
  weight A rev i * deriv (amplitude A (C.halfGraph rev)) C.q

omit [NeZero n] in
theorem gain_neg (h : Band A) (hc : Touch A C) (rev : Bool) (i : ZMod n) :
    gain A i C rev < 0 := by
  refine mul_neg_of_pos_of_neg (weight_pos rev i h) ?_
  cases rev
  · exact hc.ds_neg
  · exact hc.du_neg

namespace Kit

variable (K : Kit m n A)

/-- The two stations at a Joint. -/
def arm (i : ZMod n) (C : Joint) (rev : Bool) :=
  K.port i rev (C.halfGraph rev)

/-- Connector for these same stations. -/
def pair (i : ZMod n) (C : Joint) : Connector (Par n) Q :=
  ⟨fun p => (m.dyn p).enter i, (K.arm i C false).v, (K.arm i C true).v, diag C.q⟩

section

variable (b : ZMod n) (hc : Meets A C)
include hc

theorem arm_branch (rev : Bool) :
    Branch K.saddle rev (K.arm b C rev) (diag C.q) :=
  (K.port_ref b rev (fun _ => hc.halfGraph rev)).1

theorem arm_ref (rev : Bool) :
    (K.arm b C rev).v K.saddle.p0 =ᶠ[𝓝 (diag C.q)] orientGraph rev (C.halfGraph rev) :=
  (K.port_ref b rev (fun _ => hc.halfGraph rev)).2

theorem arm_amp (rev : Bool) :
    ampD K.saddle rev (K.arm b C rev) K.saddle.p0 (diag C.q) = gain A b C rev • 1 :=
  K.port_amp_d b rev (hc.halfGraph rev)

theorem arm_swap (rev : Bool) :
    swap ((K.arm b C rev).v K.saddle.p0 (diag C.q)) = (K.arm b C rev).v K.saddle.p0 (diag C.q) := by
  rw [(K.arm_ref b hc rev).self_of_nhds, orientGraph, swap_side]
  exact congrArg (side rev) (swap_diag _)

theorem arm_zero (e : C.f C.q = C.g C.q) (rev : Bool) :
    (K.arm b C rev).v K.saddle.p0 (diag C.q) = 0 := by
  have h : C.g C.q = 0 := by
    have z := hc.zero
    rw [Joint.gap, e, ← two_mul] at z
    exact (mul_eq_zero.mp z).resolve_left two_ne_zero
  rw [(K.arm_ref b hc rev).self_of_nhds]
  refine PiLp.ext fun j => ?_
  cases rev
  · exact e.trans h
  · exact neg_eq_zero.mpr h

theorem gap_smooth :
    ContDiffAt ℝ ω (Function.uncurry (K.pair b C).gap) (base n A, diag C.q) :=
  (K.arm_branch b hc false).smooth.sub (K.arm_branch b hc true).smooth

private theorem gap_center :
    ContDiffAt ℝ ω ((K.pair b C).gap K.saddle.p0) (diag C.q) :=
  (K.gap_smooth b hc).comp _ (contDiffAt_const.prodMk contDiffAt_id)

private theorem gap_ref (j) :
    ∀ᶠ x in 𝓝 (diag C.q), coord j ((K.pair b C).gap K.saddle.p0 x) = C.gap (coord j x) := by
  filter_upwards [K.arm_ref b hc false, K.arm_ref b hc true] with x f g
  dsimp only [Connector.gap, pair]
  rw [f, g, orientGraph, orientGraph, side_false, side_true, sub_neg_eq_add]
  rfl

theorem gap_value : (K.pair b C).gap K.saddle.p0 (diag C.q) = 0 :=
  PiLp.ext fun j => ((K.gap_ref b hc j).self_of_nhds).trans hc.zero

theorem gap_slope :
    fderiv ℝ ((K.pair b C).gap K.saddle.p0) (diag C.q) = C.tilt • 1 := by
  refine ContinuousLinearMap.ext fun r => PiLp.ext fun j =>
    (project (coord j) (coord j) ((K.gap_center b hc).differentiableAt (by simp))
      (hc.smooth.differentiableAt (by simp)) (K.gap_ref b hc j) r).trans ?_
  exact fd_apply _ _ _

theorem gap_second (d : Q) :
    fderiv ℝ (fderiv ℝ ((K.pair b C).gap K.saddle.p0)) (diag C.q) d d =
      (2*C.quad) • sqs d :=
  PiLp.ext fun j =>
    (project2 (coord j) (coord j) (K.gap_center b hc) hc.smooth (K.gap_ref b hc j) d).trans
      (C.second _)

end

theorem transverse (b : ZMod n) (hc : Crossing A C) :
    Transverse K.saddle (K.pair b C) where
  stable := K.arm_branch b hc.toMeets false
  unstable := K.arm_branch b hc.toMeets true
  zero := K.gap_value b hc.toMeets
  invertible := by
    rw [show (K.pair b C).q = diag C.q from rfl, K.gap_slope b hc.toMeets]
    exact Symp.isInvertible_of_injective (smul_right_injective Q hc.ne) rfl

theorem crossings (b : ZMod n) (hc : Touch A C) (rev : Bool) {s : ℝ} (hs : s ≠ 0) :
    ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ D : Connector (Par n) Q,
      Transverse K.saddle D ∧ D.q = diag C.q + diag (ε*s) ∧
      (if rev then D.un else D.st) = K.arm b C rev := by
  refine (either_cross hc K.scalar rev hs).mono ?_
  rintro ε ⟨J, hj, e, q⟩
  refine ⟨_, K.transverse b hj, congrArg diag q, ?_⟩
  rw [arm, ← e]
  cases rev <;> rfl

theorem pair_beta (hc : Crossing A C) : beta K.saddle (K.pair 0 C) = C.factor A • 1 := by
  let L := fderiv ℝ ((K.pair 0 C).gap K.saddle.p0) (diag C.q)
  have inv (v : Q) : L.inverse v = C.tilt⁻¹ • v := by
    have e : C.tilt • L.inverse v = v :=
      calc
        _ = L (L.inverse v) :=
          (DFunLike.congr_fun (K.gap_slope 0 hc.toMeets) _).symm
        _ = _ := (K.transverse 0 hc).invertible.self_apply_inverse v
    exact (inv_smul_smul₀ hc.ne _).symm.trans (congrArg (C.tilt⁻¹ • ·) e)
  rw [beta, show (K.pair 0 C).q = diag C.q from rfl,
    show (K.pair 0 C).st = K.arm 0 C false from rfl,
    show (K.pair 0 C).un = K.arm 0 C true from rfl,
    K.arm_amp 0 hc.toMeets, K.arm_amp 0 hc.toMeets, adj_smul, adj_one]
  rw [gain, gain, weight_zero, weight_zero, one_mul, one_mul]
  refine ContinuousLinearMap.ext fun v => ?_
  change -(C.du A • L.inverse (C.ds A • v)) = C.factor A • v
  rw [inv, smul_comm (C.du A) C.tilt⁻¹, smul_comm (C.du A) (C.ds A),
    Joint.factor, div_eq_inv_mul, mul_smul, neg_smul, mul_smul, smul_neg]

/-! ### High targets -/

theorem port_zero_phase (rev : Bool) (f : ℝ → ℝ) :
    (K.port 0 rev f).g = fun _ => Equiv.refl _ :=
  funext fun p => (m.dyn p).enter_zero

theorem high_target (rev : Bool) (hx : ∀ j, x j < -4) :
    let H := K.port 0 rev (plus A (dark A))
    Branch K.saddle rev H x ∧
      ∀ j, ((m.dyn K.saddle.p0).arrive (!rev) 0 (x, H.v K.saddle.p0 x)).2 j = high A (x j) := by
  obtain ⟨br, e⟩ := K.port_ref 0 rev (fun j => dark_stable K.scalar ((hx j).trans (by norm_num)))
  refine ⟨br, fun j => ?_⟩
  rw [show K.saddle.p0 = base n A from rfl]
  rw [e.self_of_nhds, Dyn.arrive_apply]
  dsimp only
  rw [side_not, orientGraph, side_side, PiLp.add_apply, PiLp.neg_apply, half_base]
  change -(half A (x j) + dark A (x j) 1) + half A (x j) = _
  rw [neg_add_rev, neg_add_cancel_right]
  rfl

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive
