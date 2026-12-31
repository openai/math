module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Epoch
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.Identities

/-! # Reading and placing in frames

Core results needed to set up the physical epochs (GH).

* Covariance and jet scaling when reading a velocity in a parabolic frame.
* Constructing consistent absolute placements from local kinematics.

See Readout for applying this to the actual fluid PDE.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open scoped FastVector ContDiff

/-! ## Pulling velocity -/

namespace Frame

variable (F : Frame)
variable {k : ℕ∞ω} {v : R3 → R3}

theorem smooth_space : ContDiff ℝ k F.space :=
  contDiff_const.add (F.R.contDiff.const_smul F.l)

theorem hasFDerivAt_space (x : R3) : HasFDerivAt F.space (F.l • F.R) x :=
  (F.l • F.R).hasFDerivAt.const_add _

theorem smooth_pull (hv : ContDiff ℝ k v) : ContDiff ℝ k (F.pull v) :=
  (F.l • transp F.R).contDiff.comp (hv.comp F.smooth_space)

private theorem derivative (b : ℝ) (hv : Differentiable ℝ v) (x : R3) :
    fderiv ℝ (fun y => b • transp F.R (v (F.space y))) x =
      (F.l * b) • (transp F.R * (fderiv ℝ v (F.space x) * F.R)) := by
  have h := (b • transp F.R).hasFDerivAt.comp x ((hv _).hasFDerivAt.comp x (F.hasFDerivAt_space x))
  change HasFDerivAt (fun y => b • transp F.R (v (F.space y))) _ x at h
  rw [h.fderiv]
  ext t : 1
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, mul_apply_eq_comp, mul_smul]

theorem fderiv_pull (hv : Differentiable ℝ v) (x : R3) :
    fderiv ℝ (F.pull v) x = F.l ^ 2 • (transp F.R * (fderiv ℝ v (F.space x) * F.R)) := by
  rw [sq]
  exact F.derivative _ hv x

theorem fderiv_vort (hv : Differentiable ℝ v) (x : R3) :
    fderiv ℝ (F.vort v) x = F.l ^ 3 • (transp F.R * (fderiv ℝ v (F.space x) * F.R)) := by
  rw [pow_succ' F.l 2]
  exact F.derivative _ hv x

theorem curl_pull (hv : Differentiable ℝ v) :
    curl (F.pull v) = F.vort (curl v) := by
  funext x
  apply dot_cross_ext
  intro a b
  rw [vort, dot_smul_left, dot_transp, F.rot.cross, dot_curl_cross, dot_curl_cross]
  simp only [jacobian_eq_fderiv, fderiv_pull F hv, smul_apply, mul_apply_eq_comp,
    dot_smul_left, dot_transp, mul_sub]

theorem divg_pull (hv : Differentiable ℝ v) (x : R3) :
    coordDivergence (F.pull v) x = F.l ^ 2 * coordDivergence v (F.space x) := by
  have h : F.R * transp F.R = 1 := ContinuousLinearMap.ext F.rot.apply_transpose
  change mtraceCLM ℝ (fderiv ℝ (F.pull v) x) = _
  rw [fderiv_pull F hv, map_smul, mtraceCLM_apply, mtrace_mul, mul_assoc, h, mul_one]
  rfl

theorem jet_pull {k r A} {x : R3} (hv : JetBoundAt k 1 (F.l * r) v (F.space x) A) :
    JetBoundAt k 1 r (F.pull v) x (F.l * A) := by
  have norm {R} (h : IsRot R) : ‖F.l • R‖ = F.l := by
    rw [norm_smul, h.op_norm, Real.norm_of_nonneg F.pos.le, mul_one]
  have h : JetBoundAt k 1 r (fun y => v (F.space y)) x A :=
    JetBoundAt.pull (a := F.c) (F.l • F.R) hv (by rw [norm F.rot])
  simpa only [norm F.rot.transpose] using! h.map (F.l • transp F.R)

theorem curl_sub_const (v : R3 → R3) (b : R3) :
    curl (fun x => v x - b) = curl v := by
  funext x
  simp only [curl, partialDeriv, fderiv_sub_const]

theorem divg_sub_const (v : R3 → R3) (b : R3) :
    coordDivergence (fun x => v x - b) = coordDivergence v := by
  funext x
  simp only [coordDivergence, partialDeriv, fderiv_sub_const]

theorem vel_sub : F.vel v = F.pull (fun x => v x - F.u) := rfl

theorem smooth_vel (hv : ContDiff ℝ k v) : ContDiff ℝ k (F.vel v) := by
  rw [vel_sub]
  exact F.smooth_pull (hv.sub contDiff_const)

theorem curl_vel (hv : Differentiable ℝ v) :
    curl (F.vel v) = F.vort (curl v) := by
  rw [vel_sub, curl_pull F (hv.sub_const F.u), curl_sub_const]

theorem divg_vel (hv : Differentiable ℝ v) (x : R3) :
    coordDivergence (F.vel v) x = F.l ^ 2 * coordDivergence v (F.space x) := by
  rw [vel_sub, divg_pull F (hv.sub_const F.u), divg_sub_const]

theorem jet_vel {k r A} {x : R3} (hv : JetBoundAt k 1 (F.l * r) v (F.space x) A) :
    JetBoundAt k 1 r (F.vel v) x (F.l * (A + ‖F.u‖)) := by
  rw [vel_sub]
  exact F.jet_pull (hv.sub (.const _))

end Frame

/-! ## The frame/clock output and laboratory placement

Paper IV §GH, discrete march version. At each mesh node i of the epoch we
have a column of sites indexed by age 0 through W. A site is always in its
raw units. The relative frame (arm) on it maps from child to site. Thus the
arms at a single node determine the placement of each site relative to the
oldest. To get absolute placements we

* fix the **oldest** frame (static in the laboratory) using the convention
  that at time zero within the epoch, the youngest axes coincide with the
  epoch axes,
* take at each node the chain of arms there.

This avoids any integration of origins or products of scales across many
epochs. When the column slides up for the next epoch we re-root: across
that seam the spatial placements of overlapping sites still agree, but
frame boosts need not.
-/

open Set

/-- Kinematic output at a node: duration to next node, placement of child.
In age 0, arm unused except at the last node (issue to new child); may set
a dummy arm meeting the bounds at the other nodes in that age. -/
structure Knot where
  duration : ℝ
  arm : Frame

namespace Knot

structure Good (k : Knot) (n p : ℝ) : Prop where
  nonneg : 0 ≤ k.duration
  len : k.arm.l ∈ Icc (1 / (2 * n)) (2 / n)
  center : ‖k.arm.c‖ ≤ p
  boost : ‖k.arm.u‖ ≤ p

def March (k k' : Knot) : Prop :=
  k.arm.March k'.arm k.duration

def Sync (k child : Knot) : Prop :=
  k.duration = k.arm.l ^ 2 * child.duration

end Knot

/-- Instantaneous kinematics, over ages. -/
abbrev Knots := ℕ → Knot

structure Knots.Placed (k : Knots) (n p : ℝ) (W : ℕ) (f : ℕ → Frame) : Prop where
  link : ∀ a < W, f a = (f (a + 1)).comp (k (a + 1)).arm
  len_zero : (f 0).l = 1
  len : ∀ a ≤ W, (f a).l ∈ Icc (n ^ a / p) (p * n ^ a)
  one_le : ∀ a ≤ W, 1 ≤ (f a).l
  center : ∀ a ≤ W, ‖(f a).c‖ ≤ p ^ 2 * (f a).l
  boost : ∀ a ≤ W, (f a).l * ‖(f a).u‖ ≤ p
  top : (f W).u = 0

/-- Kinematics for one epoch (in its static coordinates). -/
structure SlotFrame where
  knots : ℕ → Knots

namespace SlotFrame

/-- Compose arms: placement of age `a` within age `a + d`. -/
def fwd (k : Knots) : ℕ → ℕ → Frame
| 0, _ => Frame.refl
| d + 1, a => (fwd k d (a + 1)).comp (k (a + 1)).arm

variable (r : SlotFrame) (W K : ℕ)

/-- Static oldest frame. -/
def root : Frame :=
  (fwd (r.knots 0) W 0).symm.still

/-- Placement in epoch units at node i. Away from 0…W use identity. -/
def place (i a : ℕ) : Frame :=
  if a ≤ W then (r.root W).comp (fwd (r.knots i) (W - a) a) else Frame.refl

/-- Physical clock in epoch units at node i. -/
def time (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (r.knots j 0).duration

/-- Outgoing frame of child, determines next axes, ratio and shift. -/
def out : Frame := (r.place W K 0).comp (r.knots K 0).arm

/-- Local hypotheses used for rigging. The march hypothesis is only
needed at ages 1 and up, see `Knot`. -/
structure Good (n p : ℝ) : Prop where
  n_lb : 4 ≤ n
  p_lb : n ≤ p
  width : 2 ^ W ≤ p
  knot : ∀ i ≤ K, ∀ a ≤ W, (r.knots i a).Good n p
  sync : ∀ i ≤ K, ∀ a < W, (r.knots i (a + 1)).Sync (r.knots i a)
  march : ∀ i < K, ∀ a < W, (r.knots i (a + 1)).March (r.knots (i + 1) (a + 1))
  span : r.time K ∈ Icc (1 / 2) 2

@[simp] theorem time_zero : r.time 0 = 0 := by simp [time]

theorem time_succ (i) : r.time (i + 1) = r.time i + (r.knots i 0).duration :=
  Finset.sum_range_succ _ _

/-- Fractional clock on the slice at node i. -/
def sliceTime (i : ℕ) (s : ℝ) : ℝ := r.time i + s * (r.knots i 0).duration

@[simp] theorem sliceTime_zero (i) : r.sliceTime i 0 = r.time i := by
  rw [sliceTime, zero_mul, add_zero]

@[simp] theorem sliceTime_one (i) : r.sliceTime i 1 = r.time (i + 1) := by
  rw [sliceTime, one_mul, time_succ]

theorem sliceTime_eq (i s) :
    r.sliceTime i s = (1 - s) * r.time i + s * r.time (i + 1) := by
  rw [sliceTime, time_succ]
  ring

/-- Local seam data: arm positions agree where columns overlap. -/
def Joins (r' : SlotFrame) : Prop :=
  ∀ a < W, (r'.knots 0 (a + 1)).arm.still = (r.knots K a).arm.still

end SlotFrame

/-! ## Proof that a good rig is well placed -/

namespace SlotFrame

open StableCascade.Frame

variable {W K : ℕ} {n p : ℝ}

theorem place_top (r : SlotFrame) (i) : r.place W i W = r.root W := by
  simp [place, fwd]

theorem place_link (r : SlotFrame) {i a} (ha : a < W) :
    r.place W i a = (r.place W i (a + 1)).comp (r.knots i (a + 1)).arm := by
  rw [place, ite_eq_left ha.le, show W - a = W - (a + 1) + 1 by omega, fwd,
    place, ite_eq_left (show a + 1 ≤ W from ha), Frame.comp_assoc]

theorem anchor (r : SlotFrame) (W) :
    (r.place W 0 0).still = Frame.refl := by
  rw [place, ite_eq_left (Nat.zero_le _), root, Nat.sub_zero, still_comp, still_still,
    ← still_comp, symm_comp_self, still_refl]

namespace Good

variable {r : SlotFrame} (h : r.Good W K n p)
include h

theorem n_pos : 0 < n := by linarith only [h.n_lb]

theorem one_le : 1 ≤ p := by linarith only [h.n_lb, h.p_lb]

theorem p_pos : 0 < p := h.n_pos.trans_le h.p_lb

theorem total : r.time K ≤ p :=
  h.span.2.trans (by linarith only [h.n_lb, h.p_lb])

theorem shrink {i a} (hi : i ≤ K) (ha : a ≤ W) :
    (r.knots i a).arm.l ≤ 1 / 2 :=
  (h.knot i hi a ha).len.2.trans ((div_le_div_iff₀ h.n_pos (by norm_num)).mpr (by
    linarith only [h.n_lb]))

theorem time_mono (i j) (hij : i ≤ j) (hj : j ≤ K) : r.time i ≤ r.time j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j ≤ K := by omega
    apply (ih hj').trans
    rw [time_succ]
    exact le_add_of_nonneg_right (h.knot j hj' 0 (Nat.zero_le _)).nonneg

theorem time_mem {i} (hi : i ≤ K) : r.time i ∈ Icc 0 (r.time K) :=
  ⟨r.time_zero.symm.trans_le (h.time_mono _ _ i.zero_le hi), h.time_mono _ _ hi le_rfl⟩

theorem sliceTime_mem {i} (hi : i ≤ K) {s} (hs : s ∈ Icc 0 1) :
    r.sliceTime i s ∈ Icc (r.time i) (r.time (i + 1)) := by
  have hd := (h.knot i hi 0 W.zero_le).nonneg
  rw [sliceTime, time_succ]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hs.1 hd),
    add_le_add le_rfl (mul_le_of_le_one_left hd hs.2)⟩

/-- Squared-length times duration is invariant along a column. -/
private theorem invariant {i a} (hi : i ≤ K) (ha : a < W) :
    (r.place W i a).l ^ 2 * (r.knots i a).duration =
    (r.place W i (a + 1)).l ^ 2 * (r.knots i (a + 1)).duration := by
  rw [place_link r ha, l_comp, h.sync i hi a ha, mul_pow, mul_assoc]

private theorem marching {i} (hi : i < K) (a) (ha : a ≤ W) :
    (r.place W i a).March (r.place W (i + 1) a)
      ((r.place W i a).l ^ 2 * (r.knots i a).duration) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [place_top, place_top]
    exact March.static rfl
  | of_succ a ha ih =>
    rw [h.invariant hi.le ha, place_link r ha, place_link r ha]
    exact ih.comp (h.march i hi a ha) rfl

theorem len_zero (i) (hi : i ≤ K) : (r.place W i 0).l = 1 := by
  induction i with
  | zero => exact congrArg Frame.l (anchor r W)
  | succ i ih =>
    rw [(h.marching hi 0 (Nat.zero_le _)).len, ih (by omega)]

theorem synced (i) (hi : i ≤ K) (a) (ha : a ≤ W) :
    (r.knots i 0).duration = (r.place W i a).l ^ 2 * (r.knots i a).duration := by
  induction a with
  | zero => simp [h.len_zero i hi]
  | succ a ih => rw [← h.invariant hi ha, ← ih (by omega)]

theorem advance (i) (hi : i < K) (a) (ha : a ≤ W) :
    (r.place W i a).March (r.place W (i + 1) a) (r.knots i 0).duration := by
  rw [h.synced i hi.le a ha]
  exact h.marching hi a ha

private theorem len' (i) (hi : i ≤ K) (a) (ha : a ≤ W) :
    (r.place W i a).l ∈ Set.Icc ((n / 2) ^ a) ((2 * n) ^ a) := by
  induction a with
  | zero => simp [h.len_zero i hi]
  | succ a ih =>
    have ih' := ih (by omega)
    rw [place_link r ha, l_comp] at ih'
    obtain ⟨hl, hu⟩ := (h.knot i hi (a + 1) ha).len
    rw [one_div] at hl
    rw [← inv_div] at hu
    rw [pow_succ, pow_succ]
    have := h.n_pos
    constructor
    · rw [← div_inv_eq_mul, div_le_iff₀ (inv_pos.mpr (by positivity))]
      exact ih'.1.trans (mul_le_mul_of_nonneg_left hu (Frame.pos _).le)
    · rw [← div_inv_eq_mul, le_div_iff₀ (inv_pos.mpr (by positivity))]
      exact (mul_le_mul_of_nonneg_left hl (Frame.pos _).le).trans ih'.2

theorem len (i) (hi : i ≤ K) (a) (ha : a ≤ W) :
    (r.place W i a).l ∈ Set.Icc (n ^ a / p) (p * n ^ a) := by
  have hs := h.len' i hi a ha
  rw [div_pow, mul_pow] at hs
  have hw : (2 : ℝ) ^ a ≤ p := (pow_le_pow_right₀ (by norm_num) ha).trans h.width
  have hn : 0 ≤ n ^ a := pow_nonneg h.n_pos.le _
  exact ⟨(div_le_div_of_nonneg_left hn (by positivity) hw).trans hs.1,
    hs.2.trans (mul_le_mul_of_nonneg_right hw hn)⟩

theorem grow (i) (hi : i ≤ K) (a) (ha : a ≤ W) : 1 ≤ (r.place W i a).l :=
  (one_le_pow₀ (by linarith only [h.n_lb])).trans (h.len' i hi a ha).1

/-- Uniform bound on boost in a site's own units as we go from parent
to child: lengths shrink at least geometrically. -/
theorem boost (i) (hi : i ≤ K) (a) (ha : a ≤ W) :
    (r.place W i a).l * ‖(r.place W i a).u‖ ≤ p := by
  induction ha using Nat.decreasingInduction with
  | self =>
    simpa [place_top, root] using h.p_pos.le
  | of_succ a ha ih =>
    let F := r.place W i (a + 1)
    let G := (r.knots i (a + 1)).arm
    rw [place_link r ha, l_comp, mul_comm _ G.l, mul_assoc]
    calc
      _ ≤ G.l * (F.l * (‖F.u‖ + ‖F.l⁻¹ • F.R G.u‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) F.pos.le) G.pos.le
      _ = G.l * (F.l * ‖F.u‖ + ‖G.u‖) := by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr F.pos.le), F.rot.norm, mul_add,
          mul_inv_cancel_left₀ F.ne]
      _ ≤ G.l * (p + p) :=
        mul_le_mul_of_nonneg_left (add_le_add ih (h.knot i hi _ ha).boost) G.pos.le
      _ ≤ (1 / 2) * (p + p) :=
        mul_le_mul_of_nonneg_right (h.shrink hi ha) (add_nonneg h.p_pos.le h.p_pos.le)
      _ = p := by ring

private theorem zero_drift (i) (hi : i ≤ K) : ‖(r.place W i 0).c‖ ≤ r.time i * p := by
  induction i with
  | zero =>
    have e : (r.place W 0 0).c = 0 := congrArg Frame.c (anchor r W)
    simp [e]
  | succ i ih =>
    rw [(h.advance i hi 0 (Nat.zero_le _)).center, time_succ, add_mul]
    have hi' : i ≤ K := by omega
    apply (norm_add_le _ _).trans (add_le_add (ih hi') ?_)
    have hn := (h.knot i hi' 0 (Nat.zero_le _)).nonneg
    rw [norm_smul_of_nonneg hn]
    apply mul_le_mul_of_nonneg_left _ hn
    simpa [h.len_zero i hi'] using h.boost i hi' 0 (Nat.zero_le _)

private theorem center_bound {F G : Frame}
    (hs : G.l ≤ 1 / 2) (hc : ‖G.c‖ ≤ p)
    (hi : ‖(F.comp G).c‖ ≤ p ^ 2 * (F.comp G).l) :
    ‖F.c‖ ≤ p ^ 2 * F.l := by
  calc
    ‖F.c‖ = ‖(F.comp G).c - F.l • F.R G.c‖ := by simp [space]
    _ ≤ ‖(F.comp G).c‖ + F.l * ‖G.c‖ := by
      simpa [norm_smul_of_nonneg F.pos.le, F.rot.norm] using
        (norm_sub_le (F.comp G).c (F.l • F.R G.c))
    _ ≤ p ^ 2 * (F.l * (1 / 2)) + F.l * p := add_le_add
      (hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs F.pos.le)
        (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left hc F.pos.le)
    _ = (p ^ 2 / 2 + p) * F.l := by ring
    _ ≤ p ^ 2 * F.l := by
      have hp : 4 ≤ p := h.n_lb.trans h.p_lb
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hp]) F.pos.le

/-- Similarly the origin estimate propagates in the child-to-parent direction.
Start with the youngest site's total drift. -/
theorem center (i) (hi : i ≤ K) (a) (ha : a ≤ W) :
    ‖(r.place W i a).c‖ ≤ p ^ 2 * (r.place W i a).l := by
  induction a with
  | zero =>
    rw [h.len_zero i hi, mul_one, pow_two]
    exact (h.zero_drift i hi).trans (mul_le_mul_of_nonneg_right
      ((h.time_mono i K hi le_rfl).trans h.total) h.p_pos.le)
  | succ a ih =>
    apply h.center_bound (h.shrink hi ha) (h.knot i hi _ ha).center
    rw [← place_link r ha]
    exact ih (by omega)

theorem column (i) (hi : i ≤ K) : (r.knots i).Placed n p W (r.place W i) where
  link := fun _ ha => place_link r ha
  len_zero := h.len_zero i hi
  len := h.len i hi
  one_le := h.grow i hi
  center := h.center i hi
  boost := h.boost i hi
  top := by simp [place_top, root]

private theorem len_out : (r.out W K).l = (r.knots K 0).arm.l := by
  rw [out, l_comp, h.len_zero K le_rfl, one_mul]

theorem ratio : (r.out W K).l ∈ Icc (1 / (2 * n)) (2 / n) :=
  h.len_out.symm ▸ (h.knot K le_rfl 0 (Nat.zero_le _)).len

theorem half : (r.out W K).l ≤ 1 / 2 :=
  h.len_out.symm ▸ h.shrink le_rfl (Nat.zero_le _)

theorem shift : ‖(r.out W K).c‖ ≤ p ^ 3 := by
  rw [out, c_comp, space]
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg (Frame.pos _).le, (r.place W K 0).rot.norm,
    h.len_zero K le_rfl, one_mul]
  have hc := h.center K le_rfl 0 (Nat.zero_le _)
  rw [h.len_zero K le_rfl, mul_one] at hc
  calc
    _ ≤ p ^ 2 + p := add_le_add hc (h.knot K le_rfl _ (Nat.zero_le _)).center
    _ ≤ p ^ 3 := by
      have hp : 4 ≤ p := h.n_lb.trans h.p_lb
      nlinarith only [hp, mul_le_mul_of_nonneg_left hp (sq_nonneg p)]

end Good

/-! ## Frames across an epoch boundary -/

/-- Site velocity readout. -/
def u (r : SlotFrame) (W : ℕ) (e : Epoch) (v : ℝ → R3 → R3) (i a : ℕ) : R3 → R3 :=
  (r.place W i a).vel (e.rescale v (r.time i))

/-- New epoch determined by outgoing frame. -/
def next (r : SlotFrame) (W K : ℕ) (e : Epoch) : Epoch :=
  ⟨e.timeLab (r.time K), (e.f.comp (r.out W K)).still, rfl⟩

variable {r r' : SlotFrame} {e e' : Epoch} {v : ℝ → R3 → R3}

theorem rescale (he : e' = r.next W K e) :
    e'.rescale v 0 = (r.out W K).pull (e.rescale v (r.time K)) := by
  rw [Epoch.rescale, Epoch.timeLab_zero, he, Epoch.rescale, ← pull_comp]
  rfl

/-- Spatial frames agree on overlap. -/
theorem Joins.overlap (h : r.Joins W K r') (a : ℕ) (ha : a < W) :
    ((r.out W K).comp (r'.place W 0 (a + 1))).still = (r.place W K a).still := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have below : ((r.out W K).comp (r'.place W 0 a)).still =
        ((r.place W K a).comp (r.knots K a).arm).still := by
      cases a with
      | zero => rw [still_comp, anchor, comp_refl, out]
      | succ a =>
        have ha' : a < W := by omega
        rw [← place_link r ha']
        exact ih a (Nat.lt_succ_self _) ha'
    rw [place_link r' ha, ← Frame.comp_assoc, still_comp, h _ ha,
      still_comp (r.place W K a)] at below
    exact (r.knots K a).arm.still.comp_right_injective below

section
variable (he : e' = r.next W K e) (hs : ContDiff ℝ ∞ (e.rescale v (r.time K)))
include he hs

theorem curl_start (r' : SlotFrame) (a : ℕ) :
    curl (r'.u W e' v 0 a) =
      ((r.out W K).comp (r'.place W 0 a)).still.vort (curl (e.rescale v (r.time K))) := by
  rw [SlotFrame.u, time_zero, rescale he, curl_vel _ ((smooth_pull _ hs).differentiable (by decide)),
    curl_pull _ (hs.differentiable (by decide)), ← vort_comp]
  rfl

theorem curl_issue (r' : SlotFrame) :
    curl (r'.u W e' v 0 0) = (r.knots K 0).arm.vort (curl (r.u W e v K 0)) := by
  rw [curl_start he hs, still_comp, anchor, comp_refl, out, SlotFrame.u,
    curl_vel _ (hs.differentiable (by decide)), ← vort_comp]
  rfl

theorem curl_survive (hj : r.Joins W K r') (a) (ha : a < W) :
    curl (r'.u W e' v 0 (a + 1)) = curl (r.u W e v K a) := by
  rw [curl_start he hs, hj.overlap a ha, SlotFrame.u, curl_vel _ (hs.differentiable (by decide))]
  rfl

end

/-! ## Causality -/

/-- Agreement through one column. -/
def Agree (r : SlotFrame) (W i : ℕ) (r' : SlotFrame) : Prop :=
  ∀ j ≤ i, ∀ a ≤ W, r.knots j a = r'.knots j a

namespace Agree

variable {i : ℕ} (h : r.Agree W i r')
include h

theorem time : r.time i = r'.time i :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj).le 0 (Nat.zero_le _)]

theorem place : r.place W i = r'.place W i := by
  have eq j (hj : j ≤ i) d a (ha : a + d ≤ W) :
      fwd (r.knots j) d a = fwd (r'.knots j) d a := by
    induction d generalizing a with
    | zero => rfl
    | succ d ih => rw [fwd, fwd, ih _ (by omega), h j hj _ (by omega)]
  funext a
  unfold SlotFrame.place root
  split
  · rw [eq 0 (Nat.zero_le _) W 0 (by omega), eq i le_rfl _ _ (by omega)]
  · rfl

theorem next : r.next W i = r'.next W i := by
  unfold SlotFrame.next out
  rw [h.place, h.time, h i le_rfl 0 (Nat.zero_le _)]

end Agree
end SlotFrame

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
