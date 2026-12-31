module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Extension

-- internal

/-!
# Preliminary periodic frame: pointwise dictionary

For a valid pose, push forward the central phase `−v` from aligned
to Eulerian coordinates. On aligned points near the focus with
longitudinal coordinate zero, Eulerian position lies on the graph;
momentum is a multiple of the graph normal. Tracking a mark
specifies the cotangent action on the central phase gradient
and the angular derivatives of this action, at the pole, modulo
normalizations and radial terms. This determines the graph through
two derivatives plus angular axes, once normalizations are fixed.
The compatibility conditions on mark data (tangency to the graph
and symmetry of the reconstructed Hessian) follow from slow isotropy.

Main result `FrameDomain.prelim`; the corresponding dynamical
calculation is in `FrameMark`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
noncomputable section

open Cyl Filter Topology

/-! ## Definitions for periodic frames -/

@[expose] public section

/-- The metric regularity assumptions for periodic frames. -/
structure FrameDomain (c : Config) (g : GField) (L : ℝ) : Prop where
  pos : 0 < L
  periodic : Periodic g L
  good : ∀ x ∈ tube 0.3, TemporalAt ((c.N : ℕ∞)+2) g x
  one : 1 ≤ c.N

variable {c : Config}

/-- A periodic frame at given rates. -/
structure Framed (g : GField) (L : ℝ) (v : Rates) (z : ℝ → Frame c) : Prop where
  periodic : Function.Periodic z L
  valid : ∀ t, (z t).Valid
  deriv : ∀ t, HasDerivAt z (frameVel g v t (z t)) t
  ordered : v.Ordered

/-- Tighter margins for the construction of a mark. -/
structure TightFrame (z : Frame c) : Prop where
  valid : z.Valid
  near : ‖z.1.center - focus‖ < 0.01
  axes : ∀ (i j : Fin 2), j ≠ i → |z.1.axes j i| < 0.1 * z.1.axes i i

/-- Equality on the preliminary (lowest-degree) coefficients:
graph through degree two, angular through degree one, slope, angle. -/
def SameSmall (z w : ℝ → Frame c) : Prop :=
  ∀ (t : ℝ) (r : Row c), r.height < 6 → r.get (z t) = r.get (w t)

end

/-! ## Moment and angular variation -/

open scoped Accelerate FastAdditive

variable {c : Config} {p : Pose c}

namespace FrameAux
open Extensions

-- begin internal

def grad (p : Pose c) (y : X 2) : X 2 := fun i => pd i p.graph y
def hess (p : Pose c) : Mat 2 := jac (grad p) 0
def col (A : Mat 2) (i : Fin 2) : X 2 := fun j => A j i

theorem graph (p : Pose c) (x) : CAt ⊤ p.graph x :=
  (p.smooth_graph x).right

theorem angular (p : Pose c) (x) : CAt ⊤ p.angular x :=
  (p.smooth_angular x).right

theorem ggrad (p : Pose c) (x) : CAt ⊤ (grad p) x :=
  contDiffAt_pi.mpr fun i => (graph p x).pd i le_top

theorem dgraph (p : Pose c) (x v) :
    fderiv ℝ p.graph x v = grad p x ⬝ᵥ v := by
  rw [dotProduct_comm, fderiv_eq_sum]; rfl

theorem hess_apply (p : Pose c) (i j) : hess p i j = pd j (pd i p.graph) 0 :=
  pd_apply j ((ggrad p 0).diff le_top) i |>.symm

/-- Momentum at a point of model validity. -/
theorem moment (hp : p.Valid) (x : X 3) (hx : p.fwd =ᶠ[𝓝 x] p.model) :
    (p.cot (x, -X.cons 1 0)).2 =
      p.slope⁻¹ • X.cons (-1) (grad p (X.tail (p.fwd x - focus) - p.angular 0)) := by
  let y z := X.tail (p.fwd z - focus) - p.angular 0
  have all (w : X 3) :
      w ⬝ᵥ (p.cot (x, -X.cons 1 0)).2 =
        w ⬝ᵥ (p.slope⁻¹ • X.cons (-1) (grad p (y x))) := by
    let u := (jac p.fwd x).inv.mv w
    have du : fderiv ℝ p.fwd x u = w :=
      (jac_mv _ _ _).symm.trans (Mat.mv_inv_mv (hp.fwd_det x).ne' _)
    -- Differentiate model identity
    --   slope * vertical_src = vertical_tgt − graph(y).
    have dx := hasDerivAt_affine x u 0
    have df := ((hp.fwd_reg x).diff le_top).along_path dx (by simp)
    rw [du] at df
    have dz := df.sub_const focus
    have dy := dz.xtail.sub_const (p.angular 0)
    have dg := ((graph p (y x)).diff le_top).along_path dy (by simp [y])
    rw [dgraph] at dg
    have eu : p.slope * u 0 = w 0 - grad p (y x) ⬝ᵥ X.tail w := by
      refine ((hasDerivAt_pi.mp (dx.sub_const focus) 0).const_mul _).unique
        (((hasDerivAt_pi.mp dz 0).sub dg).congr_of_eventuallyEq ?_)
      have cv := dx.continuousAt.tendsto
      rw [zero_smul, add_zero] at cv
      filter_upwards [cv.eventually hx] with t ht
      simp [ht, Pose.model, here]
    dsimp only [Pose.cot]
    rw [Mat.dot_tp_mv, neg_dotProduct, dotProduct_smul, dotProduct_comm w,
      X.dot_tail, X.dot_tail (X.cons (-1) _)]
    simp only [X.cons_zero, one_mul, X.tail_cons, zero_dotProduct, add_zero, neg_mul,
      smul_eq_mul]
    rw [show -w 0 + _ = -(p.slope * u 0) from by rw [eu]; abel,
      mul_neg, inv_mul_cancel_left₀ hp.pos.ne']
  ext i
  simpa using! all (Pi.single i 1)

theorem line (hp : p.Valid) :
    ∀ᶠ θ in 𝓝 0,
      p.cot (here 0 θ, -X.cons 1 0) =
        let y := p.angular θ - p.angular 0
        (here (p.graph y) (p.angular θ), p.slope⁻¹ • X.cons (-1) (grad p y)) := by
  have t : Tendsto (here 0) (𝓝 0) (𝓝 focus) := by
    have c : Continuous (here 0) :=
      continuous_const.add (continuous_const.xcons continuous_id)
    simpa [here] using c.tendsto 0
  filter_upwards [t.eventually hp.fwd_germ.eventuallyEq_nhds] with θ h
  refine Prod.ext ?_ ?_
  · dsimp only [Pose.cot]
    rw [h.eq_of_nhds]
    simp [Pose.model, here]
  · rw [moment hp _ h, h.eq_of_nhds]
    simp [Pose.model, here]

theorem ray (hp : p.Valid) :
    p.ray = (here (p.graph 0) (p.angular 0),
      p.slope⁻¹ • X.cons (-1) (grad p 0)) := by
  simpa [Pose.ray, lift, pole, here] using (line hp).self_of_nhds

theorem tangent (hp : p.Valid) (i) :
    p.rayTangent i =
      (X.cons (grad p 0 ⬝ᵥ col p.axes i) (col p.axes i),
        p.slope⁻¹ • X.cons 0 (col ((hess p).mm p.axes) i)) := by
  -- Differentiate the identity in line, along θ = t • e.
  -- b = angular derivative along this path at the origin.
  let e := axis (X 2) i
  let b := col p.axes i
  have dx := hasDerivAt_affine 0 e 0
  have da := ((angular p 0).diff le_top).along_path dx (by simp)
  change HasDerivAt _ b _ at da
  have dy := da.sub_const (p.angular 0)
  have dg := ((graph p 0).diff le_top).along_path dy (by simp)
  have dd := ((ggrad p 0).diff le_top).along_path dy (by simp)
  rw [dgraph] at dg
  rw [← jac_mv] at dd
  have right := ((dg.xcons da).const_add focus).prodMk
    (((hasDerivAt_const _ (-1)).xcons dd).const_smul p.slope⁻¹)
  have src := (((hasDerivAt_const _ 0).xcons dx).const_add focus).prodMk
    (hasDerivAt_const _ (-X.cons 1 (0 : X 2)))
  have aix : X.cons 0 e = axis (X 3) i.succ := by
    change X.cons 0 (Pi.single i 1) = Pi.single i.succ 1
    ext k; cases k using Fin.cases <;> simp [Pi.single_apply]
  rw [aix] at src
  have left := ((hp.smooth_cot (lift pole)).right.diff le_top).along_path src
    (by simp [lift, pole])
  have cv := dx.continuousAt.tendsto
  rw [zero_smul, add_zero] at cv
  exact left.unique (right.congr_of_eventuallyEq (cv.eventually (line hp)))

-- end internal

public theorem tangent_vert (hp : p.Valid) (i) : (p.rayTangent i).2 0 = 0 := /-impl-/ by
  simp [tangent hp]

public theorem tangent_axes (hp : p.Valid) (i j : Fin 2) :
    (p.rayTangent i).1 j.succ = p.axes j i := /-impl-/ by simp [tangent hp, col]

end FrameAux

/-! ## Basic consequences -/

section
open FrameAux

variable {g : GField} {L : ℝ} {m : Mark}
  {z : ℝ → Frame c}

public theorem Tracks.slow_axes (trk : Tracks m z) (vz : ∀ t, (z t).Valid)
    (i j : Fin 2) (t : ℝ) :
    (z 0).1.axes i i * (m.slow i t).1 j.succ = (z t).1.axes j i := /-impl-/ by
  obtain ⟨r, e⟩ := trk.slow i t
  simpa [Ray.dil, tangent_axes (vz t)] using
    congrArg (fun a : Ray.Phase 3 => a.1 j.succ) e

public theorem Tracks.center (trk : Tracks m z) (t) : (z t).1.center = (m.z t).1 := /-impl-/ by
  rw [trk.ray]; rfl

public theorem Tracks.x (trk : Tracks m z) (t) : m.x t = (z t).1.event t := /-impl-/
  congrArg (X.cons t) (trk.center t).symm

public theorem isOpen_tightFrame : IsOpen {w : Frame c | TightFrame w} := /-impl-/ by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  change TightFrame z at hz
  have cc : ContinuousAt (fun w : Frame c => w.1.center) z :=
    (hz.valid.smooth_fwd focus).left.continuousAt.comp continuousAt_fst
  filter_upwards [continuousAt_fst.eventually hz.valid.eventually,
    (cc.sub continuousAt_const).norm.eventually (gt_mem_nhds hz.near),
    continuousAt_fst.eventually (Pose.eventually_axes hz.axes)]
    using fun w a b c => ⟨a, b, c⟩

public theorem Tracks.tightFrame (trk : Tracks m z) (hm : IsMark g L m)
    (vz : ∀ t, (z t).Valid) (t : ℝ) : TightFrame (z t) := /-impl-/ by
  refine ⟨vz t, (trk.center t).symm ▸ hm.focused t, fun i j h => ?_⟩
  have p := (vz 0).axes_pos i
  rw [← trk.slow_axes vz i j t, ← trk.slow_axes vz i i t, abs_mul,
    abs_of_pos p, mul_left_comm (0.1 : ℝ)]
  exact mul_lt_mul_of_pos_left (hm.slope i j h t) p

public theorem Pose.Valid.event_mem (hp : p.Valid) (t) : p.event t ∈ tube 0.3 := /-impl-/ by
  exact (hp.rad_event_lt t).le.trans (by norm_num)

public theorem FrameDomain.markDomain (dom : FrameDomain c g L) : MarkDomain g L := /-impl-/ by
  have h : 3 ≤ (c.N : ℕ∞) + 2 := by exact_mod_cast Nat.add_le_add_right dom.one 2
  exact ⟨dom.pos, dom.periodic, fun x hx =>
    ⟨(dom.good x hx).smooth.of_le (WithTop.coe_le_coe.mpr h),
      (dom.good x hx).eventually_temporal⟩⟩

public theorem Tracks.unique (trk : Tracks m z) (hm : IsMark g L m) (dom : MarkDomain g L)
    {n : Mark} (trk' : Tracks n z) (hn : IsMark g L n) : m = n := /-impl-/
  hm.unique dom hn (by rw [trk.ray, trk'.ray])

end

namespace FrameAux
open scoped Est

-- begin internal

/-! ## Encoding jets

These lemmas absorb the bookkeeping with multiindices. We use low entries
of a frame for graph value, gradient and Hessian, angular location and axes;
these can be freely prescribed provided the Hessian is symmetric.
-/

def quad (s : ℝ) (g : X 2) (H : Mat 2) : List (Fin 2) → ℝ
  | [] => s
  | [i] => g i
  | [i, j] => H j i
  | _ => 0

/-- To read symmetric low coefficients, it's enough to test
the canonical word of each multiindex. -/
theorem quad_read {s : ℝ} {g : X 2} {H : Mat 2} (hs : H.Symm)
    (F : List (Fin 2) → ℝ) (hp : ∀ ⦃w v⦄, w.Perm v → F w = F v)
    {m n : ℕ} (hm : m ≤ 2) (hn : m ≤ n)
    (h : ∀ a : AM n, a.deg ≤ m → F a.list = quad s g H a.list)
    (w) (hw : w.length ≤ m) : F w = quad s g H w := by
  let a := AM.counts ⟨w, hw.trans hn⟩
  have p : a.list.Perm w := AM.perm_counts _
  rw [hp p.symm, h a (by rw [← AM.length_list, p.length_eq]; exact hw)]
  generalize a.list = v at p
  match w with
  | [] => rw [List.perm_nil.mp p]
  | [i] => rw [show v = [i] from by simpa using p]
  | [i, j] =>
    rcases List.perm_pair.mp p with rfl | rfl
    · rfl
    · exact hs i j
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hw; omega

theorem quad_smooth {s : ℝ → ℝ} {g : ℝ → X 2} {H : ℝ → Mat 2} {t : ℝ}
    (hs : CAt 1 s t) (hg : CAt 1 g t) (hH : CAt 1 H t) (w) :
    CAt 1 (fun u => quad (s u) (g u) (H u) w) t := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> dsimp only [quad] <;> est

def encode (c : Config) (off : X 3) (s : ℝ) (A : Mat 2) (g : X 2) (H : Mat 2)
    (spin : ℝ) : Frame c :=
  (fun
    | .vert => s
    | .angular i a => quad (off i.succ) (A i) 0 a.list
    | .pure a => quad (off 0) g H a.list, spin)

def Small (z w : Frame c) : Prop :=
  ∀ r : Row c, r.height < 6 → r.get z = r.get w

structure Encoded (z : Frame c) (off : X 3) (s : ℝ) (A : Mat 2) (g : X 2) (H : Mat 2)
    (spin : ℝ) : Prop where
  pos : X.cons (z.1.graph 0) (z.1.angular 0) = off
  slope : z.1.slope = s
  axes : z.1.axes = A
  grad : FrameAux.grad z.1 0 = g
  hess : FrameAux.hess z.1 = H
  spinEq : z.2 = spin

theorem encode_iff {z : Frame c} {off s A g H spin} (hn : 1 ≤ c.N)
    (hs : Mat.Symm H) :
    Small z (encode c off s A g H spin) ↔ Encoded z off s A g H spin := by
  constructor
  · intro e
    have ang (i : Fin 2) := quad_read (s := off i.succ) (g := A i) (H := 0) (fun _ _ => rfl)
      (fun w => pds w z.1.angular 0 i)
      (fun _ _ p => congrFun (pds_perm p ((angular z.1 0).lower le_top)) i) (by decide) hn
      (fun a ha => (z.1.pds_angular a i).trans
        (e (some (.angular i a)) (by rw [Row.height]; omega)))
    have gr := quad_read (s := off 0) (g := g) hs (fun w => pds w z.1.graph 0)
      (fun _ _ p => pds_perm p ((graph z.1 0).lower le_top)) le_rfl (Nat.add_le_add_right hn 1)
      (fun a ha => (z.1.pds_graph a).trans (e (some (.pure a)) (by rw [Row.height]; omega)))
    refine ⟨?_, e (some .vert) (by simp [Row.height]), ?_, ?_, ?_,
      e none (by simp [Row.height])⟩
    · ext k; cases k using Fin.cases
      · rw [X.cons_zero]; exact gr [] (by simp)
      · rw [X.cons_succ]; exact ang _ [] (by simp)
    · exact funext fun i => funext fun j => ang i [j] (by simp)
    · exact funext fun i => gr [i] (by simp)
    · exact funext fun i => funext fun j => (hess_apply ..).trans (gr [j, i] (by simp))
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (_ | (_ | a | ⟨i, a⟩)) h
    · rfl
    · rfl
    · simp only [Row.get, encode, X.cons_zero]
      rw [← z.1.pds_graph a]
      rw [Row.height, ← AM.length_list] at h
      generalize a.list = w at h
      match w with
      | [] => rfl
      | [_] => rfl
      | [_, _] => exact (hess_apply ..).symm
      | _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega
    · simp only [Row.get, encode, X.cons_succ]
      rw [← z.1.pds_angular a]
      rw [Row.height, ← AM.length_list] at h
      generalize a.list = w at h
      match w with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => simp only [List.length_cons] at h; omega

/-! ## Construction from a mark

The pin d fixes four normalization freedoms. We use it to scale
the ray and its two slow vectors, then remove the radial component
of slow tangent momenta (unique multiple of the ray momentum making
vertical component zero).

Notation: `q` is ray momentum, `b` minus its vertical component, `y` the
gradient read from its direction. `U` is a rescaled tangent (slow position),
`P` its momentum variation; `W` the latter adjusted by a multiple of `q`.
`B` and `D` are their angular parts in matrix form, `H` the resulting Hessian.
-/

namespace Make

section Data
variable (m : Mark)

def q (t : ℝ) := (m.z t).2
def x (t : ℝ) := (m.z t).1
def b (t : ℝ) := -q m t 0
def y (t : ℝ) := (b m t)⁻¹ • X.tail (q m t)

def k (d : X 4) (i : Fin 2) := d i.castSucc.succ

variable (d : X 4)

def s (t : ℝ) := d 0 / b m t
def U (t : ℝ) (i : Fin 2) := k d i • (m.slow i t).1
def P (t : ℝ) (i : Fin 2) := k d i • (m.slow i t).2
def rho (t : ℝ) (i : Fin 2) := P m d t i 0 / q m t 0
def W (t : ℝ) (i : Fin 2) := P m d t i - rho m d t i • q m t
def B (t : ℝ) : Mat 2 := fun j i => U m d t i j.succ
def D (t : ℝ) : Mat 2 := fun j i => W m d t i j.succ
def H (t : ℝ) : Mat 2 := (b m t)⁻¹ • (D m d t).mm (B m d t).inv

def frame (c : Config) (t : ℝ) : Frame c :=
  encode c (x m t - focus) (s m d t) (B m d t) (y m t)
    (H m d t) (m.angle t + d 3)

def Carries (z : ℝ → Frame c) :=
  ∀ t, Encoded (z t) (x m t - focus) (s m d t) (B m d t) (y m t)
    (H m d t) (m.angle t + d 3)

end Data

variable {m : Mark} {d : X 4} {g : GField} {L : ℝ}
  (hm : IsMark g L m) (dom : MarkDomain g L)
  (ds : 0 < d 0) (dk : ∀ i, 0 < k d i)

include hm

theorem pos (t) : 0 < b m t := neg_pos.mpr (hm.neg t)
theorem ne (t) : q m t 0 ≠ 0 := (hm.neg t).ne

theorem qy (t) : q m t = b m t • X.cons (-1) (y m t) := by
  apply X.ext_tail
  · simp [b]
  · rw [X.tail_smul, X.tail_cons, y, smul_inv_smul₀ (pos hm t).ne']

theorem W₀ (t) (i) : W m d t i 0 = 0 := by
  simp [W, rho, ne hm]

section
include dk

theorem axes (t) (i j) (h : j ≠ i) :
    |B m d t j i| < 0.2 * B m d t i i := by
  have h' := mul_lt_mul_of_pos_left (hm.slope i j h t) (dk i)
  simp only [B, U, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (dk i)]
  linarith only [h', mul_pos (dk i) (hm.slow_pos i t)]

theorem det (t) : (B m d t).det ≠ 0 :=
  (Pose.axes_facts (axes hm dk t)).2.ne'

end

section
include dom

theorem tangent_q (t) (i) : q m t ⬝ᵥ U m d t i = 0 := by
  have h := hm.taut_slow dom t i
  unfold Ray.taut at h
  rw [q, U, dotProduct_smul, h, smul_zero]

theorem tangent_x (t) (i) :
    U m d t i = X.cons (y m t ⬝ᵥ col (B m d t) i) (col (B m d t) i) := by
  have h := tangent_q (d := d) hm dom t i
  rw [qy hm t, smul_dotProduct] at h
  have h' := (smul_eq_zero.mp h).resolve_left (pos hm t).ne'
  rw [X.dot_tail, X.cons_zero, X.tail_cons, neg_one_mul, neg_add_eq_zero] at h'
  exact (X.cons_tail _).symm.trans (by rw [h']; rfl)

theorem sym (t) : ((B m d t).tp.mm (D m d t)).Symm := by
  have e (i j) : (B m d t).tp.mm (D m d t) i j =
      k d j * (k d i * ((m.slow j t).2 ⬝ᵥ (m.slow i t).1)) := by
    trans W m d t j ⬝ᵥ U m d t i
    · rw [X.dot_tail, W₀ hm, zero_mul, zero_add, dotProduct_comm]
      rfl
    · rw [W, sub_dotProduct, smul_dotProduct, tangent_q hm dom, smul_zero, sub_zero,
        P, U, smul_dotProduct, dotProduct_smul]
      rfl
  intro i j
  have h := hm.omega_slow dom t i j
  rw [Ray.omega, Ray.taut, Ray.taut, sub_eq_zero] at h
  rw [e, e, h, mul_left_comm]

include dk in
theorem sym_h (t) : (H m d t).Symm := by
  have h := (sym (d := d) hm dom t).pull (B m d t).inv
  unfold Mat.pull at h
  simp only [← Mat.mm_assoc, ← Mat.tp_mm, Mat.mm_inv (det hm dk t), Mat.tp_one,
    Mat.one_mm] at h
  exact h.smul _

include dk in
theorem carries_iff (hn : 1 ≤ c.N) (z : ℝ → Frame c) :
    SameSmall z (frame m d c) ↔ Carries m d z :=
  forall_congr' fun t => encode_iff hn (sym_h hm dom dk t)

end

include dk in
theorem tangent_p (t) (i) :
    W m d t i = b m t • X.cons 0 (col ((H m d t).mm (B m d t)) i) := by
  rw [H, Mat.smul_mm, Mat.mm_assoc, Mat.inv_mm_self (det hm dk t), Mat.mm_one]
  apply X.ext_tail
  · simp [W₀ hm]
  · rw [X.tail_smul, X.tail_cons]
    exact (smul_inv_smul₀ (pos hm t).ne' _).symm

variable {z : ℝ → Frame c} (hz : Carries m d z)

omit hm in
theorem pin_iff :
    (z 0).pin = d ↔
      (z 0).1.slope = d 0 ∧ (∀ i, (z 0).1.axes i i = k d i) ∧ (z 0).2 = d 3 := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun i => by fin_cases i <;> rfl, rfl⟩
  · rintro ⟨e, h, l⟩
    ext i; fin_cases i
    · exact e
    · exact h 0
    · exact h 1
    · exact l

section
include hz

theorem pin : (z 0).pin = d := by
  rw [pin_iff, (hz 0).slope, (hz 0).axes, (hz 0).spinEq]
  simp [B, U, s, b, q, hm.norm_z, hm.norm_slow, hm.norm_angle]

include ds dk

theorem valid (t) : (z t).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Pose.model, here, (hz t).pos] using!
      (hm.focused t).trans (show (0.01 : ℝ) < 0.011 by norm_num)
  · rw [(hz t).slope]
    exact div_pos ds (pos hm t)
  · rw [(hz t).axes]
    exact axes hm dk t

include dom

theorem tracks : Tracks m z := by
  have he t : d 0 * (s m d t)⁻¹ = b m t := by
    rw [s, inv_div, mul_div_cancel₀ _ ds.ne']
  have vp := valid hm ds dk hz
  obtain ⟨ps, pa, pp⟩ := pin_iff.mp (pin hm hz)
  constructor
  · intro t
    rw [ps, ray (vp t), (hz t).slope, (hz t).grad]
    dsimp only [Ray.dil, here]
    rw [(hz t).pos, add_sub_cancel, smul_smul, he, ← qy hm]
    rfl
  · intro i t
    use rho m d t i
    rw [ps, pa, tangent (vp t), (hz t).axes, (hz t).slope,
      (hz t).grad, (hz t).hess, ← tangent_x hm dom]
    dsimp only [Ray.dil]
    rw [smul_smul, he, ← tangent_p hm dk]
    apply Prod.ext
    · exact (add_zero _).symm
    · exact (sub_add_cancel _ _).symm
  · intro t
    rw [pp, (hz t).spinEq, add_sub_cancel_right]

end

include dk in
theorem carries_of (trk : Tracks m z) (vp : ∀ t, (z t).Valid) (pin : (z 0).pin = d) :
    Carries m d z := by
  obtain ⟨ps, pa, pp⟩ := pin_iff.mp pin
  intro t
  have tr := trk.ray t
  rw [ps, ray (vp t)] at tr
  have tq : q m t =
      (d 0 * (z t).1.slope⁻¹) • X.cons (-1) (grad (z t).1 0) := by
    rw [mul_smul]
    exact congrArg Prod.snd tr
  have te : d 0 * (z t).1.slope⁻¹ = b m t := by
    rw [b, tq]
    simp
  have ta : (z t).1.axes = B m d t := by
    ext j i
    rw [← trk.slow_axes vp, pa]; rfl
  have tw (i) : W m d t i = d 0 • ((z t).1.rayTangent i).2 := by
    obtain ⟨r, e⟩ := trk.slow i t
    rw [pa, ps] at e
    have tp : P m d t i = d 0 • ((z t).1.rayTangent i).2 + r • q m t :=
      congrArg Prod.snd e
    have er : rho m d t i = r := by
      simp [rho, tp, tangent_vert (vp t), ne hm t]
    rw [W, tp, er, add_sub_cancel_right]
  refine ⟨?_, ?_, ta, ?_, ?_, ?_⟩
  · rw [x, tr]; simp [Ray.dil, here]
  · rw [s, eq_div_iff (pos hm t).ne', ← te, mul_left_comm,
      mul_inv_cancel₀ (vp t).pos.ne', mul_one]
  · rw [y, tq, te, X.tail_smul, X.tail_cons, inv_smul_smul₀ (pos hm t).ne']
  · have he : (H m d t).mm (B m d t) = (hess (z t).1).mm (B m d t) := by
      ext j i
      have e := tw i
      rw [tangent_p hm dk, tangent (vp t), ta] at e
      dsimp only at e
      rw [smul_smul, te] at e
      exact congrArg (fun x => X.tail x j)
        (smul_right_injective _ (pos hm t).ne' e)
    have e := congrArg (fun A => Mat.mm A (B m d t).inv) he.symm
    simpa [Mat.mm_assoc, Mat.mm_inv (det hm dk t)] using e
  · rw [trk.angle, pp, sub_add_cancel]

theorem period : Function.Periodic (frame m d c) L := by
  intro t
  unfold frame x H B D W rho P U s y b q Mark.z Mark.slow Mark.angle
  rw [hm.periodic t]

include dk dom

theorem smooth : ContDiff ℝ 1 (frame m d c) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have ha : CAt 1 m.a t :=
    ((hm.smooth (k := 1) (fun t => dom.good _ (hm.mem t))).of_le (by decide)).contDiffAt
  have hq : CAt 1 (q m) t := ha.fst.snd
  have hb : CAt 1 (b m) t := by unfold b; est
  have hy : CAt 1 (y m) t := by unfold y; est_core; exact (pos hm t).ne'
  have hs i : CAt 1 (m.slow i) t := contDiffAt_pi.mp ha.snd.fst i
  have hB : CAt 1 (B m d) t := by unfold B U; est
  have hp i : CAt 1 (fun u => P m d u i) t := by unfold P; est
  have hD : CAt 1 (D m d) t := by unfold D W rho; est_core; exact ne hm t
  have hH : CAt 1 (H m d) t :=
    (hb.inv (pos hm t).ne').smul (hD.mm (hB.matInv (det hm dk t)))
  have hx : CAt 1 (fun u => x m u - focus) t := ha.fst.fst.sub contDiffAt_const
  unfold frame encode
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) (ha.snd.snd.add contDiffAt_const)
  rintro (_ | a | ⟨i, a⟩)
  · exact (contDiffAt_const (c := d 0)).div hb (pos hm t).ne'
  · exact quad_smooth (contDiffAt_pi.mp hx 0) hy hH _
  · exact quad_smooth (contDiffAt_pi.mp hx i.succ) (contDiffAt_pi.mp hB i) contDiffAt_const _

end Make

-- end internal

end FrameAux

/-! ## Preliminary frame -/

open FrameAux

variable {g : GField} {L : ℝ} {m : Mark}
  {z : ℝ → Frame c}

/-- Preliminary construction of a periodic frame. The mark uniquely
specifies the lowest coefficients, and these give the corresponding
equations for free (see `Tracks.error`). -/
public theorem FrameDomain.prelim (dom : FrameDomain c g L) (hm : IsMark g L m)
    (d : X 4) (ds : 0 < d 0) (dl : 0 < d 1) (dr : 0 < d 2) :
    ∃ z : ℝ → Frame c, ContDiff ℝ 1 z ∧ Function.Periodic z L ∧
      ∀ w, (SameSmall w z ↔ Tracks m w ∧ (∀ t, (w t).Valid) ∧ (w 0).pin = d) := /-impl-/ by
  have hmD := dom.markDomain
  have dk i : 0 < Make.k d i := by fin_cases i; exact dl; exact dr
  refine ⟨_, Make.smooth hm hmD dk, Make.period hm, fun w =>
    (Make.carries_iff hm hmD dk dom.one w).trans ?_⟩
  exact ⟨fun h => ⟨Make.tracks hm hmD ds dk h, Make.valid hm ds dk h, Make.pin hm h⟩,
    fun h => Make.carries_of hm dk h.1 h.2.1 h.2.2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
