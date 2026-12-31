module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Harbor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Tiller -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Sticks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Ray rigging

`Rig` is our interface between the analytic and ODE sides of D13.
Here we prove a rig exists (`rig_exists`), translating our good-error
estimates back to port coordinates.

Estimates include derivative bounds in arbitrary directions,
particularly small *vertical* derivatives of the correction displacement, and
a lifting property for boundedness of phase tangents. There are
pointwise and ride-wise (cancellation) claims. In fact we recover
the pointwise ones from ride-wise estimates by passing a trivial
ride through the point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open Set Filter Ray Cyl
open scoped Accelerate
attribute [local instance] Run.curr

@[expose] public section

/-- The world space with coordinates regrouped (time, phase state).
In particular the direction flow is written as an ODE on phase states. -/
abbrev Port := ℝ × Phase 3

def board (z : Port) : W := (event z.1 z.2, z.2.2)

/-- Derivative of corrected state along the g-ray, minus the m-ray
vector field at the corrected state. -/
def lag (m g : Met) (c : Corr) (z : Port) : Phase 3 :=
  fderiv ℝ (Corr.act c) z (1, drhs g z.1 z.2) - drhs m z.1 (Corr.act c z)

variable [Cut] [Run] [Stage] [Cylinder]

/-- Pointwise tests at a direction. -/
structure RigAt (c : ℋ Corr) (z : ℋ Port) : Prop where
  speed : Bound (drhs hull z.1 z.2)
  accel {v : ℋ Port} : Bound v →
    Bound (fderiv ℝ (fun z : Port => (drhs hull z.1 z.2).1) z v)
  pos : Tiny (Corr.act c z - z.2)
  vertical {p : ℋ (X 3)} : Bound p →
    Tiny (fderiv ℝ (Corr.act c) z (0, 0, p) - fderiv ℝ Ray.dir z.2 (0, p))
  lift {v : ℋ (Phase 3)} : Ev (fderiv ℝ Ray.dir z.2 v = v) →
    Bound (fderiv ℝ (Corr.act c) z (0, v)) → Bound v
  push : Tiny (lag base hull c z)
  linear {v : ℋ Port} : Bound v → Bound (fderiv ℝ (lag base hull c) z v)
  redshift : Bound (Ray.rate hull z.1 z.2 - Ray.rate base z.1 z.2)
  spin : Ev (z.2.2 0 ≤ -0.8) →
    Bound (Cyl.spin hull z.1 z.2 - Cyl.spin base z.1 z.2)

/-- Tests on an arbitrary stick. -/
structure RigOn [GaugeLine] (c : ℋ Corr)
    (z v : ℋ (I → Port)) : Prop where
  linear : Osc (fun t => fderiv ℝ (lag base hull c) (z t) (v t))
  redshift : Osc (fun t => Ray.rate hull (z t).1 (z t).2 - Ray.rate base (z t).1 (z t).2)
  spin : Ev (∀ t, (z t).2.2 0 ≤ -0.8) →
    Osc (fun t => Cyl.spin hull (z t).1 (z t).2 - Cyl.spin base (z t).1 (z t).2)

/-- Correction certificate. -/
structure Rig (c : ℋ Corr) : Prop where
  regular : Ev (Corr.Regular (10 * Cut.M) c)
  periodic : Ev (Corr.Periodic c period)
  point {z : ℋ Port} : Ev (Ray.freq z.2 = 1) → Ev (z.2.1 ∈ Cyl.ball 1) → RigAt c z
  ride [Ride] [GaugeLine] {z v : ℋ (I → Port)} :
    Ev (∀ t, board (z t) = Ride.z t) → Ev (∀ t, board (v t) = Ride.v t) → RigOn c z v

end

-- begin internal

section

/-! ## Converting vector fields -/

section
variable {m : Met} {t : ℝ} {z : Phase 3}
  (hg : TemporalAt 2 m (event t z)) (hz : Ray.freq z = 1)
include hg hz

lemma rays_good : Ray.Good m 0 t z :=
  good_null.mpr ⟨hg, freq_pos.mp (hz.symm ▸ zero_lt_one)⟩

lemma rhs_speed : X.cons 1 (rhs m 0 t z).1 = speed m (event t z) z.2 :=
  (rays_good hg hz).base

lemma rhs_row : (rhs m 0 t z).2 = X.tail (row m (event t z) z.2) := by
  let d : Drum := (m (event t z), z.2)
  have hd : d ∈ face := ⟨hg.temporal, dot_of_mem_shell (show z.2 ∈ shell 3 from hz)⟩
  rw [(rays_good hg hz).rhs_eq]
  funext i
  dsimp only [rhsJet, delta, X.tail]
  simp only [fderiv_zero, Pi.zero_apply, row]
  change -(tick d / 2 * (0 - (pd i.succ m _).bil _ _)) =
    dollar d * (pd i.succ m _).bil (tick d • vel _ _ _) (tick d • vel _ _ _)
  rw [Mat.bil_smul_left, Mat.bil_smul_right, dollar, smul_eq_mul, smul_eq_mul]
  field_simp [(tick_pos hd).ne']
  ring

lemma rate_row : Ray.rate m t z = z.2 ⬝ᵥ X.tail (row m (event t z) z.2) := by
  rw [Ray.rate, hz, rhs_row hg hz, one_pow, div_one]

/-- The direction vector field expressed in world coordinates, on sphere. -/
lemma underway :
    board (1, drhs m t z) = (speed m (event t z) z.2, force m (event t z) z.2) := by
  apply Prod.ext
  · simpa [board, event, drhs] using rhs_speed hg hz
  · change (rhs m 0 t z).2 - Ray.rate m t z • z.2 = _
    rw [rate_row hg hz, rhs_row hg hz]; rfl

omit hz in
/-- Off sphere (needed when differentiating), the length factor appears. -/
lemma underway' (hn : z.2 ≠ 0) :
    board (1, drhs m t z) = paddle m (board (t, z)) := by
  have u := underway (z := dir z) hg (freq_dir hn)
  have a := drhs_dil m (freq_pos.mpr hn) t (dir z)
  rw [dil_dir] at a
  rw [a]
  exact congrArg (fun w : W => (w.1, Ray.freq z • w.2)) u

end

def boardL : Port →L[ℝ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := board
    map_add' := fun _ _ => Prod.ext (X.cons_add ..) rfl
    map_smul' := fun _ _ => Prod.ext (X.cons_smul ..) rfl
  }

def berth : W →L[ℝ] Phase 3 := (X.tailL 3).prodMap (.id ..)

lemma berth_board (p : Port) : berth (board p) = p.2 :=
  Prod.ext (X.tail_cons p.1 p.2.1) rfl

lemma board_reg (p : Port) : CAt ⊤ board p := boardL.contDiff.contDiffAt

lemma board_bound [Run] {v : ℋ Port} (d : Bound v) : Bound (board v) :=
  Bound.eval (L := boardL) (bounded _) d

lemma right_bound [Run] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {v : ℋ F} (d : Bound v) : Bound ((0 : E), v) :=
  d.mono_left (Ev.all (by simp))

lemma board_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Port} {f : W → E} {g : Port → E} (hf : DifferentiableAt ℝ f (board p))
    (e : g =ᶠ[nhds p] (fun y => f (board y))) (v) :
    fderiv ℝ g p v = fderiv ℝ f (board p) (board v) := by
  rw [e.fderiv_eq]
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp p boardL.hasFDerivAt).fderiv v

/-! ## Our correction -/

variable [Cut] [Run] [Stage] [Cylinder]

def ship : ℋ Corr := fun p => cane (board p)

lemma acting [Cur] :
    Corr.act ship = fun p => (p.2.1, fixDir (board p)) := by
  funext p
  conv_lhs => unfold Corr.act ship
  rw [show board (p.1, dir p.2) = ((board p).1, ang (board p).2) from rfl]
  simp [cane, bowsprit_ang, head, fixDir]

lemma periodic : Ev (Corr.Periodic ship period) := by
  evt [bowsprit_per] with h
  intro t z
  have e : board (t+period, z) = (event t z + X.cons period 0, z.2) := by
    simp only [board, event, ← X.cons_add, add_zero]
  unfold ship
  rw [e]
  simp only [cane, h]
  rfl

def offset : ℋ (W → Phase 3) := fun y => (0, fixDir y - head y)

lemma offset_good [Ride] [GaugeLine] : Good offset := good_zero.pair fix_gap

lemma act_offset [Cur] : Corr.act ship = fun p => offset (board p) + dir p.2 := by
  rw [acting]
  funext p
  exact Prod.ext (zero_add _).symm (sub_add_cancel (fixDir _) (head _)).symm

/-- The good error from Tiller that corresponds to `lag`. -/
def proxy : ℋ (W → Phase 3) := fun y => berth
  (speed hull y.1 (head y) - speed base y.1 (fixDir y),
    fderiv ℝ fixDir y (paddle hull y) - force base y.1 (fixDir y))

lemma proxy_good [Ride] [GaugeLine] : Good proxy :=
  (drift_good.pair heading_good).map berth

/-- An open set with enough regularity and identities. -/
structure Ready [Cur] (p : Port) : Prop where
  actual : TemporalAt 2 hull (board p).1
  basic : TemporalAt 2 base (board p).1
  nz : p.2.2 ≠ 0
  reg : CAt high cane (board p)
  nonzero : cane (board p) ≠ 0

namespace Ready

variable [Cur] {p : Port} (r : Ready p)
include r

lemma around : ∀ᶠ u in nhds p, Ready u := by
  have c := (board_reg p).continuousAt
  filter_upwards [c.fst.eventually (r.actual.eventually (by decide)),
    c.fst.eventually (r.basic.eventually (by decide)),
    continuousAt_snd.snd.eventually (eventually_ne_nhds r.nz),
    c.eventually (r.reg.eventually (by simp)),
    c.eventually (r.reg.continuousAt.eventually (eventually_ne_nhds r.nonzero))]
    with _ h b n s k using ⟨h, b, n, s, k⟩

lemma derivative (v : Port) :
    fderiv ℝ (Corr.act ship) p v =
      (v.2.1, fderiv ℝ fixDir (board p) (board v)) := by
  have d : DifferentiableAt ℝ fixDir (board p) :=
    (differentiableAt_ang r.nonzero).comp _ (r.reg.diff le_high)
  rw [acting]
  let L : Port →L[ℝ] X 3 := (ContinuousLinearMap.fst ..).comp (.snd ..)
  have h := (L.hasFDerivAt.prodMk (d.hasFDerivAt.comp p boardL.hasFDerivAt)).fderiv
  exact DFunLike.congr_fun h v

lemma boarded : board (1, drhs hull p.1 p.2) = paddle hull (board p) :=
  underway' r.actual r.nz

lemma berthed : drhs hull p.1 p.2 = berth (paddle hull (board p)) := by
  rw [← r.boarded, berth_board]

lemma match_lag : lag base hull ship p = proxy (board p) := by
  have q : len (fixDir (board p)) = 1 := len_ang r.nonzero
  have B := underway (t := p.1) (z := (p.2.1, fixDir (board p))) r.basic q
  have t := congrArg berth B
  simp only [berth_board] at t
  rw [lag, r.derivative, r.boarded, r.berthed, acting, t, proxy,
    ← Prod.mk_sub_mk, map_sub]
  rfl

end Ready

/-! ## At a point on a ride -/

section
open scoped Dominance

variable [Ride] [GaugeLine] {t : ℋ I} {p : ℋ Port} (e : Ev (board p = Ride.z t))
include e

omit [GaugeLine] [Cut] [Stage] [Cylinder] in
lemma unit_len : Ev (len p.2.2 = 1) := by
  change Ev (len (board p).2 = 1)
  evt [e, Ride.shape] with e s
  rw [e]
  exact (s t).2

lemma ready : Ev (Ready p) := by
  have b := (beach t).halo
  evt [unit_len e, hull_reg (x := (Ride.z t).1), b.base_reg, b.hull_warm.mem, b.base_warm.mem,
    hull_symm, base_symm, (beach t).cane_reg, (cane_safe t).mem, e] with s d D h H m M r n e
  rw [← e] at d D h H r n
  exact ⟨.of_symm d h (.of_forall m), .of_symm D H (.of_forall M),
    ne_zero_of_mem_shell s, r, n⟩

lemma regular_here : Ev (CAt (10 * Cut.M) ship p ∧ ship p ≠ 0) := by
  evt [ready e] with r
  have le : 10 * (Cut.M : ℕ∞) ≤ high := by
    unfold high
    exact_mod_cast Nat.mul_le_mul_right Cut.M (by decide : 10 ≤ 20)
  exact ⟨(r.reg.lower le).comp p ((board_reg p).lower le_top), r.nonzero⟩

lemma push_here : Tiny (lag base hull ship p) := by
  refine (proxy_good.val t).congr ?_
  evt [ready e, e] with r e
  rw [r.match_lag, e]

lemma variation_here {v : ℋ Port} {w : ℋ W} (d : Ev (board v = w)) :
    Ev (fderiv ℝ proxy (Ride.z t) w = fderiv ℝ (lag base hull ship) p v) := by
  evt [proxy_good.reg t, ready e, e, d] with h r e d
  rw [← e] at h
  rw [board_chain h (r.around.mono fun _ s => s.match_lag), e, d]

lemma linear_here {v : ℋ Port} (d : Bound v) :
    Bound (fderiv ℝ (lag base hull ship) p v) :=
  (proxy_good.soft.der_bound (board_bound d) t).congr
    (variation_here e (Ev.all rfl))

open ContinuousLinearMap

lemma speed_here : Bound (drhs hull p.1 p.2) := by
  have m : Mild (fun s => paddle hull (Ride.z s)) := by
    have a := speed_soft.val.mild.map (inl ℝ _ (X 3))
    have b := (soft_len.val.mild.smul force_mild).map (inr ℝ (X 4) _)
    refine (a.add b).congr fun _ => Ev.all (Prod.ext (add_zero _) (zero_add _))
  refine (m.map berth t).congr ?_
  evt [ready e, e] with r e
  rw [r.berthed, e]

lemma accel_here {v : ℋ Port} (d : Bound v) :
    Bound (fderiv ℝ (fun p : Port => (drhs hull p.1 p.2).1) p v) := by
  have s := speed_soft.map (X.tailL 3)
  refine (s.der_bound (board_bound d) t).congr ?_
  evt [s.reg t, ready e, e] with h r e
  rw [← e] at h ⊢
  exact (board_chain h (r.around.mono fun _ g => congrArg Prod.fst g.berthed) _).symm

/-! ## Lift of a bounded corrected tangent -/

lemma position_here : Tiny (Corr.act ship p - p.2) := by
  refine (offset_good.val t).congr ?_
  evt [unit_len e, e] with h e
  simp only [← e, act_offset, dir_of_freq h, add_sub_cancel_right]

lemma nearly_vertical {v : ℋ (Phase 3)} (h : Bound v) (l : Tiny v.1) :
    Tiny (fderiv ℝ (Corr.act ship) p (0, v) - fderiv ℝ dir p.2 v) := by
  have b := board_bound (right_bound h)
  have x : Tiny (board (0, v)).1 := by
    have j : Ev (‖(board (0, v)).1‖ = ‖v.1‖) := Ev.all (by intro; simp [board, event, X.norm_cons])
    dominance only [j, l]
  refine (offset_good.der_fine b x t).congr ?_
  evt [offset_good.reg t, ready e, e] with h r e
  rw [← e] at h ⊢
  rw [act_offset, eq_sub_iff_add_eq]
  have d := ((dir_reg r.nz).diff le_top).hasFDerivAt.comp p hasFDerivAt_snd
  have g := ((h.hasFDerivAt.comp p boardL.hasFDerivAt).add d).fderiv
  exact (DFunLike.congr_fun g (0, v)).symm

lemma vertical_here {q : ℋ (X 3)} (h : Bound q) :
    Tiny (fderiv ℝ (Corr.act ship) p (0, 0, q) - fderiv ℝ dir p.2 (0, q)) :=
  nearly_vertical e (right_bound h) tiny_zero

/-- Bounded corrected tangent at fixed time forces bounded tangent.
Indeed if not, normalize to get a unit tangent with tiny correction-image.
Reading off the position component, this tangent is nearly vertical,
so by `nearly_vertical` the correction derivative acts nearly as
identity on it, contradiction. -/
private lemma lift_here {v : ℋ (Phase 3)} (h : Ev (fderiv ℝ dir p.2 v = v))
    (k : Bound (fderiv ℝ (Corr.act ship) p (0, v))) : Bound v := by
  by_contra huge
  let w : ℋ (Phase 3) := ‖v‖⁻¹ • v
  have i : Tiny ‖v‖⁻¹ := by dominance only [huge]
  have b : Bound w := by unfold w; dominance only
  have y : Tiny (fderiv ℝ (Corr.act ship) p (0, w)) := by
    have a : Tiny (‖v‖⁻¹ • fderiv ℝ (Corr.act ship) p (0, v)) := by dominance only [i, k]
    simpa only [← map_smul, Prod.smul_mk, smul_zero] using a
  have x : Tiny w.1 := by
    refine (y.image (bounded (fst ℝ _ _))).congr ?_
    evt [ready e] with r
    rw [r.derivative]
    rfl
  have z : Tiny w := by
    refine (y.sub (nearly_vertical e b x)).congr ?_
    evt [h]
    unfold w
    rw [map_smul, h, sub_sub_cancel]
  unfold w at z
  exact huge (by dominance only [z])

end

/-! ## The ride-wise estimates -/

section
open Sail.Ride
variable [Ride] [GaugeLine] {p v : ℋ (I → Port)} (e : Ev (∀ t, board (p t) = z t))
include e

/-- Redshift: use linearity in metric derivatives. -/
lemma redshift_osc :
    Osc (fun t => Ray.rate hull (p t).1 (p t).2 - Ray.rate base (p t).1 (p t).2) := by
  refine (Osc.sum Finset.univ fun i : Fin 3 => fun _ =>
    (soft_snd.apply i).val.mul_osc (row_osc i.succ)).congr fun t => ?_
  have u : Ev (board (p t) = z t) := e.mono fun g => g _
  evt [unit_len u, ready u, u] with n r u
  rw [rate_row r.actual n, rate_row r.basic n, ← u]
  simp [board, head, ang, n, mul_sub, Finset.sum_sub_distrib, dotProduct, X.tail]

/-- Likewise spin rate, assuming momentum in the needed sector. -/
lemma spin_osc (neg : Ev (∀ t, (p t).2.2 0 ≤ -0.8)) :
    Osc (fun t => spin hull (p t).1 (p t).2 - spin base (p t).1 (p t).2) := by
  let S : Set Drum := {x | x.2 0 ≤ -0.8}
  have c : IsClosed S :=
    isClosed_le ((continuous_apply _).comp continuous_snd) continuous_const
  have d : COn 2 (Function.uncurry spinCoeff) (face ∩ S) := fun x hx =>
    (spinCoeff_cAt hx.1.1 ((hx.2.trans_lt (by norm_num)).ne)).lower le_top
  have s (t : ℋ I) : Safe (face ∩ S) (baseDrum (z t)) := by
    refine (beach t).chart.closed c ?_
    evt [e, neg, shape] with e n h
    change ang (z t).2 0 ≤ _
    rw [show ang (z t).2 = (z t).2 by simp [ang, (h t).2], ← e]
    exact n t
  refine (strain_osc d s).congr fun t => ?_
  have u : Ev (board (p t) = z t) := e.mono fun g => g _
  evt [unit_len u, ready u, u] with n r u
  have g := r.actual
  have b := r.basic
  rw [spin_eq_coeff (.temporal g.temporal r.nz) (g.smooth.lower (by decide)),
    spin_eq_coeff (.temporal b.temporal r.nz) (b.smooth.lower (by decide)), ← u]
  simp [hullDrum, baseDrum, board, head, ang, n]

lemma rig_on (d : Ev (∀ t, board (v t) = Ride.v t)) : RigOn ship p v where
  linear := proxy_good.variation.congr fun _ =>
    variation_here (e.mono fun h => h _) (d.mono fun h => h _)
  redshift := redshift_osc e
  spin := spin_osc e

end

/-! ## Testing pointwise -/

omit [Cut] [Stage] [Cylinder] in
private lemma exists_gauge : Nonempty GaugeLine := by
  let n : ℋ ℕ := ⌈N.val^20⌉₊ + 1
  have h [Cur] : 0 < n := Nat.succ_pos _
  let q : ℋ Quad :=
    ⟨n, h, fun i => ⟨(i.val : ℝ)/n, by
      exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (by positivity)⟩⟩,
      fun _ => ⟨le_rfl, div_le_div_of_nonneg_right (by linarith only) (by positivity)⟩⟩
  refine ⟨⟨q, Ev.all ?_⟩⟩
  intro; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

lemma rig_at {p : ℋ Port} (u : Ev (Ray.freq p.2 = 1)) (b : Ev (p.2.1 ∈ ball 1)) :
    RigAt ship p ∧ Ev (CAt (10 * Cut.M) ship p ∧ ship p ≠ 0) := by
  obtain ⟨g⟩ := exists_gauge
  let := g
  -- Launch a trivial ride through p: slide in time only.
  let slide : ℋ (I → Port) := fun t => (Sticks.stick p.1 t, p.2)
  have slide_zero [Cur] : slide 0 = p := by simp [slide, Sticks.stick_zero]
  obtain ⟨r, glue⟩ := Sticks.launch p.1 u b
  change Ev (∀ t, board (slide t) = r.z t) at glue
  have e : Ev (board p = r.z 0) := glue.mono fun h => by simpa only [slide_zero] using h 0
  let := r
  refine ⟨?_, regular_here e⟩
  refine ⟨speed_here e, accel_here e, position_here e, vertical_here e, lift_here e,
    push_here e, linear_here e, ?_, ?_⟩
  · simpa only [slide_zero] using (redshift_osc glue).mild 0
  · intro h; simpa only [slide_zero] using (spin_osc glue (h.mono fun a _ => a)).mild 0

end

-- end internal

/-- Local correction theorem for ray comparisons. -/
public theorem rig_exists [Cut] [Run] [Stage] [Cylinder] :
    ∃ c : ℋ Corr, Rig c := /-impl-/ by
  refine ⟨ship, ?_, periodic, fun u b => (rig_at u b).1, rig_on⟩
  simp only [Corr.Regular, Ev.forall_iff, Ev.imp_iff]
  exact fun t z u b => (rig_at (p := (t, z)) u b).2

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
