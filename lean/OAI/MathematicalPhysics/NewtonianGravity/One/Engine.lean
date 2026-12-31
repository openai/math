module

public import OAI.MathematicalPhysics.NewtonianGravity.One.K.Step.StepBase
public import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
public import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
public import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem

/-!
# Setting up the flight iteration

* Conversion between encounter and separate-site data.
* Buffered locus of initial conditions.
* Choice of step and iteration model.
* Matching up the iteration with the isolated-triple flow.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-!
## Departing a station

Agreement of encounter and flight coordinates; equivariance of actual flight.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {ι κ : Type} {d : ℕ}

namespace Train

open K.Step

variable (T : Train ι κ) {m : Mass ι} (hp : m.Pos) (i : Option κ)
include hp

lemma lump_dock (x : Config ι d) :
    (T.dock i).lump m x = Y.joinCfg (T.sep m) i (T.sites m x) := by
  refine funext (Y.cases_other i ?_ fun j => ?_)
  · refine ((T.dock i).lump_visit m x).trans ?_
    apply smul_right_injective _ (T.triple_pos hp i).total_pos.ne'
    beta_reduce
    rw [(T.triple_pos hp i).smul_cm, (split i).sum_labels, ← StickIdx.M, T.M_dock_joined,
        Y.smul_joinCfg (T.sep_pos hp), T.sep_station, T.sites_station, T.sep_traveler,
        T.sites_traveler, T.M_smul_center hp, add_comm]
    simp only [triple_a, triple_b, triple_c, StickIdx.sub_apply, body_a, body_b, body_c]
  · rw [Y.joinCfg_other _ _ _ (Y.other_ne i j), sites_station]
    exact (T.dock i).lump_station ..

variable [Fintype ι] [Fintype κ]

lemma depart_read (ε : ℝ) {x : Phase ι d} (hx : m.com x = 0) :
    T.read m ε x = T.depart m i ε ((T.dock i).read (split i) m ε x) := by
  rw [StickIdx.read_apply, depart, Triple.Split.read_apply]
  refine Prod.ext ?_ (Y.eq_split (T.sep_pos hp) i ?_ ?_ ?_)
  · exact (obs_part T i hp x).symm
  · dsimp only
    rw [Y.join_apply, T.pos_read hp ε hx, T.vel_read hp ε hx,
      map_smul, T.lump_dock hp, T.lump_dock hp, T.site_dock]
  · dsimp only
    rw [Y.offsetPos_eq (T.sep m), T.pos_read hp ε hx, map_smul, mul_smul,
      sub_read_outer T i hp]
  · dsimp only
    rw [Y.offsetVel_eq, T.vel_read hp ε hx, sub_read_outer T i hp]

lemma write_depart {ε : ℝ} (he : ε ≠ 0) (p : Triple.Pt d × Y κ d) :
    T.write m ε (T.depart m i ε p) = (T.dock i).write (split i) m ε p := by
  have hx := (T.dock i).com_write (split i) hp ε p
  have h := T.write_read hp he hx
  rwa [T.depart_read hp i ε hx, (T.dock i).read_write _ hp he] at h

end Train

namespace K

/-- Tangential component. -/
def tangent (y v : V d) := v - ⟪unitDir y, v⟫ • unitDir y

lemma tangent_eq (y v : V d) :
    tangent y v = v - (⟪y, v⟫ / ‖y‖ ^ 2) • y := by
  rw [tangent, unitDir, real_inner_smul_left, smul_smul, mul_right_comm, ← sq,
    inv_pow, div_eq_inv_mul]

lemma tangent_fixed {y v : V d} (h : ⟪y, v⟫ = 0) : tangent y v = v := by
  rw [tangent_eq, h, zero_div, zero_smul, sub_zero]

lemma inner_tangent (y v : V d) : ⟪y, tangent y v⟫ = 0 := by
  by_cases hy : y = 0
  · rw [hy, inner_zero_left]
  rw [tangent_eq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)), sub_self]

lemma wedge_tangent (y v : V d) : wedge y (tangent y v) = wedge y v := by
  rw [tangent_eq, map_sub, map_smul, wedge_self, smul_zero, sub_zero]

lemma norm_tangent (y v : V d) : ‖tangent y v‖ ≤ ‖v‖ := by
  have h : ‖tangent y v‖ ^ 2 = ⟪v, tangent y v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [tangent_eq]
    rw [inner_sub_left, real_inner_smul_left, inner_tangent, mul_zero, sub_zero]
  est [h]

lemma tangent_move {a : ℝ} (ha : 0 < a) (b : ℝ) {Q : V d →L[ℝ] V d}
    (hQ : ∀ x, ‖Q x‖ = ‖x‖) (y v : V d) :
    tangent (a • Q y) (b • Q v) = b • Q (tangent y v) := by
  have h : unitDir (a • Q y) = Q (unitDir y) := by
    rw [unitDir, unitDir, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hQ, mul_inv_rev,
      mul_smul, inv_smul_smul₀ ha.ne', map_smul]
  have hi (x z : V d) : ⟪Q x, Q z⟫ = ⟪x, z⟫ :=
    (show V d →ₗᵢ[ℝ] V d from ⟨Q, hQ⟩).inner_map_map ..
  rw [tangent, h, real_inner_smul_right, hi, tangent, map_sub, map_smul, smul_sub, mul_smul]

lemma project_apply (p : Triple.Pt d) :
    project p = (p.1, p.2.1, tangent p.1.2 p.2.2) := rfl

lemma project_fixed {p : Triple.Pt d} (h : ⟪p.1.2, p.2.2⟫ = 0) : project p = p := by
  rw [project_apply, tangent_fixed h]

lemma project_move {a : ℝ} (ha : 0 < a) (b : ℝ) {Q : V d →L[ℝ] V d}
    (hQ : ∀ x, ‖Q x‖ = ‖x‖) (p : Triple.Pt d) :
    project (Triple.scale a b (Triple.mapPt Q p)) =
      Triple.scale a b (Triple.mapPt Q (project p)) :=
  Prod.ext rfl (Prod.ext rfl (tangent_move ha b hQ ..))

open NC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

@[nc] lemma ncAt_tangent {y v : E → V d} (hy : NCAt y x) (hv : NCAt v x) (hne : y x ≠ 0) :
    NCAt (fun z => tangent (y z) (v z)) x := by
  simp only [tangent_eq]
  nc
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)

variable [Fintype ι] [Fintype κ]

lemma fly_eq (T : Train ι κ) (m : Mass ι) (i : Option κ) (s : Side)
    (L : ℝ) (h : ℕ) (u : Input κ d) :
    fly T m i s L h u = run T m s L h
      ((T.dock i).write (Train.split i) m L⁻¹ (project u.1, u.2)) := rfl

lemma fly_move (T : Train ι κ) {a : ℝ} (ha : 0 < a) {Q : V d →L[ℝ] V d} (hQ : Isometry Q)
    (m : Mass ι) (i : Option κ) (s : Side) (L : ℝ) (h : ℕ) (u : Input κ d) :
    fly T m i s L h (moveInput a Q u) = moveOut a Q (fly T m i s L h u) := by
  have hq (x) : ‖Q x‖ = ‖x‖ := by
    rw [← dist_zero_right, ← map_zero Q, hQ.dist_eq, dist_zero_right]
  rw [fly_eq, fly_eq, ← run_move T m s ha hq]
  congr 1
  dsimp only [moveInput]
  rw [project_move (pow_pos ha _) _ hq, StickIdx.write_scale, StickIdx.write_act]
  exact Prod.ext rfl rfl

end K
end OAI.MathematicalPhysics.NewtonianGravity.One

/-!
## Flight launch (Paper I §K)

We start setting up the iteration for launches from the apocenter cone.
First, the parameters for a single large fixed exterior compact of the
triple are postponed: we choose the step model and the lower cutoff on
the active gap **independently** of the upper cutoff (and of exterior
positions). This is done using compactness in the non-position variables.
Also record the initial condition and its regularity.

`Setup` fixes the discrete parameters of the flight. `Setup.Engine A k`
is our choice of step model and constants for the given setup `A` and
cone parameter `k`. All constants in this file are chosen before the
upper cutoff on active gap.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K

open NC Step

abbrev Z (ι κ : Type) (d : ℕ) := Mass ι × Input κ d

structure Setup (ι κ : Type) (d : ℕ) where
  T : Train ι κ
  i : Option κ
  s : Side

namespace Setup

variable {ι κ : Type} {d : ℕ} (A : Setup ι κ d)

/-! ### Buffered sets of inputs -/

/-- Trim away outer position. -/
def trim (x : Z ι κ d) : Z ι κ d :=
  (x.1, ((0, x.2.1.1.2), x.2.1.2), x.2.2)

def slack (x : Z ι κ d) : ℝ :=
  A.T.k x.1 - ‖x.2.1.1.2‖ * ‖x.2.1.2.2‖ ^ 2

def spin (x : Z ι κ d) : ℝ :=
  ‖wedge x.2.1.1.2 x.2.1.2.2‖

def rad (x : Z ι κ d) : ℝ :=
  A.s.time ⟪x.2.1.1.1, x.2.1.2.1⟫

variable [Fintype ι] [Fintype κ]

/-- Weak inequalities version of initial cone constraints, with
additional compact constraints on position and on exterior data. -/
structure Locus (k r S : ℝ) (x : Z ι κ d) : Prop where
  pos : 0 < k
  mass (a : ι) : k⁻¹ ≤ x.1 a
  vel : ‖trim x‖ ≤ k
  slack : k⁻¹ ≤ A.slack x
  spin : k⁻¹ ≤ spin x
  rad : ‖x.2.1.1.1‖ * k⁻¹ ≤ A.rad x
  far : r ≤ ‖x.2.1.1.1‖
  near : ‖x.2.1.1.1‖ ≤ S

variable {A} {k r S : ℝ} {x : Z ι κ d}

lemma Locus.trim (hx : A.Locus k r S x) : A.Locus k 0 0 (trim x) := by
  have h : ‖(Setup.trim x).2.1.1.1‖ = 0 := norm_zero
  refine ⟨hx.pos, hx.mass, hx.vel, hx.slack, hx.spin, ?_, h.ge, h.le⟩
  rw [h, zero_mul, Setup.rad]
  have h' : (Setup.trim x).2.1.1.1 = 0 := rfl
  rw [h', inner_zero_left]
  simp

lemma Locus.hp (hx : A.Locus k r S x) : x.1.Pos :=
  fun a => (inv_pos.mpr hx.pos).trans_le (hx.mass a)

lemma Locus.ne (hx : A.Locus k r S x) : x.2.1.1.2 ≠ 0 := by
  have hs := (inv_pos.mpr hx.pos).trans_le hx.spin
  intro h
  rw [Setup.spin, h, map_zero] at hs
  simp at hs

private lemma pair_le {E F : Type} [Norm E] [Norm F] (z : E × F) (r : ℝ) :
    ‖z‖ ≤ r ↔ ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r := max_le_iff

lemma locus_of_cone (hk : 0 < k) (hc : Cone A.T x.1 A.s x.2.1 k r)
    (hS : ‖x.2.1.1.1‖ < S) (hy : ‖x.2.2‖ < k) : A.Locus k r S x := by
  refine ⟨hk, fun a => (hc.masses a).1.le, ?_, (le_sub_comm.mp hc.kepler.le),
    hc.angular.le, ?_, hc.far.le, hS.le⟩
  · simp only [trim, pair_le]
    exact ⟨(pi_norm_le_iff_of_nonneg hk.le).mpr fun a => by
      rw [Real.norm_eq_abs, abs_of_pos ((inv_pos.mpr hk).trans (hc.masses a).1)]
      exact (hc.masses a).2.le,
      ⟨⟨by simpa using hk.le, hc.radius.2.le⟩, (pair_le ..).mp hc.vel.le⟩, hy.le⟩
  · have h := hc.radial
    rw [unitDir, real_inner_smul_left, side_mul] at h
    rw [rad]
    est [h, hk]

lemma norm_locus (hx : A.Locus k r S x) : ‖x‖ ≤ max k S := by
  have h := hx.vel.trans (le_max_left k S)
  simp only [pair_le, trim] at h ⊢
  exact ⟨h.1, ⟨⟨hx.near.trans (le_max_right ..), h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩

section Continuity
variable (A) (x : Z ι κ d)

private lemma cfar : ContinuousAt (fun y : Z ι κ d => ‖y.2.1.1.1‖) x :=
  continuousAt_id.snd.fst.fst.fst.norm

private lemma cmass (a : ι) : ContinuousAt (fun y : Z ι κ d => y.1 a) x :=
  (NCAt.id.fst.apply _).continuousAt

private lemma cvel : ContinuousAt (fun y => ‖trim y‖) x :=
  ContinuousAt.norm (NCAt.continuousAt (by unfold trim; nc))

private lemma cslack (hp : x.1.Pos) : ContinuousAt A.slack x :=
  ((A.T.ncAt_k NCAt.id.fst hp).continuousAt).sub
    (continuousAt_id.snd.fst.fst.snd.norm.mul (continuousAt_id.snd.fst.snd.snd.norm.pow 2))

private lemma cspin : ContinuousAt spin x := by unfold spin; fun_prop

private lemma crad : ContinuousAt A.rad x := by unfold rad; fun_prop

end Continuity

lemma compact_locus (A : Setup ι κ d) (k r S : ℝ) :
    IsCompact {x | A.Locus k r S x} := by
  apply (isCompact_closedBall 0 (max k S)).of_isClosed_subset _
    (fun x hx => mem_closedBall_zero_iff.mpr (norm_locus hx))
  apply isClosed_iff_frequently.mpr
  intro x hx
  change ∃ᶠ y in 𝓝 x, A.Locus k r S y at hx
  have pass {f g : Z ι κ d → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
      (h : ∀ y, A.Locus k r S y → f y ≤ g y) : f x ≤ g x :=
    le_of_tendsto_of_tendsto_of_frequently hf hg (hx.mono h)
  have hk : 0 < k := hx.exists.choose_spec.pos
  have hm (a) : k⁻¹ ≤ x.1 a :=
    pass continuousAt_const (cmass x a) fun _ h => h.mass a
  have hp : x.1.Pos := fun a => (inv_pos.mpr hk).trans_le (hm a)
  exact ⟨hk, hm,
    pass (cvel x) continuousAt_const fun _ h => h.vel,
    pass continuousAt_const (cslack A x hp) fun _ h => h.slack,
    pass continuousAt_const (cspin x) fun _ h => h.spin,
    pass ((cfar x).mul continuousAt_const) (crad A x) fun _ h => h.rad,
    pass continuousAt_const (cfar x) fun _ h => h.far,
    pass (cfar x) continuousAt_const fun _ h => h.near⟩

lemma Locus.eventually (hx : A.Locus k r S x) (hr : 0 < r)
    {k' r' S' : ℝ} (hk : k < k') (hr' : r' < r) (hS : S < S') :
    ∀ᶠ y in 𝓝 x, A.Locus k' r' S' y := by
  have hi : k'⁻¹ < k⁻¹ := by est [hk, hx.pos]
  have hrank : ‖x.2.1.1.1‖ * k'⁻¹ < A.rad x :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hi (hr.trans_le hx.far)) hx.rad
  have pass {f : Z ι κ d → ℝ} (hf : ContinuousAt f x) (h : k⁻¹ ≤ f x) :
      ∀ᶠ y in 𝓝 x, k'⁻¹ < f y :=
    continuousAt_const.eventually_lt hf (hi.trans_le h)
  filter_upwards [eventually_all.mpr (fun a => pass (cmass x a) (hx.mass a)),
    (cvel x).eventually_lt continuousAt_const (hx.vel.trans_lt hk),
    pass (cslack A x hx.hp) hx.slack,
    pass (cspin x) hx.spin,
    ((cfar x).mul continuousAt_const).eventually_lt (crad A x) hrank,
    continuousAt_const.eventually_lt (cfar x) (hr'.trans_le hx.far),
    (cfar x).eventually_lt continuousAt_const (hx.near.trans_lt hS)] with
      y hm hv hsl hsp hrad hf hn
  exact ⟨hx.pos.trans hk, fun a => (hm a).le, hv.le, hsl.le, hsp.le, hrad.le, hf.le, hn.le⟩

/-! ### Initial state -/

variable (A)

def bin (x : Z ι κ d) : Bin d :=
  (x.2.1.1.2, tangent x.2.1.1.2 x.2.1.2.2)

def vel (x : Z ι κ d) : Sites κ d :=
  Y.splitCfg (A.T.sep x.1) A.i
    (Y.vel (Y.joined (A.T.sep x.1) A.i) x.2.2, A.T.rel x.1 A.i • x.2.1.2.1)

/-- Leading position in flight units; clock 0. -/
def nom (x : Z ι κ d) : R κ d :=
  (Y.splitCfg (A.T.sep x.1) A.i (Y.pos (Y.joined (A.T.sep x.1) A.i) x.2.2, 0), 0)

/-- Initial shift from leading position, in encounter units; clock 0. -/
def shift (x : Z ι κ d) : R κ d :=
  (Y.splitCfg (A.T.sep x.1) A.i (0, A.T.rel x.1 A.i • x.2.1.1.1), 0)

def data (x : Z ι κ d) : D ι κ d :=
  record A.T A.s x.1 (bin x) (A.vel x)

def init (L : ℝ) (x : Z ι κ d) : State ι κ d :=
  (L • A.nom x + A.shift x, A.data x)

section
omit [Fintype ι]

lemma init_fst (L : ℝ) (x) : (A.init L x).1 = L • A.nom x + A.shift x := rfl

lemma init_snd (L : ℝ) (x) : (A.init L x).2 = A.data x := rfl

lemma init_clock (L : ℝ) (x) : (A.init L x).1.2 = 0 := by
  change L * 0 + 0 = _
  rw [mul_zero, add_zero]

lemma data_m (x) : (A.data x).m = x.1 := rfl
lemma data_b (x) : (A.data x).b = bin x := rfl
lemma data_v (x) : (A.data x).v = A.vel x := rfl

lemma active_init (L : ℝ) (x) :
    active A.i (A.init L x).1 = active A.i (A.shift x) := by
  have h : active A.i (A.nom x) = 0 := Y.offset_splitCfg ..
  rw [init_fst, map_add, map_smul, h, smul_zero, zero_add]

lemma active_shift (x) :
    active A.i (A.shift x) = A.T.rel x.1 A.i • x.2.1.1.1 :=
  Y.offset_splitCfg ..

end

lemma init_phase {L : ℝ} (hL : L ≠ 0) (hp : x.1.Pos) :
    phase A.T (A.init L x) =
      (A.T.dock A.i).write (Train.split A.i) x.1 L⁻¹ (project x.2.1, x.2.2) := by
  rw [← A.T.write_depart hp _ (inv_ne_zero hL), Train.depart]
  apply Prod.ext
  · rw [phase_fst, init_fst, init_snd, data_b, data_m, Train.write_fst, inv_inv]
    dsimp only
    rw [Y.pos_split (A.T.sep_pos hp)]
    dsimp only [Prod.fst_add, Prod.smul_fst, nom, shift]
    rw [← map_smul, ← map_smul, ← map_add]
    apply congrArg (A.T.lay x.1 (bin x).1)
    apply congrArg
    apply Prod.ext
    · exact add_zero _
    · simp [mul_smul, smul_inv_smul₀ hL, project_apply]
  · rw [Train.write_snd]
    dsimp only
    rw [Y.vel_split (A.T.sep_pos hp)]
    rfl

variable {A}

lemma Locus.regular (hx : A.Locus k r S x) : Regular A.T A.s (A.data x) := by
  refine ⟨consistent_record _ _ x.1 (b := bin x) (inner_tangent ..) _, hx.hp, hx.ne, ?_, ?_⟩
  · have h := (inv_pos.mpr hx.pos).trans_le hx.spin
    rw [data_b, Bin.G, bin]
    dsimp only
    rw [wedge_tangent]
    exact norm_pos_iff.mp h
  · have h := (inv_pos.mpr hx.pos).trans_le hx.slack
    rw [data_b, data_m, bin]
    dsimp only
    rw [Setup.slack] at h
    est [h, norm_tangent x.2.1.1.2 x.2.1.2.2]

lemma Locus.nc_nom (hx : A.Locus k r S x) : NCAt A.nom x := by
  have hp := A.T.sep_pos hx.hp
  have hj := Y.joined_pos hp A.i
  unfold nom
  nc

lemma Locus.nc_shift (hx : A.Locus k r S x) : NCAt A.shift x := by
  have hp := hx.hp
  have hs := A.T.sep_pos hp
  unfold shift
  nc

lemma Locus.nc_data (hx : A.Locus k r S x) : NCAt A.data x := by
  have hp := hx.hp
  have hs := A.T.sep_pos hp
  have hj := Y.joined_pos hs A.i
  have hn := hx.ne
  unfold data
  have he := hx.regular.energy
  rw [data_m, data_b] at he
  refine ncAt_record A.T A.s (b := bin) (v := A.vel) (x := x) NCAt.id.fst ?_ ?_ hp hn he
  · unfold bin
    nc
  · unfold Setup.vel
    nc

/-- Compact data for one-step model, independent of exterior gap cutoff. -/
def pack (A : Setup ι κ d) (k : ℝ) : Set (D ι κ d) :=
  A.data '' {x | A.Locus (2*k) 0 0 x}

lemma compact_pack (A : Setup ι κ d) (k : ℝ) : IsCompact (A.pack k) :=
  (A.compact_locus _ 0 0).image_of_continuousOn
    fun _ h => (Locus.nc_data h).continuousAt.continuousWithinAt

lemma pack_regular {u} (hu : u ∈ A.pack k) : Regular A.T A.s u := by
  obtain ⟨x, h, rfl⟩ := hu
  exact Locus.regular h

lemma Locus.mem (hx : A.Locus (2*k) r S x) : A.data x ∈ A.pack k :=
  ⟨_, hx.trim, rfl⟩

/-! ### Constants for clearance -/

lemma pack_time {u} (hu : u ∈ A.pack k) : 0 < A.s.time (W u).2 := by
  have h := pack_regular hu
  rw [h.correct]
  dsimp only [per]
  rw [Side.time_time]
  exact Kepler.period_pos (A.T.k_pos h.mass) h.energy

lemma eventually_bounded {X : Type} [TopologicalSpace X] {P : Set X} (hP : IsCompact P)
    {f : X → ℝ} (hf : ContinuousOn f P) : ∀ᶠ h in atTop, ∀ x ∈ P, f x ≤ h := by
  obtain ⟨C, hC⟩ := hP.exists_bound_of_continuousOn hf
  filter_upwards [eventually_ge_atTop C] with h hh x hx
  est [hC x hx, hh]

lemma eventually_lower {X : Type} [TopologicalSpace X] {P : Set X} (hP : IsCompact P)
    {f : X → ℝ} (hf : ContinuousOn f P) (hp : ∀ x ∈ P, 0 < f x) :
    ∀ᶠ h in atTop, ∀ x ∈ P, h⁻¹ ≤ f x := by
  filter_upwards [eventually_bounded hP (hf.inv₀ fun x hx => (hp x hx).ne')]
    with h hh x hx
  have hb : (f x)⁻¹ ≤ h := hh x hx
  est [hb, hp x hx]

structure Warm (A : Setup ι κ d) (k h : ℝ) : Prop where
  hk : 1 ≤ k
  hh : 8 * k ^ 2 ≤ h
  bounded (u) (hu : u ∈ A.pack k) : ‖u‖ ≤ h
  rel (u) (hu : u ∈ A.pack k) : h⁻¹ ≤ |A.T.rel u.m A.i|
  speed (u) (hu : u ∈ A.pack k) :
    h⁻¹ ≤ |A.T.rel u.m A.i| * A.s.time (W u).2 * (2*k)⁻¹

lemma eventually_warm (A : Setup ι κ d) (hk : 1 ≤ k) :
    ∀ᶠ h in atTop, A.Warm k h := by
  have hP := A.compact_pack k
  have hr : ContinuousOn (fun u => |A.T.rel u.m A.i|) (A.pack k) := by
    intro u hu
    have h := A.T.ncAt_rel (ncAt_m NCAt.id) (pack_regular hu).mass A.i
    exact h.continuousAt.abs.continuousWithinAt
  have hp (u) (hu : u ∈ A.pack k) : 0 < |A.T.rel u.m A.i| :=
    abs_pos.mpr (A.T.rel_ne (pack_regular hu).mass _)
  have ht : ContinuousOn (fun u => A.s.time (W u).2) (A.pack k) :=
    (A.s.continuous_time.comp W.continuous.snd).continuousOn
  have hi : 0 < (2*k)⁻¹ := by est [hk]
  filter_upwards [eventually_ge_atTop (8 * k ^ 2),
    eventually_bounded hP continuousOn_id.norm,
    eventually_lower hP hr hp,
    eventually_lower hP ((hr.mul ht).mul continuousOn_const)
      (fun u hu => mul_pos (mul_pos (hp u hu) (pack_time hu)) hi)]
    with h hh hb hr ht
  exact ⟨hk, hh, hb, hr, ht⟩

/-! ### Model parameters -/

lemma ncOn_const_clm {X Y : Type} [FastBox X] [FastBox Y] [Coord X] [Coord Y]
    {L : X →L[ℝ] Y} (h : NCConst L) : NCOn L univ :=
  fun _ _ _ hx _ => (h.runsR_nc _).clm_apply hx

lemma package_nc {f : Maps ι κ d} {P h} (hh : 0 < h)
    (hp : Package A.T A.i A.s P f h) :
    Many.StepNC (model A.i f) P h := by
  have hn {u} : (∃ b ∈ P, dist u b ≤ 1 / h) → Near P h u := by
    rintro ⟨b, hb, h'⟩
    exact ⟨b, hb, h'.trans (by est [hh])⟩
  exact {
    W := ncOn_const_clm ncConst_W
    active := ncOn_const_clm (ncConst_active _)
    gap p := ncOn_const_clm (ncConst_gap p)
    iso := hp.nc_iso.mono fun _ hz => ⟨hn hz.1, hz.2⟩
    step := hp.nc_full.mono fun _ hz => ⟨⟨hn hz.1, hz.2.1⟩, hz.2.2⟩
  }

/-- Step engine with the one- and many-step guarantees.
`h` is the step constant (clearance factor, local safety bounds, etc.);
`c` is the larger iteration constant (including the lower cutoff
on active gap). -/
structure Engine (A : Setup ι κ d) (k : ℝ) where
  h : ℝ
  c : ℝ
  f : Maps ι κ d
  warm : A.Warm k h
  package : Package A.T A.i A.s (A.pack k) f h
  hc : 100 * h ^ 2 ≤ c
  bounds : Many.Bounds (model A.i f) (A.pack k) h c
  algorithm : Many.RunsFlight (model A.i f) (A.pack k) h c

lemma engine (hh : Step.Spec) (he : Many.Estimates) (hn : Many.Algorithm)
    (hd : d = 2 ∨ d = 3) (A : Setup ι κ d) (hk : 1 ≤ k) :
    Nonempty (A.Engine k) := by
  classical
  obtain ⟨f, hf⟩ := hh hd A.T A.i A.s (A.pack k) (A.compact_pack k) (fun _ => pack_regular)
  obtain ⟨h, hp, hw⟩ := (hf.and (A.eventually_warm hk)).exists
  have hh : 0 < h := by est [hw.hh, hk]
  have hb := he _ hp.bounds
  have ha := hn _ hp.bounds (package_nc hh hp)
  obtain ⟨c, hb, ha, hc⟩ := (hb.and (ha.and (eventually_ge_atTop (100 * h ^ 2)))).exists
  exact ⟨⟨h, c, f, hw, hp, hc, hb, ha⟩⟩

namespace Engine

variable (E : A.Engine k)

include E in lemma hk : 1 ≤ k := E.warm.hk
lemma hh : 8 * k ^ 2 ≤ E.h := E.warm.hh
lemma one_h : 1 ≤ E.h := by est [E.warm.hk, E.hh]
lemma one_c : 1 ≤ E.c := by est [E.one_h, E.hc]
lemma hpos : 0 < E.h := zero_lt_one.trans_le E.one_h
lemma cpos : 0 < E.c := zero_lt_one.trans_le E.one_c

abbrev M := model A.i E.f
abbrev Launch := Many.Launch E.M (A.pack k) E.h E.c
abbrev Flight := Many.Flight E.M (A.pack k) E.h E.c

/-- Required initial lower bound on outer position. -/
def cut := E.h * E.c

lemma cut_pos : 0 < E.cut := mul_pos E.hpos E.cpos

/-- On this locus we can launch. -/
abbrev Ready := A.Locus (2*k) E.cut

lemma eventually_ready (hr : E.cut < r) (hx : A.Locus k r S x) :
    ∀ᶠ y in 𝓝 x, E.Ready (S+1) y :=
  hx.eventually (E.cut_pos.trans hr) (by est [E.hk]) hr (lt_add_one S)

private lemma outward (s : Side) {x v : V d} {a t j : ℝ} (hx : 0 < ‖x‖)
    (hv : ‖x‖ * a ≤ s.time ⟪x, v⟫) (ht : 0 < s.time t) (hj : 0 ≤ j) :
    ‖x‖ + j * s.time t * a ≤ ‖x + j • t • v‖ := by
  have h : t * ⟪x, v⟫ = s.time t * s.time ⟪x, v⟫ := by cases s <;> simp
  apply le_of_mul_le_mul_left _ hx
  refine le_trans ?_ (real_inner_le_norm ..)
  rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_smul_right, h]
  est [hv, ht, hj]

lemma s_init (L : ℝ) (x) :
    E.M.s (A.init L x) = |A.T.rel x.1 A.i| * ‖x.2.1.1.1‖ := by
  change ‖active A.i (A.init L x).1‖ = _
  rw [active_init, active_shift, norm_smul, Real.norm_eq_abs]

/-- Clearance for launch follows from the radial lower bound. -/
lemma launch (L : ℝ) (hx : E.Ready S x) : E.Launch (A.init L x) := by
  refine ⟨hx.mem, ?_, fun j => ?_⟩
  · have hm := E.warm.rel _ hx.mem
    rw [data_m] at hm
    have hf : E.h * E.c ≤ _ := hx.far
    rw [E.s_init]
    est [hm, hf, E.hpos]
  rw [E.s_init]
  change _ ≤ ‖active A.i ((A.init L x).1 + (j:ℝ) • W (A.data x))‖
  let t := (W (A.data x)).2
  have h : active A.i (W (A.data x)) = A.T.rel x.1 A.i • t • x.2.1.2.1 := by
    change Y.offset A.i (t • A.vel x) = _
    rw [map_smul, vel, Y.offset_splitCfg, smul_comm]
  rw [map_add, map_smul, active_init, active_shift, h,
    smul_comm (j:ℝ), ← smul_add, norm_smul, Real.norm_eq_abs]
  have hw := outward A.s (v := x.2.1.2.1) (t := t) (E.cut_pos.trans_le hx.far) hx.rad
    (pack_time hx.mem) (Nat.cast_nonneg j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have hs := E.warm.speed _ hx.mem
  rw [data_m] at hs
  rw [add_div, mul_add]
  refine add_le_add (div_le_self (mul_nonneg (abs_nonneg _) (norm_nonneg _)) E.one_h) ?_
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j)).trans
  exact le_of_eq (by dsimp only [t]; vector)

end Engine
end Setup
end OAI.MathematicalPhysics.NewtonianGravity.One.K

/-!
## Isolated flight: identification with the isolated triple (Paper I §K)

We apply the abstract iteration bounds supplied by the engine to
initial conditions in the ready locus, in the isolated model.
We identify the scattering limit in the iteration with the relevant
limiting data of the isolated triple, and prove physical properties
including the energy identity. Analytic estimates come later.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup

open NC Step

variable {ι κ : Type} {d : ℕ} [Fintype ι]

/-! ### Chains of one-step advances -/

section

variable (m : Mass ι) (μ : ℝ) (b : Phase ι d → Bin d) (s : Side) (h : ℝ)

structure Hop (x y : Phase ι d) (t u : ℝ) : Prop where
  step : advance m μ b s (x, t) = (y, u)
  time : u - t ∈ (m.vf d).times x
  duration : s.time (u - t) ∈ Icc h⁻¹ h

/-- Traversal along n revolutions from clock zero. -/
structure Along (x : Phase ι d) (n : ℕ) (y : Phase ι d) (t : ℝ) : Prop where
  steps : (advance m μ b s)^[n] (x, 0) = (y, t)
  time : t ∈ (m.vf d).times x
  duration : s.time t ∈ Icc (n / h) (n * h)
  flow : (m.vf d).flow t x = y

variable {m μ b s h}

lemma Hop.flow {x y t u} (H : Hop m μ b s h x y t u) :
    (m.vf d).flow (u - t) x = y := by
  have he := H.step
  rw [Advance.apply] at he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  rw [← h₂, add_sub_cancel_left]
  exact h₁

lemma along (x : ℕ → Phase ι d) (t : ℕ → ℝ) (h0 : t 0 = 0) (n : ℕ)
    (H : ∀ j ≤ n, Hop m μ b s h (x j) (x (j+1)) (t j) (t (j+1))) :
    Along m μ b s h (x 0) n (x n) (t n) := by
  induction n with
  | zero =>
    rw [h0]
    have hm := (m.vf d).mem_dom (H 0 le_rfl).time
    exact ⟨rfl, (m.vf d).zero_mem_times.mpr hm, by simp, (m.vf d).flow_zero _⟩
  | succ n ih =>
    have hx := ih (fun j hj => H j (Nat.le_succ_of_le hj))
    have hb := H n (Nat.le_succ _)
    have ha := (m.vf d).flow_add_pair (s := t (n+1) - t n) hx.time (by
      rw [hx.flow]; exact hb.time)
    rw [sub_add_cancel, hx.flow, hb.flow] at ha
    refine ⟨?_, ha.1, ?_, ha.2⟩
    · rw [Function.iterate_succ_apply', hx.steps, hb.step]
    · have hd := hb.duration
      rw [Side.time_sub] at hd
      rw [Nat.cast_succ]
      exact ⟨by est [hd.1, hx.duration.1], by est [hd.2, hx.duration.2]⟩

lemma Along.central {x y t n} (H : Along m μ b s h x n y t)
    (hb : ∀ z, b (m.centralPhase z) = b z) :
    Along m μ b s h (m.centralPhase x) n (m.centralPhase y) t := by
  refine ⟨?_, by rw [Mass.times_centralPhase]; exact H.time,
    H.duration, by rw [Mass.flow_centralPhase, H.flow]⟩
  have he := Advance.iterate_covariant m μ b s (m.centralPhase) 1
    (fun _ _ => by rw [Mass.times_centralPhase, one_mul])
    (fun _ _ => by rw [one_mul, Mass.flow_centralPhase])
    (fun _ => by rw [hb, one_mul])
    (fun _ => by rw [hb]) n x 0
  simpa only [one_mul, H.steps] using he

end

/-! ### Read a triple on an isolated orbit -/

variable [Fintype κ] (A : Setup ι κ d)

def sub (x : State ι κ d) : Phase (Fin 3) d :=
  part A.T A.i (phase A.T x)

omit [Fintype κ] in
lemma sub_pair (x : State ι κ d) :
    A.sub x = ((A.T.dock A.i).sub (phase A.T x).1, (A.T.dock A.i).sub (phase A.T x).2) :=
  rfl

def pt (m : Mass ι) (x : State ι κ d) : Triple.Pt d :=
  (Train.split A.i).read ((A.T.dock A.i).triple m) (A.sub x)

/-- An isolated arc, with limiting data u. -/
structure Arc (h : ℝ) (m : Mass ι) (p : Triple.Pt d)
    (z : ℕ → State ι κ d) (u : D ι κ d) : Prop where
  hpos : 0 < h
  pos : m.Pos
  mass (n : ℕ) : (z n).2.m = m
  first : A.pt m (z 0) = project p
  clock : (z 0).1.2 = 0
  consistent (n : ℕ) : Consistent A.T A.s (z n).2
  step (n : ℕ) : IsoStep A.T A.i A.s h (z n) (z (n+1))
  limit : Tendsto (fun n => (z n).2) atTop (𝓝 u)
  gap : Tendsto (fun n => ‖active A.i (z n).1‖) atTop atTop

lemma pt_init {x : Z ι κ d} (hp : x.1.Pos) {L : ℝ} (hL : L ≠ 0) :
    A.pt x.1 (A.init L x) = project x.2.1 := by
  rw [pt, sub, A.init_phase hL hp]
  exact congrArg Prod.fst ((A.T.dock A.i).read_write (Train.split A.i) hp
    (inv_ne_zero hL) (project x.2.1, x.2.2))

namespace Arc

variable {A} {h : ℝ} {m : Mass ι} {p : Triple.Pt d} {z : ℕ → State ι κ d} {u : D ι κ d}
    (H : A.Arc h m p z u)
include H

local notation "M" => (StickIdx.triple (A.T.dock A.i) m)
local notation "J" => (Train.split A.i)
local notation:max "Q[" n "]" => A.pt m (z n)

lemma triple : Mass.Pos M := A.T.triple_pos H.pos _

lemma obs_center (x : Phase (Fin 3) d) :
    obs A.T A.i m (Mass.centralPhase M x) = obs A.T A.i m x := by
  rw [← (J).write_read H.triple]
  simp only [obs, Function.comp_apply, (J).read_write H.triple]

lemma write (n : ℕ) : (J).write M Q[n] = Mass.centralPhase M (A.sub (z n)) :=
  (J).write_read H.triple _

lemma hop (n : ℕ) :
    Hop M (A.T.k m) (obs A.T A.i m) A.s h (A.sub (z n)) (A.sub (z (n+1)))
      (z n).1.2 (z (n+1)).1.2 := by
  rw [← H.mass n]
  exact ⟨(H.step n).advance, (H.step n).time, (H.step n).duration⟩

/-- The read points, written in the centered frame, match the
`advance` branch used to define `far`. -/
lemma along (n : ℕ) :
    Along M (A.T.k m) (obs A.T A.i m) A.s h ((J).write M (project p)) n
      ((J).write M Q[n]) (z n).1.2 := by
  rw [← H.first, H.write 0, H.write n]
  exact (Setup.along (fun n => A.sub (z n)) (fun n => (z n).1.2) H.clock n
    (fun j _ => H.hop j)).central H.obs_center

lemma dom (n : ℕ) : Q[n] ∈ (J).dom M := by
  apply ((J).write_mem_ordinary H.triple).mp
  rw [← (H.along n).flow]
  exact (Mass.vf M d).flow_mem (H.along n).time

lemma sites_pos (n : ℕ) : A.T.sites m (phase A.T (z n)).1 = (z n).1.1 := by
  rw [← H.mass n]
  exact sites_phase_fst _ _ (by rw [H.mass]; exact H.pos)

lemma sites_vel (n : ℕ) : A.T.sites m (phase A.T (z n)).2 = (z n).2.v := by
  rw [← H.mass n]
  exact sites_phase_snd _ _ (by rw [H.mass]; exact H.pos)

lemma outer_pos (n : ℕ) : A.T.rel m A.i • Q[n].1.1 = active A.i (z n).1 := by
  rw [pt, Triple.Split.read_apply, sub_pair]
  dsimp only
  rw [sub_read_outer A.T A.i H.pos, H.sites_pos]
  rfl

lemma outer_vel (n : ℕ) : A.T.rel m A.i • Q[n].2.1 = Y.offset A.i (z n).2.v := by
  rw [pt, Triple.Split.read_apply, sub_pair]
  dsimp only
  rw [sub_read_outer A.T A.i H.pos, H.sites_vel]

lemma binary (n : ℕ) : Triple.binary d Q[n] = (z n).2.b := by
  apply (obs_part A.T A.i H.pos (phase A.T (z n))).trans
  rw [← H.mass n]
  exact binary_phase _ _ (by rw [H.mass]; exact H.pos)

lemma transverse (n : ℕ) :
    ⟪Q[n].2.2, Q[n].2.2⟫ + ⟪Q[n].1.2, ((J).accel M Q[n].1).2⟫ < 0 := by
  have hp := (H.step n).transverse
  rw [H.mass n] at hp
  dsimp only at hp
  rw [← sub, ← H.binary n, ← H.obs_center, ← Mass.vec_centralPhase,
      ← H.write, (J).vf_vec_write H.triple (H.dom n), obs, Function.comp_apply,
      (J).read_write H.triple] at hp
  exact hp

lemma join_visit (n : ℕ) :
    Y.joinCfg (A.T.sep m) A.i (z n).2.v A.i = Mass.cm M (A.sub (z n)).2 := by
  rw [← H.sites_vel, ← A.T.lump_dock H.pos, sub_pair]
  exact (A.T.dock A.i).lump_visit m _

lemma join_step (n : ℕ) :
    Y.joinCfg (A.T.sep m) A.i (z (n+1)).2.v = Y.joinCfg (A.T.sep m) A.i (z n).2.v := by
  funext j
  by_cases hj : j = A.i
  · rw [hj, H.join_visit, H.join_visit, ← (H.hop n).flow, Mass.cm_flow_snd]
  rw [Y.joinCfg_other _ _ _ hj, Y.joinCfg_other _ _ _ hj, (H.step n).inert _ hj]

lemma limit_v : Tendsto (fun n => (z n).2.v) atTop (𝓝 u.v) := H.limit.snd_nhds.fst_nhds
lemma limit_b : Tendsto (fun n => (z n).2.b) atTop (𝓝 u.b) := H.limit.fst_nhds.snd_nhds
lemma limit_m : Tendsto (fun n => (z n).2.m) atTop (𝓝 u.m) := H.limit.fst_nhds.fst_nhds

lemma join : Y.joinCfg (A.T.sep m) A.i u.v = Y.joinCfg (A.T.sep m) A.i (z 0).2.v := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (((Y.joinCfg (A.T.sep m) A.i).continuous.tendsto _).comp H.limit_v) tendsto_const_nhds
  refine Eventually.of_forall fun n => ?_
  dsimp only [Function.comp_apply]
  induction n with
  | zero => rfl
  | succ n ih => rw [H.join_step, ih]

lemma mass_limit : u.m = m :=
  tendsto_nhds_unique_of_eventuallyEq H.limit_m tendsto_const_nhds (.of_forall H.mass)

lemma consistent_limit (hne : u.b.1 ≠ 0) (he : u.b.H (A.T.k m) < 0) :
    Consistent A.T A.s u := by
  have hs : ⟪u.b.1, u.b.2⟫ = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (H.limit_b.fst_nhds.inner H.limit_b.snd_nhds)
      tendsto_const_nhds (.of_forall fun n => (H.consistent n).stop)
  let f (v : D ι κ d) := record A.T A.s v.m v.b v.v
  have hc : NCAt f u := by
    refine ncAt_record A.T A.s (ncAt_m NCAt.id) (ncAt_b NCAt.id) (ncAt_v NCAt.id) ?_ hne ?_
    · rw [H.mass_limit]
      exact H.pos
    · rw [H.mass_limit]
      exact he
  have hu : f u = u :=
    tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp H.limit) H.limit
      (.of_forall fun n => (H.consistent n).record)
  rw [← hu]
  exact consistent_record A.T A.s u.m hs u.v

lemma tendsto_bin : Tendsto (fun n => Triple.binary d Q[n]) atTop (𝓝 u.b) := by
  simp only [H.binary]
  exact H.limit_b

lemma tendsto_vel : Tendsto (fun n => A.T.rel m A.i • Q[n].2.1)
    atTop (𝓝 (Y.offset A.i u.v)) := by
  simp only [H.outer_vel]
  exact ((Y.offset A.i).continuous.tendsto _).comp H.limit_v

/-- The scattering data defined from `advance` agree with the
limiting data of the iteration. -/
lemma far_eq : far A.T m A.i A.s p = (Y.offset A.i u.v, u.b) := by
  dsimp only [far]
  apply Tendsto.limUnder_eq
  apply (H.tendsto_vel.prodMk_nhds H.tendsto_bin).congr
  intro n
  rw [← obs, (H.along n).steps, (J).read_write H.triple]

lemma sequence (hp : ⟪p.1.2, p.2.2⟫ = 0) : ApoSequence A.T m A.i A.s p := by
  rw [ApoSequence, H.far_eq]
  refine ⟨fun n => A.s.time (z n).1.2, fun n => Q[n], ?_, fun n => ?_,
    H.tendsto_vel, H.tendsto_bin⟩
  · apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.atTop_div_const H.hpos)
    exact fun n => (H.along n).duration.1
  · beta_reduce
    rw [Side.time_time]
    have ha := H.along n
    rw [project_fixed hp] at ha
    refine ⟨ha.time, ha.flow, H.dom n, ?_, H.transverse n⟩
    have hs := (H.consistent n).stop
    rw [← H.binary n] at hs
    exact hs

/-! ### Energy on an isolated arc

At the limiting end of the apocenter sequence the external potential
goes to zero, while the sum of binary energy and outer kinetic energy
has a limit. -/

private lemma outer_delta (n : ℕ) :
    (J).outerDelta M Q[n].1.1 = - active A.i (z n).1 := by
  rw [Triple.Split.outerDelta, A.T.xMode_red, ← H.outer_pos, Train.rel, Train.sign,
    neg_div, neg_smul, neg_neg]

private lemma outerU : Tendsto (fun n => (J).outerU M 1 Q[n].1) atTop (𝓝 0) := by
  have ht (i : Fin 3) : Tendsto (fun n => ‖(J).gap M 1 Q[n].1 i‖) atTop atTop := by
    have hc : Continuous (fun y : V d => (J).offset M y i) :=
      (continuous_apply (A := fun _ => V d) i).comp ((J).yMode.write M).continuous
    have ho : Tendsto (fun n => (J).offset M Q[n].1.2 i)
        atTop (𝓝 ((J).offset M u.b.1 i)) := by
      have hy := H.tendsto_bin.fst_nhds
      simp only [Triple.binary_apply] at hy
      exact (hc.tendsto _).comp hy
    apply tendsto_atTop_mono _ (H.gap.atTop_add ho.norm.neg)
    intro n
    rw [Triple.Split.gap, one_smul, H.outer_delta]
    est
  unfold Triple.Split.outerU
  rw [← add_zero (0 : ℝ)]
  exact ((ht _).const_div_atTop _).add ((ht _).const_div_atTop _)

private lemma decomposition (n : ℕ) :
    (Bin.H (A.T.k m) (Triple.binary d Q[n])) +
      Y.red (A.T.sep m) A.i / 2 * ‖A.T.rel m A.i • Q[n].2.1‖ ^ 2 =
      (J).H M (project p) + (J).outerU M 1 Q[n].1 := by
  have he : (J).H M Q[n] = (J).H M (project p) := by
    rw [← (J).H_write H.triple, ← (J).H_write H.triple, ← (H.along n).flow, Mass.H_flow]
  rw [← he, Triple.Split.H, Triple.K, (J).U_eq_outerU H.triple zero_lt_one, one_mul,
      one_smul, A.T.k_dock, Bin.H, Triple.binary_apply, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  dsimp only
  est [A.T.red_mul_rel_sq H.pos A.i]

lemma energy (hp : ⟪p.1.2, p.2.2⟫ = 0) (hne : u.b.1 ≠ 0) :
    u.b.H (A.T.k m) + Y.red (A.T.sep m) A.i / 2 * ‖Y.offset A.i u.v‖ ^ 2 =
      (J).H M p := by
  have hb : ContinuousAt (Bin.H (A.T.k m)) u.b :=
    ((continuousAt_id.snd.norm.pow 2).div_const _).sub
      (continuousAt_const.div continuousAt_id.fst.norm (norm_ne_zero_iff.mpr hne))
  have h := (hb.tendsto.comp H.tendsto_bin).add
    ((H.tendsto_vel.norm.pow 2).const_mul (Y.red (A.T.sep m) A.i / 2))
  have e := tendsto_nhds_unique_of_eventuallyEq h (H.outerU.const_add _)
    (.of_forall H.decomposition)
  rwa [add_zero, project_fixed hp] at e

end Arc

/-! ### Apply to isolated iterations -/

namespace Engine

variable {A} {k S : ℝ} (E : A.Engine k) {z w : State ι κ d}

/-- The n-th state of the isolated iteration. -/
def iso (z : State ι κ d) (n : ℕ) := E.M.iso^[n] z

lemma iso_zero (z) : E.iso z 0 = z := rfl

lemma iso_succ (z) (n : ℕ) : E.iso z (n+1) = E.f.iso (E.iso z n) :=
  Function.iterate_succ_apply' E.M.iso n z

lemma zone (hz : E.Launch z) {n : ℕ} (hw : ‖w.2 - z.2‖ ≤ 1 / E.h)
    (hg : (E.M.s z + n) / (2 * E.h) ≤ ‖active A.i w.1‖) :
    w ∈ IsoZone A.i (A.pack k) E.h := by
  refine ⟨⟨_, hz.data, ?_⟩, ?_⟩
  · rw [dist_eq_norm]
    exact hw.trans (by est [E.hpos])
  · exact le_trans (by est [E.hpos, E.hc, hz.far, Nat.cast_nonneg (α := ℝ) n]) hg

lemma iso_zone (hz : E.Launch z) (n) : E.iso z n ∈ IsoZone A.i (A.pack k) E.h :=
  (E.bounds.isolated hz n).elim (E.zone hz)

lemma iso_consistent (hz : E.Launch z) (n) :
    Consistent A.T A.s (E.iso z n).2 := by
  induction n with
  | zero => rw [iso_zero]; exact (pack_regular hz.data).toConsistent
  | succ n ih =>
    rw [iso_succ]
    exact (E.package.isolated _ (E.iso_zone hz n) ih).consistent

lemma iso_step (hz : E.Launch z) (n) :
    IsoStep A.T A.i A.s E.h (E.iso z n) (E.iso z (n+1)) := by
  rw [iso_succ]
  exact E.package.isolated _ (E.iso_zone hz n) (E.iso_consistent hz n)

lemma iso_mass (hz : E.Launch z) (n) : (E.iso z n).2.m = z.2.m := by
  induction n with
  | zero => rw [iso_zero]
  | succ n ih => rw [(E.iso_step hz n).mass, ih]

lemma limit_near (hz : E.Launch z) : Near (A.pack k) E.h (E.M.limit z) := by
  refine ⟨_, hz.data, ?_⟩
  rw [dist_eq_norm]
  apply le_of_tendsto ((E.bounds.limit hz).sub_const z.2).norm
  exact .of_forall fun n => (E.bounds.isolated hz n).1.trans (by est [E.hpos])

lemma limit_radius (hz : E.Launch z) :
    ‖(E.M.limit z).b.1‖ ∈ Icc E.h⁻¹ E.h :=
  E.package.radius _ (E.limit_near hz)

lemma limit_ne (hz : E.Launch z) : (E.M.limit z).b.1 ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr E.hpos).trans_le (E.limit_radius hz).1)

lemma iso_gap (hz : E.Launch z) : Tendsto (fun n => ‖active A.i (E.iso z n).1‖) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.atTop_div_const
    (mul_pos zero_lt_two E.hpos))
  intro n
  apply le_trans _ (E.bounds.isolated hz n).2
  est [E.hpos, hz.far, E.cpos]

variable {L : ℝ} {x : Z ι κ d}

lemma arc (hx : E.Ready S x) (hL : L ≠ 0) :
    A.Arc E.h x.1 x.2.1 (E.iso (A.init L x)) (E.M.limit (A.init L x)) := by
  have hz := E.launch L hx
  exact {
    hpos := E.hpos
    pos := hx.hp
    mass n := by rw [E.iso_mass hz n, init_snd, data_m]
    first := by rw [iso_zero, A.pt_init hx.hp hL]
    clock := by rw [iso_zero, init_clock]
    consistent := E.iso_consistent hz
    step := E.iso_step hz
    limit := E.bounds.limit hz
    gap := E.iso_gap hz }

lemma limit_energy (hx : E.Ready S x) (hL : L ≠ 0) :
    (E.M.limit (A.init L x)).b.H (A.T.k x.1) ∈ Icc (-E.h) (-E.h⁻¹) := by
  have h := E.package.energy _ (E.limit_near (E.launch L hx))
  rwa [(E.arc hx hL).mass_limit] at h

lemma limit_consistent (hx : E.Ready S x) (hL : L ≠ 0) :
    Consistent A.T A.s (E.M.limit (A.init L x)) :=
  (E.arc hx hL).consistent_limit (E.limit_ne (E.launch L hx))
    ((E.limit_energy hx hL).2.trans_lt (neg_neg_of_pos (inv_pos.mpr E.hpos)))

lemma isolated_of_abound (hx : E.Ready S x) {C : ℝ} (hC : E.h ≤ C)
    (ha : ABound C⁻¹ (fun y => far A.T y.1 A.i A.s y.2) (x.1, x.2.1) C) :
    Isolated A.T x.1 A.i A.s x.2.1 C := by
  have H := E.arc hx one_ne_zero
  have hz := E.launch 1 hx
  have hi : C⁻¹ ≤ E.h⁻¹ := by est [hC, E.hpos]
  refine ⟨ha, ?_, ?_, ?_, fun hp => ?_, H.sequence⟩
  · rw [H.far_eq]
    exact (E.limit_consistent hx one_ne_zero).stop
  · rw [H.far_eq]
    exact Icc_subset_Icc hi hC (E.limit_radius hz)
  · rw [H.far_eq]
    exact Icc_subset_Icc (neg_le_neg hC) (neg_le_neg hi) (E.limit_energy hx one_ne_zero)
  · rw [H.far_eq]
    exact H.energy hp (E.limit_ne hz)

lemma start_bin (hx : E.Ready S x) (hL : L ≠ 0) :
    (start A.T x.1 A.i A.s x.2).1 = (E.M.limit (A.init L x)).b := by
  rw [start, (E.arc hx hL).far_eq]

lemma start_vel (hx : E.Ready S x) (hL : L ≠ 0) :
    Y.vel (A.T.sep x.1) (start A.T x.1 A.i A.s x.2).2 =
      (E.M.limit (A.init L x)).v := by
  have H := E.arc hx hL
  have hj := H.join
  rw [iso_zero, init_snd, data_v, vel, Y.joinCfg_splitCfg] at hj
  dsimp only at hj
  rw [start, H.far_eq]
  dsimp only
  rw [Y.vel_split (A.T.sep_pos hx.hp), ← hj, Y.splitCfg_joinCfg]

end Engine
end OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup
