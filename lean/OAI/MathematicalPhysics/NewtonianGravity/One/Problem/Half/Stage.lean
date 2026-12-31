module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.HalfSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.ToK
import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
import OAI.MathematicalPhysics.NewtonianGravity.One.TrainNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.One.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.One.Tools
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.One.Late
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.Fiber
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics

/-!
# Half flights after launch

Given the terminal launch comparison and buffers of ToK, apply §K,
i.e., actually fly each trial to the middle.

* For the tame comparison and for the algorithm, the prediction formula
  and the reading/rendering of middle coordinates boil down to explicit
  functions used on compact regular loci (per design), except for the
  isolated escape data and §K map itself with its small analytic error.
  In particular we can use an NC algorithm for the latter with *cheap*
  continuous inputs. The badge from Terminal lets us select among finitely
  many (per design) algorithms operating under different §K cutoffs.
* For density, pull the form at the physical endpoint back through half
  the leg to the terminal cut, on energy. The terminal certificate and
  the ticket change then identify the density; so does the middle report
  formula of §K. Everything here is at fixed panel; no differentiation
  across panel changes.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half
open Three (Dim)
open NC Filter Topology
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastCoord OAI.MathematicalPhysics.NewtonianGravity.FastVolume
open scoped HalfChartCache LaunchCache
set_option maxSynthPendingDepth 3

variable {P : Problem} {s : Side}

namespace After

/-! ### Application of K -/

structure Ready (h : P.Half s) (x : Args P.D) (n : ℕ) : Prop where
  sound : Terminal.Sound h.q h.p s h.dispatch
  call : h.call x ∈ h.dispatch.good
  allowed : h.Allowed n x

def cut (h : P.Half s) (x : Args P.D) := h.state (h.virt x)
def elapsed (h : P.Half s) (n : ℕ) (x : Args P.D) := h.q.L * h.duration n x / h.q.V ^ 3

namespace Ready
variable {h : P.Half s} {x : Args P.D} {n : ℕ}
variable (r : Ready h x n)
include r

lemma isolated : K.Isolated P.t P.m h.q.site s (h.launch x).1 h.permit.C :=
  r.sound.range.isolated _ _ _ r.allowed.cone r.allowed.bounded

lemma flight : K.Estimates P.t P.m h.q.site s h.q.L n (h.launch x)
    h.permit.C h.clearance :=
  r.sound.range.flight _ _ _ _ _ _ _ r.allowed

lemma ok :
    StateOK h.r P.m x.1 (fun a => h.state (x.1, a)) (h.virt x).2 := by
  rw [← h.card_call]
  exact (r.sound.at_good r.call).state_ok

lemma portion : K.Portion P.t P.m h.q.site s h.q.L h.permit.C (h.duration n x)
    (similarity h.q.V (h.state (h.virt x))) (similarity h.q.V (h.endpoint n x)) := by
  have ht := r.sound.at_good r.call
  rw [← h.card_call, state, ← ht.cut, endpoint_def, similarity_similarity,
    similarity_similarity, mul_inv_cancel₀ h.q.V_pos.ne', similarity_one, similarity_one,
    duration, flight_def, ← launch]
  exact r.flight.physical ht.apo

lemma good : P.t.Good P.m (h.endpoint n x) := by
  have e := r.portion.good_end.similarity P.m_pos (inv_pos.mpr h.q.V_pos)
  rw [similarity_similarity, inv_mul_cancel₀ h.q.V_pos.ne', similarity_one] at e
  exact e

lemma time : elapsed h n x ∈ (P.m.vf _).times (cut h x) :=
  (P.m.times_similarity h.q.V_pos).mp r.portion.time

lemma end_eq : h.endpoint n x = (P.m.vf _).flow (elapsed h n x) (cut h x) := by
  have e := congrArg (similarity h.q.V⁻¹) r.portion.flow.symm
  rw [P.m.flow_similarity h.q.V_pos, similarity_similarity, similarity_similarity,
    inv_mul_cancel₀ h.q.V_pos.ne', similarity_one, similarity_one] at e
  exact e

end Ready

/-! ### Reset: covariance for each endpoint -/

section
variable {ι κ : Type} {d : ℕ} [Fintype ι] [Fintype κ]
    (T : Train ι κ) {m : Mass ι} (hm : m.Pos) {ε : ℝ} (he : ε ≠ 0)
    (Q : V d →L[ℝ] V d)

lemma rotate_similarity (a : ℝ) (z : Phase ι d) :
    rotatePhase Q (similarity a z) = similarity a (rotatePhase Q z) := by
  apply Prod.ext
  · rw [similarity_fst, rotatePhase_fst, similarity_fst, map_smul, rotatePhase_fst]
  · rw [similarity_snd, rotatePhase_snd, similarity_snd, map_smul, rotatePhase_snd]

include hm he

lemma write_rotate (u : Bin d × Y (Option κ) d) :
    T.write m ε (Bin.act Q u.1, Y.act Q u.2) = rotatePhase Q (T.write m ε u) := by
  have hc : m.com (rotatePhase Q (T.write m ε u)) = 0 := by
    rw [m.com_rotatePhase, T.com_write hm]; simp
  have e := T.write_read hm he hc
  rwa [T.read_rotate, T.binary_write hm, T.read_write hm he] at e

lemma write_move (u : K.Out κ d) (a : ℝ) :
    T.write m ε (K.moveOut a Q u).1 = similarity a (rotatePhase Q (T.write m ε u.1)) := by
  rw [← write_rotate T hm he, ← T.write_sim]
  rfl
end

section
variable {h : P.Half s} {x : Args P.D} {g : Gr P.D.d} {n : ℕ}

lemma reset (w : Setup P) (hg : g ∈ box _)
    (e : h.launch (g.resetView x) = K.moveInput g.sigma g.R (h.launch x)) :
    h.endpoint n (g.resetView x) = similarity g.sigma (rotatePhase g.R (h.endpoint n x)) := by
  unfold launch at e
  rw [endpoint_def, endpoint_def, flight_def, flight_def, e,
    (w.k.flights P.t P.D.hd).move _ (positive hg).sigma _
      (g.isRot_R P.D.hd).isOrth.isometry _ P.m_pos,
    write_move P.t P.m_pos (inv_ne_zero h.q.L_pos.ne'),
    rotate_similarity, similarity_similarity, similarity_similarity, mul_comm _ g.sigma]

lemma binary_n :
    (P.t.binary P.m (h.endpoint n x)).n = (h.flight n x).1.1.n := by
  rw [endpoint_def, P.t.binary_similarity, P.t.binary_write P.m_pos, Bin.sim,
    Bin.n_scale (pow_pos (inv_pos.mpr h.q.V_pos) _)]

/-! ### Density -/

open Symp

lemma Ready.cut_density (r : Ready h x n) (hz : DifferentiableAt ℝ h.z x) :
    let f := fun y => cut h (x.1, y)
    DifferentiableAt ℝ f x.2 ∧
    density (pull (P.m.symp _) (fderiv ℝ f x.2)) =
      (h.r.fullFactor * h.r.rho x.1 x.2.1.1 x.c) * jac (h.dz x) := by
  let z := fun y => h.z (x.1, y)
  let g := fun y => (Prod.fst y, z y)
  let u := fun y => h.state (x.1, y)
  have dz : DifferentiableAt ℝ z x.2 :=
    hz.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have dg : DifferentiableAt ℝ g x.2 := differentiableAt_fst.prodMk dz
  have du : DifferentiableAt ℝ u (g x.2) := r.ok.analyticAt.differentiableAt
  refine ⟨du.comp _ dg, ?_⟩
  change density (pull (P.m.symp _) (fderiv ℝ (u ∘ g) x.2)) = _
  rw [fderiv_comp _ du dg, pull_comp, density_pull (virtual_dim _)]
  exact congrArg₂ _ r.ok.density (jac_fderiv_fst_prod dz)

lemma density_at (w : Setup P)
    (near : ∀ᶠ y in 𝓝 x, Ready h y n)
    (axis : (P.t.binary P.m (h.endpoint n x)).n ≠ -axis _ 0)
    (hz : DifferentiableAt ℝ h.z x) (hd : DifferentiableAt ℝ (h.flight n) x) :
    Middle.density P.D.Ext P.D.d h.dep.L h.dep.V *
        jac (fderiv ℝ (fun a => h.middle n (x.1, a)) x.2) =
      (h.r.fullFactor * h.r.rho x.1 x.2.1.1 x.c) * jac (h.dz x) := by
  let f := fun a => cut h (x.1, a)
  let b := fun a => h.endpoint n (x.1, a)
  let τ := fun a => elapsed h n (x.1, a)
  let X := P.m.vf P.D.d
  let Ω := fun _ : P.D.State => P.m.symp P.D.d
  have r := near.self_of_nhds
  have d : DifferentiableAt ℝ (fun a => (x.1, a)) x.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have dt : DifferentiableAt ℝ τ x.2 := by
    unfold τ elapsed duration
    simp only [div_eq_mul_inv]
    exact ((hd.comp _ d).snd.const_mul _).mul_const _
  have hy := d.continuousAt.eventually near
  obtain ⟨df, eq⟩ := r.cut_density hz
  have same : b =ᶠ[𝓝 x.2] fun a => X.flow (τ a) (f a) := hy.mono fun _ ry => ry.end_eq
  have db : DifferentiableAt ℝ b x.2 :=
    ((X.differentiableAt_flow r.time).comp (f := fun a => (τ a, f a)) x.2
      (dt.prodMk df)).congr_of_eventuallyEq same
  simp only [middle_def]
  calc
    _ = density (pull2 Ω b x.2) :=
      ((w.k.reports P.t P.m_pos h.dep.L_pos h.dep.V_pos P.D.hd).density_eq
        (middle_dim _ P.hp) db r.good axis
        (hy.mono fun _ ry => ⟨ry.good.center, ry.good.rad⟩)).symm
    _ = density (pull2 Ω (fun a => X.flow (τ a) (f a)) x.2) :=
      congrArg density (pull2_congr same)
    _ = density (pull2 Ω f x.2) :=
      congrArg density (pull2_time_flow_energy X (e := x.1 * h.q.V ^ 2)
        (fun _ _ => isClosedAt_const (P.m.isSkew_symp _) _)
        (fun _ => P.m.hasFDerivAt_H)
        dt df r.time (hy.mono fun _ ry => ry.ok.near.self_of_nhds.2.2.1))
    _ = _ := eq

lemma valid (w : Setup P)
    (near : ∀ᶠ y in 𝓝 x, Ready h y n)
    (front : (h.flight n x).1.1.n ≠ -axis _ 0)
    (hz : DifferentiableAt ℝ h.z x) (hd : DifferentiableAt ℝ (h.flight n) x)
    (hg : g ∈ box _)
    (e : h.launch (g.resetView x) = K.moveInput g.sigma g.R (h.launch x)) :
    h.Valid g x n := by
  have r := near.self_of_nhds
  have ax : (P.t.binary P.m (h.endpoint n x)).n ≠ -axis _ 0 := by rwa [binary_n]
  obtain ⟨_, _, hE, hJ⟩ := r.ok.near.self_of_nhds
  refine ⟨r.good, ax, ?_, ?_, r.portion, reset w hg e, density_at w near ax hz hd⟩
  · rw [r.end_eq, P.m.H_flow]; exact hE
  · rw [r.end_eq, P.m.J_flow]; exact hJ
end

/-! ### Prediction on joint mass/state inputs, after reading isolated data -/

/-- Mass, scaled count, sticking coordinates, split velocity and binary at infinity. -/
abbrev Packet (D : Dim) :=
  Mass D.Body × ℝ × Y D.Ext D.d × V D.d × Bin D.d

/-- Prediction formula of §K acting on packets. Like the coasting
of `ToK`, but operating directly in §K output coordinates on full
binary variables; binding computed from those variables. -/
def finish (P : Problem) (s : Side) (j : Option P.D.Ext)
    (z : Packet P.D) : K.Out P.D.Ext P.D.d :=
  let b := z.2.2.2.2
  let sites := Y.split (P.t.sep z.1) j z.2.2.1 0 z.2.2.2.1
  let k := P.t.k z.1
  let t := s.time (z.2.1 * Kepler.period k (b.H k))
  ((b, Y.free (P.t.sep z.1) t sites), t)

lemma nc_finish (j : Option P.D.Ext) {z : Packet P.D} (hm : z.1.Pos)
    (hp : z.2.2.2.2.1 ≠ 0) (he : (z.2.2.2.2).H (P.t.k z.1) < 0) :
    NCAt (finish P s j) z := by
  have hp' : NCAt (fun x : Packet P.D =>
      Kepler.period (P.t.k x.1) (x.2.2.2.2.H (P.t.k x.1))) z := by
    refine Kepler.ncAt_period ?_ ?_ (P.t.k_pos hm).ne' he <;> nc
  unfold finish
  cases s <;> simp only [Side.time] <;> nc [P.t.sep_pos hm]

lemma nc_render {D : Dim} {z : Gain × K.Out D.Ext D.d} (hg : 0 < z.1.2)
    (hp : z.2.1.1.1 ≠ 0) (hf : 0 ≤ ⟪axis _ 0, z.2.1.1.n⟫) :
    NCAt (fun y => render y.1 y.2) z := by
  unfold render showRay Middle.coords
  nc [hg.ne']
  exact (add_pos_of_pos_of_nonneg zero_lt_one hf).ne'

abbrev Input (D : Dim) := Mass D.Body × K.Input D.Ext D.d

section
variable (h : P.Half s)
def input (x : Args P.D) : Input P.D := (P.m, h.launch x)
def ratio (n : ℕ) : ℝ := n / h.q.L

def packet (n : ℕ) (u : Input P.D) : Packet P.D :=
  (u.1, ratio h n, u.2.2, K.far P.t u.1 h.q.site s u.2.1)

def pred (n : ℕ) (u : Input P.D) :=
  K.predict P.t u.1 h.q.site s h.q.L n u.2

def fly (n : ℕ) (u : Input P.D) :=
  K.fly P.t u.1 h.q.site s h.q.L n u.2

lemma pred_eq (n : ℕ) : pred h n = fun u => finish P s h.q.site (packet h n u) := by
  ext1 u
  simp only [pred, finish, packet, ratio, K.predict, K.start]

lemma prediction_eq (n : ℕ) (x) :
    h.prediction n x = pred h n (input h x) := prediction_def ..

lemma flight_eq (n : ℕ) (x) :
    h.flight n x = fly h n (input h x) := flight_def ..
end

/-! ### Families of trials, packet compactness -/

variable {α : Type}

abbrev inputs (h : α → P.Half s) (x : α → Args P.D) := fun i => input (h i) (x i)
abbrev packets (h : α → P.Half s) (x : α → Args P.D) (n : α → ℕ) :=
  fun i => packet (h i) (n i) (inputs h x i)

structure Batch (l : Filter α) (h : α → P.Half s) (g : α → Gr P.D.d)
    (x : α → Args P.D) (n : α → ℕ) : Prop where
  setup : Setup P
  near : Near l h g x
  count : CountNear l h g n

variable {l : Filter α} {h : α → P.Half s} {g : α → Gr P.D.d}
    {x : α → Args P.D} {n : α → ℕ}

namespace Batch
variable (b : Batch l h g x n)
include b

lemma start : LaunchEstimates l h g x n := b.near.launch_estimates b.setup b.count

lemma active : Active l h := b.near.active

lemma ready : ∀ᶠ i in l, Ready (h i) (x i) (n i) := by
  filter_upwards [b.active.sound b.setup, (b.near.estimates b.setup).exact,
    b.start.allowed] with _ hs hx ha
  exact ⟨hs, hx.called, ha⟩

lemma micro_batch : Batch (micro l (scale h) x) (fun p => h p.1) (fun p => g p.1) Prod.snd
    (fun p => n p.1) :=
  ⟨b.setup, b.near.on_micro, b.count.reindex micro_fst⟩

lemma ready_near : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), Ready (h i) y (n i) :=
  tendsto_micro_self.eventually (eventually_micro_nhds b.micro_batch.ready)

lemma tail_bound : OuterBound l (design h) (fun i => (packets h x n i).2) := by
  obtain ⟨c, hc⟩ := b.active.permit_bound b.setup (fun k => max k.j k.C)
  refine ⟨c, ?_⟩
  filter_upwards [b.ready, hc] with i r hi
  refine le_trans ?_ ((le_abs_self _).trans hi)
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  refine ⟨le_max_of_le_left ?_, le_max_of_le_left r.allowed.exterior.le,
    le_max_of_le_right (r.isolated.abound.norm_le (inv_pos.mpr
      (lt_of_lt_of_le zero_lt_one r.sound.range.one_le)))⟩
  rw [Real.norm_of_nonneg (show 0 ≤ (packets h x n i).2.1 from
    div_nonneg (Nat.cast_nonneg _) (h i).q.L_pos.le)]
  exact r.allowed.count.2.le

/-- On limits per design the period etc. used by `finish` stay on
their regular domain. -/
lemma packet_limits : ∀ᶠ u in fibers l (design h), ∃ j z,
    (∀ᶠ i in u.2, (h i).q.site = j) ∧
    Tendsto (packets h x n) u.2 (𝓝 z) ∧
    NCAt (finish P s j) z ∧ z.2.2.2.2.1 ≠ 0 := by
  obtain ⟨_, hs, hm⟩ := b.active.permits b.setup
  filter_upwards [b.tail_bound.fibers, fibers_finite hs hm, fibers_eventually _ b.ready]
    with u ht hp hr
  obtain ⟨z, hz⟩ := ht
  obtain ⟨p, _, hp⟩ := hp
  obtain ⟨j, hj⟩ := finite_limit u.2 (fun i => (h i).q.site)
  have ht := hz.snd_nhds.snd_nhds.snd_nhds
  have hc : 0 < p.C⁻¹ := by
    obtain ⟨i, r, e⟩ := (hr.and hp).exists
    rw [← e]
    exact inv_pos.mpr (zero_lt_one.trans_le r.sound.range.one_le)
  have h0 : z.2.2.2.1 ≠ 0 := by
    apply norm_pos_iff.mp
    refine hc.trans_le (ge_of_tendsto ht.fst_nhds.norm ((hr.and hp).mono ?_))
    rintro i ⟨r, e⟩
    rw [← e]
    exact r.isolated.radius.1
  refine ⟨j, (P.m, z), hj, tendsto_const_nhds.prodMk_nhds hz,
    nc_finish _ P.m_pos h0 ?_, h0⟩
  have cont : ContinuousAt (Bin.H (P.t.k P.m)) z.2.2.2 :=
    ((continuousAt_snd.norm.pow 2).div_const _).sub
      (continuousAt_const.div continuousAt_fst.norm (norm_ne_zero_iff.mpr h0))
  refine lt_of_le_of_lt (le_of_tendsto (cont.tendsto.comp ht) ((hr.and hp).mono ?_))
    (neg_lt_zero.mpr hc)
  rintro i ⟨r, e⟩
  rw [← e]
  exact r.isolated.bound.2

/-! ### Joint tame estimates -/

lemma inputs_tame : Tame 3 l (scale h) x (fun i => input (h i)) :=
  (Tame.const (Moderate.const _)).prod b.start.launch

lemma Cmod : Moderate l (scale h) (fun i => (h i).permit.C) :=
  (b.active.permit_bound b.setup Permit.C).moderate b.active.above

lemma Cpos : ∀ᶠ i in l, 1 ≤ (h i).permit.C :=
  b.ready.mono fun _ r => r.sound.range.one_le

lemma packet_tame : Tame 3 l (scale h) (inputs h x) (fun i => packet (h i) (n i)) := by
  have d := Tame.id (k := 3) b.inputs_tame.moderate
  have c : Moderate l (scale h) (fun i => ratio (h i) (n i)) :=
    (b.tail_bound.moderate b.active.above).fst
  have ab := b.ready.mono fun _ r => r.isolated.abound
  have t := Tame.of_abound (k := 3) ?_ ?_ b.Cmod ab
  exact d.fst.prod ((Tame.const c).prod (d.snd.snd.prod ((d.fst.prod d.snd.fst).trans t)))
  · exact b.Cpos.mono fun _ hi => inv_pos.mpr (zero_lt_one.trans_le hi)
  · simpa only [inv_inv] using b.Cmod

lemma pred_tame : Tame 3 l (scale h) (inputs h x) (fun i => pred (h i) (n i)) := by
  have guard : NCGuard l (design h) (fun i => (h i).q.site) (packets h x n) (finish P s) :=
    b.packet_limits.mono fun _ ⟨j, z, hj, hz, hf, _⟩ => ⟨j, z, hj, hz, hf⟩
  simp only [pred_eq]
  exact b.packet_tame.trans (guard.tame b.active.above)

lemma room_pos : ∀ᶠ i in l, 0 < (h i).clearance / (h i).permit.C :=
  b.ready.mono fun _ r => div_pos r.allowed.width.1 (zero_lt_one.trans_le r.sound.range.one_le)

lemma room_unit : ModUnit l (scale h) (fun i => (h i).clearance / (h i).permit.C) := by
  growth [b.active.clearance_unit, b.Cmod, b.Cpos]

lemma joint :
    Compare l (scale h) (errorScale h) (inputs h x)
      (fun i => fly (h i) (n i)) (fun i => pred (h i) (n i)) := by
  refine ⟨b.pred_tame, ?_⟩
  have ab := b.ready.mono fun _ r => r.flight.error
  refine Tame.of_abound b.room_pos ?_ ?_ ab
  · growth [b.room_unit]
  · unfold errorScale
    growth [b.active.clearance_unit, b.Cmod, b.active.moderate_log]

/-! ### Composing in the launch, preparing middle coordinates -/

lemma composed :
    Compare l (scale h) (errorScale h) x
      (fun i => (h i).flight (n i)) (fun i => (h i).prediction (n i)) := by
  simp only [show ∀ i, (h i).prediction (n i) = _ from fun i => funext (prediction_eq _ _),
    show ∀ i, (h i).flight (n i) = _ from fun i => funext (flight_eq _ _)]
  exact ⟨b.inputs_tame.trans b.joint.baseline, b.inputs_tame.trans b.joint.error⟩

lemma difference : Tiny l (scale h)
    (fun i => (h i).flight (n i) (x i) - (h i).prediction (n i) (x i)) :=
  b.composed.tiny b.active.error_tiny

/-- The common limiting output is in the regular rendering domain. -/
lemma renderable :
    NCFixed l (design h) (fun i => ((h i).gain, (h i).flight (n i) (x i)))
      (fun y => render y.1 y.2) ∧
    ∀ᶠ i in l, ((h i).flight (n i) (x i)).1.1.n ≠ -axis _ 0 := by
  rw [← transfer (design h), NCFixed, ← eventually_and]
  filter_upwards [b.packet_limits, b.difference.fibers b.active.above, b.active.gains.fibers,
    fibers_eventually _ b.start.front] with u lim diff gains front
  obtain ⟨j, z, hj, hz, finishNC, rad⟩ := lim
  obtain ⟨k, hk, gainLim⟩ := gains
  let out := finish P s j z
  have hp : Tendsto (fun i => (h i).prediction (n i) (x i)) u.2 (𝓝 out) := by
    refine (finishNC.continuousAt.tendsto.comp hz).congr' ?_
    filter_upwards [hj] with i hi
    rw [Function.comp_apply, ← hi, prediction_eq, pred_eq]
  have hf := tendsto_of_sub_tendsto diff hp
  have hn : ContinuousAt (fun y : K.Out P.D.Ext P.D.d => y.1.1.n) out :=
    (Bin.ncAt_n NCAt.id.fst.fst rad).continuousAt
  have hfront : 0 ≤ ⟪axis _ 0, out.1.1.n⟫ :=
    ge_of_tendsto (tendsto_const_nhds.inner (hn.tendsto.comp hp)) (front.mono fun _ hi => hi.le)
  refine ⟨⟨(k, out), gainLim.prodMk_nhds hf, nc_render hk.2 rad hfront⟩,
    (hn.tendsto.comp hf).eventually (eventually_ne_nhds ?_)⟩
  intro e
  rw [e, inner_neg_right, real_inner_self_eq_norm_sq, norm_axis (NeZero.pos _)] at hfront
  norm_num at hfront

lemma displayed :
    Compare l (scale h) (errorScale h) x
      (fun i => (h i).middle (n i))
      (fun i z => render (h i).gain ((h i).prediction (n i) z)) := by
  have μ := b.active.error_tiny
  have tg := b.active.gains.bound.moderate b.active.above
  have c := (Compare.same (Tame.const tg)).prod b.composed
  have t := b.renderable.1.tame (n := 4) b.active.above
  exact (c.post (t.move (c.tiny μ).symm) μ).congr
    (Eventually.of_forall fun _ => ⟨(middle_eq _ b.setup _ _).symm, rfl⟩)

lemma estimates : FlightEstimates l h g x n where
  valid := by
    have df := (b.composed.other b.active.error_tiny).diff
    filter_upwards [b.ready_near, b.renderable.2, (b.near.estimates b.setup).z.diff,
      df, b.near.mem, b.start.reset] with i hy hf hz hd hg he
    exact valid b.setup hy hf hz hd hg he
  middle := b.displayed.other b.active.error_tiny
  error := by simpa only [sub_add_sub_cancel] using b.displayed.error.add b.start.error
  duration := b.difference.snd.trans b.start.duration

end Batch

/-! ### Cheap middle -/

/-- NC evaluation in a fiber; hardwire finitely many §K algorithms,
one for each permit (and site) that can occur. -/
lemma evaluate {C : Ctx α} {u : α → Input P.D} {T : ℕ → Permit} {N : ℕ}
    (hu : RunsR .nc C u)
    (hL : RunsR .nc C (fun i => (h i).q.L))
    (hn : Runs .nc C n)
    (hs : Runs .nc C (fun i => (h i).q.site))
    (hb : Runs .nc C (fun i => (h i).dispatch.badge))
    (he : ∀ᶠ i in C.l, Ready (h i) (x i) (n i) ∧
      dist (u i) (inputs h x i) ≤ (h i).clearance / (h i).permit.C ∧
      (h i).dispatch.badge < N ∧ (h i).permit = T (h i).dispatch.badge) :
    RunsR .nc C (fun i => fly (h i) (n i) (u i)) := by
  let b (i : α) : Fin (N+1) := ⟨min (h i).dispatch.badge N,
    Nat.lt_succ_of_le (min_le_right ..)⟩
  have rb : Runs .nc C b :=
    Runs.finMk (hb.congr (he.mono fun _ e => (min_eq_left e.2.2.1.le).symm))
  apply RunsR.finite_cases (hs.pair rb)
  rintro ⟨j, k⟩
  let s' := {i | ((h i).q.site, b i) = (j, k)}
  let D := C.on s'
  let p := T k
  change RunsR .nc D _
  rcases D.l.eq_or_neBot with hd | hd
  · exact RunsR.zero.congr (by rw [hd]; exact mem_bot)
  have e : ∀ᶠ i in D.l, Ready (h i) (x i) (n i) ∧
      dist (u i) (inputs h x i) ≤ (h i).clearance / (h i).permit.C ∧
      (h i).q.site = j ∧ (h i).permit = p := by
    apply C.eventually_on.mpr
    filter_upwards [he] with i hi eq
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
    exact ⟨hi.1, hi.2.1, e₁, hi.2.2.2.trans (congrArg _ ((min_eq_left hi.2.2.1.le).symm.trans
      (congrArg Fin.val e₂)))⟩
  have r : K.Range P.t P.D.d p.j p.R p.S p.C := by
    obtain ⟨_, hr, _, _, hp⟩ := e.exists
    rw [← hp]
    exact hr.sound.range
  refine (r.runs j s (hu.on s') (hL.on s') (hn.on s') ?_).congr ?_
  · filter_upwards [e] with i hi
    rw [← hi.2.2.1, ← hi.2.2.2]
    exact ⟨_, _, _, hi.1.allowed, hi.2.1⟩
  · filter_upwards [e] with i hi
    rw [← hi.2.2.1]
    rfl

/-- Use cheaper-to-read stand-ins for the continuous inputs, invoking
tameness of `fly` to control error, and `evaluate` as a black box on
the resulting nearby problems. Discrete inputs include log length so
that length itself can be computed to arbitrary precision. -/
lemma Batch.cheap_flight {S : Late P.Outer α}
    (b : Batch S.l h g x n) (a : Aware S h) (hx : Cheap S x) (hn : Free S n) :
    Cheap S (fun i => (h i).flight (n i) (x i)) := by
  simp only [flight_eq]
  obtain ⟨_, hu, hb⟩ := b.setup.compute a b.near hx
  have hu' : Cheap S (inputs h x) := a.mass.pair hu
  have hs := (b.setup.legible a.toSeen).site
  have sc : Subscale S.l (scale h) S.L :=
    (P.sep_a_L.subscale.comp_tendsto a.query).trans a.toHere.subscale_L
  have t := (b.joint.other b.active.error_tiny).scale sc
  have hm := late_moderate_iff.mpr t.moderate
  apply Cheap.transfer ((a.toHeard.free_n.pair hn).pair (hs.pair hb)) hu' hm
  intro u near
  have tiny := late_near_iff.mp near.symm
  refine ⟨fun i => fly (h i) (n i) (u i), (late_near_iff.mpr (t.tiny tiny)).symm, ?_⟩
  have d : ∀ᶠ i in S.l, dist (u i) (inputs h x i) ≤ (h i).clearance / (h i).permit.C := by
    simp only [dist_eq_norm]
    growth [b.room_unit, b.room_pos, tiny, sc]
  obtain ⟨T, N, table⟩ := (b.setup.terminals s).table
  filter_upwards [a.toHere.poly_n, a.toHere.fiber_o, S.eventually_l.mp d,
    S.eventually_l.mp b.ready, S.eventually_l.mp (a.query.eventually table),
    S.eventually_l.mp b.active.panel] with o poly fiber d ready tab panel
  intro z hz C hw hu
  apply evaluate (x := x) (T := T o) (N := N o) hu (Song.Known.powTwo hw.fst.fst poly)
    hw.fst.snd hw.snd.fst hw.snd.snd
  change ∀ᶠ i in S.fiber o, _
  filter_upwards [fiber, d, ready, tab, panel] with i e d r tab panel
  exact ⟨r, d, e ▸ tab _ panel⟩

lemma Batch.cheap_middle {S : Late P.Outer α}
    (b : Batch S.l h g x n) (a : Aware S h) (hx : Cheap S x) (hn : Free S n) :
    Cheap S (fun i => (h i).middle (n i) (x i)) := by
  simp only [middle_eq _ b.setup]
  exact b.renderable.1.cheap a.proj ((gain_cheap b.setup a).pair (b.cheap_flight a hx hn))

end After

/-- Half-flight part of §J: the trial maps up to the middle give all the
input required in `GoodHalf`. -/
public theorem stageSpec :
    K.Spec → ∀ P : Problem, P.Layouts → P.Legible → P.Backstage →
      P.GoodInput → P.Terminals → P.GoodHalf := by
  intro k P hl hg hb hi ht
  have w : Setup P := ⟨k, hl, hg, hb, hi, ht⟩
  exact {
    agree := w.agree
    ticket a := a.ticket_bound w
    estimates r := r.estimates w
    flight hx hc := After.Batch.estimates ⟨w, hx, hc⟩
    cheap_ticket := w.cheap_ticket
    cheap_z a hx cheap := (w.compute a hx cheap).1
    cheap_middle a hx hc := After.Batch.cheap_middle ⟨w, hx, hc⟩ a
  }

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half
