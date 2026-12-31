module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Solver.SolverBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Solver
open Analysis.AsymptoticField Set
open scoped FastCol

/-!
## Evolution along one folded step (Paper II A5.2)

In the moving coordinates of a step, the kinetics rate is slow.
Use the traversal Picard lemma on a whole step with normalized
time; rates already account for all clock factors. Work here
initially without any flatness assumption at entry, then obtain endpoint
symmetry. See `Running.final_flat`.
-/

section

variable [Scale]

theorem duration : Sig.TimeSet times where
  zero := zero_times
  norm _ ht := ht
  conn := by
    refine ⟨fun x hx y hy t ht => ?_⟩
    rcases le_total 0 t with h | h
    · exact (norm_mono h ht.2).trans hy
    · exact le_trans (by simpa using norm_mono (neg_nonneg.mpr h) (neg_le_neg ht.1)) hx

theorem unit_times : Icc 0 1 ⊆ times := duration.conn.out zero_times one_times

theorem mul_time {a b : 𝓡} (ha : a ∈ times) (hb : b ∈ times) : a * b ∈ times := by
  show ‖a * b‖ ≤ 1
  rw [norm_mul]
  exact ProductBound.le_one ha (norm_nonneg _) hb

variable [p : Params]

/-- Gain usable both for solving and symmetrizing. -/
abbrev gain := cpowN (- p.S 190 / 2)

theorem gain_smaller [FarApart] : ‖gain‖ < minError := by trop

theorem gain_ok [FarApart] : Sig.Gain gain :=
  ⟨(cpowN_pos _).ne', gain_smaller.trans minError_lt_one⟩

variable [Setup]

abbrev Mild (τ : 𝓡) := ‖τ‖ ≤ Slot.sigLoose

abbrev clock (i : 𝓡) := μ / route.q i

/-- Actual rate (g permits rotating the geometric motion). -/
def rate (R : Scene → State) (τ i : 𝓡) (g : O2) (t : 𝓡) (u : State) : State :=
  clock i • R ⟨i, t, g, τ, u⟩

/-- State path in the step; here use the actual motion (identity rotation). -/
def step (R : Scene → State) (τ i : 𝓡) (u : State) (t : 𝓡) : State :=
  Sig.solve (rate R τ i 1) u t

variable {R : Scene → State} {τ i : 𝓡}

theorem norm_clock (hi : i ∈ route.steps) : ‖clock i‖ ≤ maxClock :=
  calc
    _ = ‖μ‖ / ‖route.q i‖ := norm_div ..
    _ ≤ ‖μ‖ := div_le_self (norm_nonneg _) (routeGood.node (Route.src hi)).norm_q_lb
    _ ≤ _ := Setup.drive.clock

theorem clock_small [FarApart] : ‖clock i‖ ≤ ‖route.q i‖⁻¹ := by
  rw [clock, norm_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity)
    (Setup.drive.clock.trans (maxClock_lt.trans minError_lt_one).le)

theorem rate_small [FarApart] (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    (g : O2) {t} (ht : t ∈ times) {u} (hu : Narrow i u) :
    Narrow i (gain⁻¹ • rate R τ i g t u) := by
  have hd : ‖gain⁻¹ * clock i‖ ≤ σ * ‖route.q i‖⁻¹ := by
    rw [norm_mul, clock, norm_div, div_eq_mul_inv, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left Setup.drive.clock (norm_nonneg _)).trans
      (le_trans (by trop) Setup.min)
  have ha : ‖gain⁻¹ * clock i‖ ≤ σ := hd.trans (cost_eta_le_sigma (Route.src hi))
  rw [rate, smul_smul]
  exact box_scale (h.rate (s := ⟨i, t, g, τ, u⟩) ⟨hi, ht, hm, hu⟩) (ha.trans Setup.small.le)
    (fun k => by simpa using hd.trans (cost_min (Route.src hi) k)) (by simpa using ha)

theorem disc_rate (h : Works R) (hi : i ∈ route.steps)
    {τ t : 𝓡 → 𝓡} {g : 𝓡 → O2} {u : 𝓡 → State}
    (hm : ∀ z, ‖z‖ < 1 → Mild (τ z)) (dm : Disc τ)
    (dg : TurnPlot g)
    (ht : ∀ z, ‖z‖ < 1 → t z ∈ times) (dt : WDisc (t 0) waveWidth t)
    (hu : ∀ z, ‖z‖ < 1 → Narrow i (u z)) (du : Sig.Plot univ u) :
    Sig.Plot univ (fun z => rate R (τ z) i (g z) (t z) (u z)) := by
  have p : Scene.Plot (fun z => ⟨i, t z, g z, τ z, u z⟩) :=
    ⟨fun z hz => ⟨hi, ht z hz, hm z hz, hu z hz⟩, fun _ _ => rfl, dt, dg,
      dm, fun x => du x trivial⟩
  exact fun x _ => (Disc.const (clock i)).smul (h.plot p x)

theorem ni_rate (h : Works R) (hm : Mild τ)
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {U : Set Z}
    {i t : Z → 𝓡} {g : Z → O2} {u : Z → State}
    (hi : MapsTo i U route.steps) (ni : NearlyInternalOn i U)
    (ng : NearlyInternalOn g U) (ht : MapsTo t U times) (nt : NearlyInternalOn t U)
    (hu : ∀ z ∈ U, Narrow (i z) (u z)) (nu : NearlyInternalOn (fun w => u w.1 w.2) (U ×ˢ univ)) :
    NearlyInternalOn (fun w => rate R τ (i w.1) (g w.1) (t w.1) (u w.1) w.2) (U ×ˢ univ) := by
  have nc : NearlyInternalOn (fun z => clock (i z)) U :=
    (NearlyInternalOn.const _).div (routeGood.q_ni.comp ni fun _ hz => Route.src (hi hz))
      fun _ hz => (routeGood.node (Route.src (hi hz))).q_ne
  apply (nc.comp NearlyInternalOn.id.fst (fun _ hw => hw.1)).smul
  exact h.ni (s := fun z => ⟨i z, t z, g z, τ, u z⟩)
    ⟨fun z hz => ⟨hi hz, ht hz, hm, hu z hz⟩, ni, nt, ng, NearlyInternalOn.const _, nu⟩

variable [FarApart]

theorem evolves (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps) :
    Sig.Evo univ (Narrow i) times gain (rate R τ i 1) where
  box := narrow_box (Route.src hi)
  time := duration
  gain := gain_ok
  small _ ht _ hu := rate_small h hm hi _ ht hu
  ni := by
    intro Z Z₀ _ U t u ht nt hu nu
    exact ni_rate h hm (i := fun _ => i) (g := fun _ => 1) (fun _ _ => hi)
      (NearlyInternalOn.const _) (NearlyInternalOn.const _) ht nt hu nu
  plot t ht _ hu du :=
    disc_rate h hi (g := fun _ => 1) (τ := fun _ => τ) (t := fun _ => t)
      (fun _ _ => hm) (Disc.const _) (.const _)
      (fun _ _ => ht) (.const _ waveWidth_pos.le) hu du

variable [Sig.SolveTheory]

theorem disc_step (h : Works R) (hi : i ∈ route.steps) {τ : 𝓡 → 𝓡} {u : 𝓡 → State}
    (hm : ∀ z, ‖z‖ < 1 → Mild (τ z)) (dm : Disc τ)
    (hu : ∀ z, ‖z‖ < 1 → Narrow i (u z)) (du : ∀ x, Disc fun z => u z x)
    {t} (ht : t ∈ times) (x) :
    Disc fun z => step R (τ z) i (u z) t x := by
  refine Sig.plot_solve (fun z hz => evolves h (hm z hz) hi) hu (fun x _ => du x)
    ?_ _ ht x trivial
  intro s hs v hv dv
  exact disc_rate h hi (g := fun _ => 1) (t := fun _ => s) hm dm
    (.const _) (fun _ _ => hs) (.const _ waveWidth_pos.le) hv dv

theorem ni_piece (h : Works R) (hm : Mild τ) {u : StackData} (hu : Stack route.nodes u) :
    NearlyInternalOn (fun q => step R τ q.1 (u q.1) q.2.1 q.2.2) (route.steps ×ˢ times ×ˢ univ) := by
  unfold step
  refine Sig.ni_solve (F := fun i => rate R τ i 1) (D := route.steps)
    (S := fun _ => univ) (B := Narrow) (a := u) (fun _ hi => evolves h hm hi)
    ⟨1, fun _ hi => narrow_bound (Route.src hi)⟩
    (fun _ hi => (hu.mem (Route.src hi)).1)
    (hu.ni.mono fun _ hp => ⟨Route.src hp.1, hp.2⟩) ?_
  intro v hv nv
  let U := route.steps ×ˢ times
  have n : NearlyInternalOn (fun q => v q.1.1 q.1.2 q.2) (U ×ˢ univ) :=
    nv.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      fun _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
  exact (ni_rate h hm (U := U) (i := Prod.fst) (t := Prod.snd)
    (g := fun _ => 1) (u := fun q => v q.1 q.2)
    (fun _ hz => hz.1) NearlyInternalOn.id.fst (NearlyInternalOn.const _)
      (fun _ hz => hz.2) NearlyInternalOn.id.snd
    (fun _ hz => hv _ hz.1 _ hz.2) n).comp
      ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
      (fun _ hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩)

structure Running (R : Scene → State) (τ i : 𝓡) (u : State) : Prop where
  works : Works R
  mild : Mild τ
  index : i ∈ route.steps
  box : Narrow i u

namespace Running
variable {u : State} (h : Running R τ i u)
include h

theorem solution : Sig.Solution univ (Narrow i) times (rate R τ i 1) u (step R τ i u) :=
  Sig.solve_solution (evolves h.works h.mild h.index) h.box

theorem start : step R τ i u 0 = u :=
  funext fun _ => h.solution.start trivial

theorem ready {t} (ht : t ∈ times) :
    Scene.Ready ⟨i, t, 1, τ, step R τ i u t⟩ :=
  ⟨h.index, ht, h.mild, h.solution.mem t ht⟩

theorem final : Narrow i (step R τ i u 1) := h.solution.mem 1 one_times

theorem deriv {t} (ht : t ∈ times) (x) :
    HasDerivAt (fun t => step R τ i u t x) (rate R τ i 1 t (step R τ i u t) x) t :=
  (h.solution.deriv t ht x trivial).hasDerivAt (times_open.mem_nhds ht)

theorem time {t} (ht : t ∈ times) {w} (hw : WDisc t waveWidth w) (x) :
    Disc fun z => step R τ i u (w z) x := by
  obtain rfl : w 0 = t := hw.center
  have m z (hz : ‖z‖ < 1) : w z ∈ times := times_move ht (hw.width hz)
  refine Sig.plot_solve_time (evolves h.works h.mild h.index) h.box w hw.disc m
    ?_ x trivial
  intro r hr v hv dv
  refine disc_rate h.works h.index (g := fun _ => 1) (τ := fun _ => τ)
    (t := fun z => r * w z) (fun _ _ => h.mild) (Disc.const _)
    (.const _) ?_ ?_ hv dv
  · exact fun z hz => mul_time (unit_times hr) (m z hz)
  · exact (hw.const_mul r).mono (mul_le_of_le_one_left waveWidth_pos.le (unit_times hr))

theorem small : Narrow i (gain⁻¹ • (step R τ i u 1 - u)) :=
  Sig.solution_small (evolves h.works h.mild h.index) h.solution _ one_times

/-! ### Refined increments in step

For increments in the two variables driving second-primitive recovery,
we need more than just the gain times the box size. Integrate rates to
expose a full clock factor μ/q.
-/

theorem point (x) : NearlyInternalOn (fun t => step R τ i u t x) times :=
  ni_slice h.solution.ni x

theorem change_eq : ∃ v, Wide i v ∧ step R τ i u 1 = u + clock i • v := by
  let w t := R ⟨i, t, 1, τ, step R τ i u t⟩
  have nw : NearlyInternalOn (Function.uncurry w) (times ×ˢ univ) :=
    h.works.ni (s := fun t => ⟨_, _, _, _, _⟩)
      ⟨fun _ ht => h.ready ht, .const _, .id, .const _, .const _, h.solution.ni⟩
  refine ⟨avg w, box_avg (Route.src h.index)
    (fun _ ht => h.works.rate (h.ready (unit_times ht)))
    (nw.mono (prod_mono_left unit_times)), ?_⟩
  funext x
  have s := duration.conn.uIcc_subset zero_times one_times
  have nx := (ni_slice nw x).mono s
  rw [Pi.add_apply, Pi.smul_apply, avg, ← intervalIntegral_smul nx,
    intervalIntegral_eq_sub (f := fun t => clock i • w t x) ((h.point x).mono s)
      (fun _ ht => (h.deriv (s ht) x).hasDerivWithinAt), h.start, add_sub_cancel]

theorem mer_change (x) :
    ‖step R τ i u 1 x .mer - u x .mer‖ ≤ ‖route.q i‖⁻¹ := by
  obtain ⟨v, hv, e⟩ := h.change_eq
  rw [e, Pi.add_apply, Pi.add_apply, add_sub_cancel_left,
    Pi.smul_apply, Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hv.con _).le x)).trans clock_small

theorem eta_change (x) :
    ‖vv ((step R τ i u 1).get .eta) x - vv (u.get .eta) x‖ ≤ ‖route.q i‖⁻¹ := by
  obtain ⟨v, hv, e⟩ := h.change_eq
  have r : Regular (clock i • v.get .eta) := ((hv.con .eta).const_smul _).reg
  change ‖D 2 _ x - D 2 _ x‖ ≤ _
  rw [e, get_add, get_smul, D_add (reg h.box _) r, D_smul,
    Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hv.eta_v.le x)).trans clock_small

end Running

/-! ### Carrying the marker

A uniform bound A for the defect improves across a step: the change
is at most A times maxClock, by the marker condition on the rate.
Later this telescopes through all seams to give exact vanishing.
-/

section
omit [Sig.SolveTheory] [FarApart]

theorem norm_defect {u : State} (hu : Narrow i u) (x) : ‖u.defect x‖ ≤ 1 := by
  rw [State.defect, norm_mul]
  refine ProductBound.le_one ((hu.con _).le x) (norm_nonneg _) ?_
  exact um_sub ((hu.con _).le x) norm_one.le

omit [Setup] [Params] in
theorem ni_defect {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
    {u : X → State} {x : X → Lab} (hn : NearlyInternalOn (fun z => u z (x z)) U) :
    NearlyInternalOn (fun z => (u z).defect (x z)) U :=
  (hn.apply _).mul ((hn.apply _).sub (NearlyInternalOn.const _))

omit [Setup] [Params] in
theorem deriv_defect {u : 𝓡 → State} {t : 𝓡} {x : Lab} {c : 𝓡} {v : State}
    (hd : HasDerivAt (fun s => u s x) (c • v x) t) :
    HasDerivAt (fun s => (u s).defect x)
      (c * (v x (.ink .a) * (u t x (.ink .g) - 1) + u t x (.ink .a) * v x (.ink .g))) t := by
  have d (k) : HasDerivAt (fun s => u s x k) (c * v x k) t :=
    hasDerivAt_pi.mp hd k
  rw [mul_add, ← mul_assoc c, mul_left_comm c (u t x _)]
  exact (d _).mul ((d _).sub_const _)

end

theorem Running.marker {u : State} (h : Running R τ i u) {A : ℝ} (ha : 0 ≤ A)
    (hy : ∀ t ∈ times, ∀ x, ‖(step R τ i u t).defect x‖ ≤ A)
    {t} (ht : t ∈ times) (x) :
    ‖(step R τ i u t).defect x - u.defect x‖ ≤ maxClock * A := by
  have sub := duration.conn.uIcc_subset zero_times ht
  have n : NearlyInternalOn (fun r => (step R τ i u r).defect x) (uIcc 0 t) :=
    ni_defect ((h.point x).mono sub)
  let v r := R ⟨i, r, 1, τ, step R τ i u r⟩
  have d (r) (hr : r ∈ uIcc 0 t) :=
    (deriv_defect (c := clock i) (v := v r)
      (h.deriv (sub hr) x)).hasDerivWithinAt (s := uIcc 0 t)
  conv_lhs => arg 1; rhs; rw [← h.start]
  refine (n.norm_sub_le' d ?_).trans
    (mul_le_of_le_one_left (mul_nonneg maxClock_pos.le ha) (by rw [sub_zero]; exact ht))
  intro r hr
  rw [norm_mul]
  exact mul_le_mul (norm_clock h.index)
    (h.works.marker (h.ready (sub hr)) (hy _ (sub hr)) x)
    (norm_nonneg _) maxClock_pos.le

end

/-!
## Exact flatness at step exit

Paper II A5.2: symmetry of the dynamics is exact in Col, using
the schedules from `Sig`. Each schedule leg replays a common motion
or its reverse conjugated by an orthogonal action. The cadence
inside the leg stays fixed for the replay; we compare playing the
schedule as given and playing it in any rotated pose. `FlowTheory.symmetrize`
handles exactly this comparison.
-/

section

variable [Scale]

def sign (g : O2) (k : Var) := if k.angOdd then g.sign else 1

theorem pose_get (u : State) (g : O2) (k) :
    (u.poseBy g).get k = sign g k • fun x => u.get k (turn g⁻¹ x) := rfl

theorem pose_one (u : State) : u.poseBy 1 = u := by
  funext x k
  simp [State.poseBy]

theorem fix_iff (u : State) :
    (∀ g, u.poseBy g = u) ↔ u.Flat := by
  constructor
  · intro hu
    have act (g) (k) (x) : u.get k (turn g x) = sign g k * u.get k x := calc
      _ = (u.poseBy g).get k (turn g x) := by rw [hu]
      _ = _ := by rw [pose_get, Pi.smul_apply, inv_turn]; rfl
    have ax k : Axisym (u.get k) := by
      intro x θ
      simpa only [turn_proper, sign, O2.sign_proper, ite_self, one_mul] using
        act (O2.proper θ) k x
    refine ⟨ax, ?_⟩
    intro k hk
    funext x
    let g : O2 := ⟨0, true⟩
    have e := act g k x
    rw [(ax k).turn, sign, ite_eq_left hk, show g.sign = -1 from rfl, neg_one_mul] at e
    exact neg_eq_self.mp e.symm
  · intro hf g
    funext x k
    change (u.poseBy g).get k x = u.get k x
    rw [pose_get, Pi.smul_apply, (hf.axis k).turn, sign]
    split
    · rename_i h
      rw [hf.zero k h, Pi.zero_apply, smul_zero]
    · rw [one_smul]

theorem ni_pose {S : Set 𝓡} {u : 𝓡 → State} (g : O2)
    (nu : NearlyInternalOn (fun p => u p.1 p.2) (S ×ˢ univ)) :
    NearlyInternalOn (fun p => (u p.1).poseBy g p.2) (S ×ˢ univ) :=
  NearlyInternalOn.pi fun k => (NearlyInternalOn.const (sign g k)).mul
    ((nu.apply k).comp (NearlyInternalOn.id.fst.prod
      (ni_turn (NearlyInternalOn.const g⁻¹) NearlyInternalOn.id.snd))
      fun _ hp => ⟨hp.1, trivial⟩)

theorem deriv_pose (g : O2) {u : 𝓡 → State} {v : State} {t}
    (hd : ∀ y, HasDerivAt (fun s => u s y) (v y) t) (x) :
    HasDerivAt (fun s => (u s).poseBy g x) (v.poseBy g x) t := by
  let L : (Var → 𝓡) →L[𝓡] Var → 𝓡 :=
    .pi fun k => sign g k • ContinuousLinearMap.proj k
  exact L.hasFDerivAt.comp_hasDerivAt t (hd (turn g⁻¹ x))

theorem D_pose {u : State} (hr : ∀ k, Regular (u.get k)) (g : O2) (x k j) :
    D j ((u.poseBy g).get k) x =
      sign g k * fderiv 𝓡 (u.get k) (turn g⁻¹ x) (turnL g⁻¹ (asymptoticUnitVec j)) := by
  rw [pose_get, D_smul, Pi.smul_apply]
  simp only [D, cv, fderiv_comp_turn (hr k), smul_eq_mul]

theorem vacant_pose {u : State} (hr : ∀ k, Regular (u.get k))
    (g : O2) {x} (hv : Vacant u (turn g⁻¹ x)) : Vacant (u.poseBy g) x := by
  obtain ⟨a, b, d⟩ := hv
  unfold D cv at a b d
  simp [Vacant, D_pose hr, a, b, d, sign, Var.angOdd]

variable [Params] [Setup] {u : State} {τ i : 𝓡} {R : Scene → State}

theorem narrow_pose (hi : i ∈ route.nodes) (h : Narrow i u) (g : O2) :
    Narrow i (u.poseBy g) := by
  have t k := (h.con k).turn (frame hi).axis g⁻¹
  have e k : ‖sign g k‖ = 1 := by unfold sign; split <;> simp
  have con k : tube.Layer i ((u.poseBy g).get k) (cost i k) := by
    rw [pose_get]
    exact ((t k).const_smul _).mono (by rw [e, one_mul])
  have m k : mass ((u.poseBy g).get k) = mass (u.get k) :=
    (mass_const_mul (fun x => u.get k (turn g⁻¹ x)) (sign g k)).trans (by
      rw [e, one_mul, mass_turn (reg h _).ni (h.con _).per])
  refine ⟨con, ?_, ?_, ?_, ?_, ?_, (m _).le.trans h.mass_mer, (m _).le.trans h.mass_ang⟩
  · rw [pose_get, show sign g .eta = 1 from rfl, one_smul,
      funext (vv_turn (reg h .eta) g⁻¹)]
    exact h.eta_v.turn (frame hi).axis _
  · intro x k
    rw [State.poseBy, State.poseBy, turn_blink, h.blink, mul_left_comm]
  · intro x hx
    rw [State.poseBy, h.supp_eta (by rw [route.turn_level]; exact hx), mul_zero]
  · intro x hx p
    rw [State.poseBy, h.supp_ink (by rw [route.turn_level]; exact hx), mul_zero]
  · intro x hx
    exact (vacant_iff (fun k => (con k).reg)).mp (vacant_pose (reg h) _
      (vacant h (by rw [route.turn_level]; exact hx)))

theorem rate_pose (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    {t} (ht : t ∈ times) (hu : Narrow i u) (g : O2) :
    rate R τ i g t (u.poseBy g) = (rate R τ i 1 t u).poseBy g := by
  have s : Scene.Ready ⟨i, t, 1, τ, u⟩ := ⟨hi, ht, hm, hu⟩
  have s' : Scene.Ready ⟨i, t, g, τ, u.poseBy g⟩ :=
    ⟨hi, ht, hm, narrow_pose (Route.src hi) hu g⟩
  rw [rate, rate, h.rotates s s' (g := g) ⟨rfl, rfl, fun x => by simp [Scene.place], rfl⟩]
  exact funext fun _ => funext fun _ => mul_left_comm ..

theorem posed_solution (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    {y : 𝓡 → State} (s : Sig.Solution univ (Narrow i) times (rate R τ i 1) u y)
    (hf : u.Flat) (g : O2) :
    Sig.Solution univ (Narrow i) (Icc 0 1) (rate R τ i g) u (fun t => (y t).poseBy g) where
  mem t ht := narrow_pose (Route.src hi) (s.mem t (unit_times ht)) _
  ni := (ni_pose g s.ni).mono fun _ hp => ⟨unit_times hp.1, hp.2⟩
  start := by
    have e : y 0 = u := funext fun _ => s.start trivial
    rw [e, (fix_iff _).mpr hf g]
    exact fun _ _ => rfl
  deriv t ht x _ := by
    have tt := unit_times ht
    rw [rate_pose h hm hi tt (s.mem t tt)]
    exact (deriv_pose g (fun z => (s.deriv t tt z trivial).hasDerivAt
      (times_open.mem_nhds tt)) x).hasDerivWithinAt

/-! ### Rates replay whenever the conjugated spatial motions do -/

def motion (i : 𝓡) (g : O2) (t : 𝓡) (x : AsymptoticVector3) :=
  g.act ((play i).f t (g⁻¹.act x))

theorem periodic (g : O2) (t x) :
    motion i (O2.proper 1 * g) t x = motion i g t x := by
  simp only [motion, O2.mul_act, mul_inv_rev, ← O2.proper_neg,
    O2.act_proper_int (one_mem _), O2.act_proper_int (neg_mem (one_mem _))]

theorem rate_eq (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    {t t'} (ht : t ∈ times) (ht' : t' ∈ times) (hu : Narrow i u) {g g' : O2}
    (e : ∀ x, motion i g t x = motion i g' t' x) :
    rate R τ i g t u = rate R τ i g' t' u := by
  have s : Scene.Ready ⟨i, t, g, τ, u⟩ := ⟨hi, ht, hm, hu⟩
  have s' : Scene.Ready ⟨i, t', g', τ, u⟩ := ⟨hi, ht', hm, hu⟩
  rw [rate, rate, h.rotates s' s (g := 1), pose_one]
  refine ⟨rfl, rfl, fun x => ?_, (pose_one u).symm⟩
  simp only [Scene.place, turn_one, Route.turn_place, O2.one_act]
  exact e _

def leg (R : Scene → State) (τ i : 𝓡) (ξ : 𝓡 → 𝓡) :
    Sig.Leg Lab (Var → 𝓡) :=
  fun g _ t => rate R τ i g (ξ t)

theorem leg_ok [FarApart]
    (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    {ξ : 𝓡 → 𝓡} (m : MapsTo ξ (Icc 0 1) times) (n : NearlyInternal ξ) :
    Sig.LegOK univ (Narrow i) gain (leg R τ i ξ) where
  box := narrow_box (Route.src hi)
  gain := gain_ok
  small g _ _ ht _ hu := rate_small h hm hi g (m ht) hu
  periodic g _ _ ht _ hu := fun _ _ =>
    congrFun (rate_eq h hm hi (m ht) (m ht) hu (periodic g _)) _
  plot g _ t ht θ _ d hθ hu du :=
    disc_rate h hi (t := fun _ => ξ t) (g := fun z => O2.proper (θ z) * g)
      (τ := fun _ => τ) (fun _ _ => hm) (Disc.const _) ⟨g, θ, d, hθ, rfl⟩
      (fun _ _ => m ht) (.const _ waveWidth_pos.le) hu du
  ni := by
    intro Z Z₀ _ D g b t u ng _ mt nt hu nu
    exact ni_rate h hm (i := fun _ => i) (t := fun z => ξ (t z)) (fun _ _ => hi)
      (NearlyInternalOn.const _) ng (fun _ hz => m (mt hz)) (n.comp nt (fun _ _ => trivial)) hu nu

/-! ### Use the schedule

Take the last leg as the template leg (its label is the identity),
and use also its reverse. Then the rates, for any initial rotation g,
really replay these two legs in the sense of `Sig`.
-/

section

variable (s : Sig.Schedule)

def template (t : 𝓡) := s.t (s.n - 1) + t * s.L⁻¹

omit [Setup] [Params]

theorem start_time {k} (hk : k ∈ s.idx) : s.t k ∈ times :=
  unit_times (s.mem_t k ⟨hk.1, hk.2.1, hk.2.2.trans (sub_le_self _ zero_le_one)⟩)

theorem first_time {k t} (hk : k ∈ s.idx) (ht : t ∈ Icc 0 1) :
    s.t k + t * s.L⁻¹ ∈ times :=
  times_add (start_time s hk) (mul_time (unit_times ht) s.norm_inv_L.le)

theorem second_time {k t} (hk : k ∈ s.idx) (ht : t ∈ Icc 0 1) :
    s.t k + s.L⁻¹ + t * (s.w k * s.L⁻¹) ∈ times :=
  times_add (times_add (start_time s hk) s.norm_inv_L.le)
    (mul_time (unit_times ht) (mul_time (s.norm_w k hk) s.norm_inv_L.le))

theorem template_time : MapsTo (template s) (Icc 0 1) times :=
  fun _ => first_time s s.last_mem

theorem ni_template : NearlyInternal (template s) :=
  (NearlyInternalOn.const _).add (NearlyInternalOn.id.mul (NearlyInternalOn.const _))

end

theorem replays (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    {s} (hp : (play i).Replays s) (g : O2) :
    Sig.Replays univ (Narrow i) s g false
      (leg R τ i (template s)) (leg R τ i (fun t => template s (1 - t))) (rate R τ i g) := by
  obtain ⟨f, hf⟩ := hp
  have tf {t} (ht : t ∈ Icc 0 1) (x) : (play i).f (template s t) x = f t x := by
    simpa only [template, s.g_last, O2.one_act] using (hf _ s.last_mem _ ht x).1
  have e {t t' : 𝓡} (ht' : t' ∈ Icc 0 1) {b : O2}
      (ha : ∀ x, (play i).f t (b.act x) = b.act (f t' x)) (x) :
      motion i g t x = motion i (g * b) (template s t') x := by
    rw [motion, motion, mul_inv_rev, O2.mul_act, O2.mul_act, tf ht', ← ha, O2.act_inv_cancel]
  constructor
  · intro k hk t ht u hu x _
    exact congrFun (rate_eq h hm hi (first_time s hk ht) (template_time s ht) hu
      (e ht fun y => (hf k hk t ht y).1)) x
  · intro k hk hn t ht u hu x _
    exact congrFun (rate_eq h hm hi (second_time s hk ht)
      (template_time s (Icc.one_sub_mem ht)) hu (e (Icc.one_sub_mem ht)
        fun y => (hf k hk t ht y).2 hn)) x

variable [FarApart] [Sig.FlowTheory]

theorem flat_solution (h : Works R) (hm : Mild τ) (hi : i ∈ route.steps)
    {y : 𝓡 → State} (sol : Sig.Solution univ (Narrow i) times (rate R τ i 1) u y)
    (hf : u.Flat) : (y 1).Flat := by
  obtain ⟨s, hs, size, hp⟩ := (Setup.drive.wave hi).symm
  have hn : ‖s.n‖ * ‖gain‖ < 1 :=
    (mul_le_mul_of_nonneg_right size (norm_nonneg _)).trans_lt
      ((inv_mul_lt_iff₀ minError_pos).mpr (by simpa using gain_smaller))
  apply (fix_iff _).mp
  intro g
  have e := Sig.symmetrize hs
    (leg_ok h hm hi (template_time s) (ni_template s))
    (leg_ok h hm hi (ξ := fun t => template s (1 - t))
      (fun _ ht => template_time s (Icc.one_sub_mem ht))
      ((ni_template s).comp ((NearlyInternalOn.const _).sub NearlyInternalOn.id) fun _ _ => trivial))
    hn (replays h hm hi hp g) (replays h hm hi hp 1)
    (posed_solution h hm hi sol hf g) (posed_solution h hm hi sol hf 1)
  exact (funext fun _ => e trivial).trans (pose_one _)

theorem Running.final_flat [Sig.SolveTheory]
    (h : Running R τ i u) (hf : u.Flat) : (step R τ i u 1).Flat :=
  flat_solution h.works h.mild h.index h.solution hf

end

/-! ## The fixed point on node data -/

section
variable [Scale] [Params] [Setup]

def exit (R : Scene → State) (τ : 𝓡) (n : StackData) : StackData :=
  fun i => step R τ i (n i) 1

/-- Increment, normalized to fit the state box without gain. -/
def kick (R : Scene → State) (τ : 𝓡) (n : StackData) : StackData :=
  gain⁻¹ • (exit R τ n - n)

def update (R : Scene → State) (τ : 𝓡) (u : State) (n : StackData) : StackData :=
  seed u + gain • roll (kick R τ n)

/-- Choose seam data and build the trace. -/
def nodes (R : Scene → State) (τ : 𝓡) (u : State) : StackData :=
  rack.fp (update R τ u)

def stitch (R : Scene → State) (τ : 𝓡) (n : StackData) : Trace :=
  ⟨n, fun i => step R τ i (n i)⟩

variable {R : Scene → State} {τ : 𝓡} {n : StackData} {u : State}

theorem run_node (h : Works R) (m : Mild τ) (hn : Stack route.nodes n)
    {i} (hi : i ∈ route.steps) : Running R τ i (n i) :=
  ⟨h, m, hi, (hn.mem (Route.src hi)).1⟩

-- Reassociate one NIOn test before instantiating with our solutions; the
-- kernel needn't compare differently applied Picard expressions.
theorem ni_endpoint {f : 𝓡 → 𝓡 → State}
    (hf : NearlyInternalOn (fun p => f p.1 p.2.1 p.2.2) (route.steps ×ˢ times ×ˢ univ)) :
    NearlyInternalOn (fun p => f p.1 1 p.2) (route.steps ×ˢ univ) :=
  hf.comp (NearlyInternalOn.id.fst.prod
    ((NearlyInternalOn.const 1).prod NearlyInternalOn.id.snd)) fun _ hp =>
    ⟨hp.1, one_times, hp.2⟩

variable [FarApart] [Sig.SolveTheory]

section Update

variable [Sig.FlowTheory]

theorem stack_kick (h : Works R) (m : Mild τ) (hn : Stack route.nodes n) :
    Stack route.steps (kick R τ n) where
  mem i hi := by
    have a := run_node h m hn hi
    have f := (hn.mem (Route.src hi)).2
    exact ⟨a.small, flat_smul (flat_sub (a.final_flat f) f) _⟩
  ni := by
    have e : NearlyInternalOn (Function.uncurry (exit R τ n)) (route.steps ×ˢ univ) := by
      unfold exit Function.uncurry
      exact ni_endpoint (f := fun i => step R τ i (n i)) (ni_piece h m hn)
    exact (NearlyInternalOn.const gain⁻¹).smul (e.sub (hn.ni.mono fun _ hp => ⟨Route.src hp.1, hp.2⟩))

theorem plot_update (h : Works R) {τ : 𝓡 → 𝓡} {u : 𝓡 → State} {n : 𝓡 → StackData}
    (m : ∀ z, ‖z‖ < 1 → Mild (τ z)) (dm : Disc τ)
    (du : ∀ x, Disc fun z => u z x)
    (hn : ∀ z, ‖z‖ < 1 → Stack route.nodes (n z)) (dn : rack.plot n) :
    rack.plot fun z => update R (τ z) (u z) (n z) := by
  rw [rack_plot] at dn ⊢
  have dk (i) (hi : i ∈ route.steps) (x) : Disc fun z => kick R (τ z) (n z) i x :=
    (Disc.const gain⁻¹).smul ((disc_step h hi m dm
      (fun z hz => ((hn z hz).mem (Route.src hi)).1)
      (dn _ (Route.src hi)) one_times x).sub (dn _ (Route.src hi) x))
  intro i hi x
  exact (disc_pass du 0 i x).add ((Disc.const gain).smul
    (disc_roll (fun z hz => stack_kick h (m z hz) (hn z hz)) dk hi x))

theorem strict_update (h : Works R) (hu : Admits τ u) :
    rack.Strict (Stack route.nodes) ‖gain‖ (update R τ u) := by
  refine rack_box.strict_of_gain ?_ gain_ok (seed_stack ⟨hu.box, hu.flat⟩) ?_
  · intro n hn dn
    exact plot_update h (fun _ _ => hu.tension) (Disc.const τ) (fun x => Disc.const (u x)) hn dn
  · intro n hn
    rw [update, add_sub_cancel_left, inv_smul_smul₀ gain_ok.ne]
    exact roll_stack (stack_kick h hu.tension hn)

/-- At a fixed point all the handoffs are exact. -/
structure Chain (R : Scene → State) (τ : 𝓡) (u : State) (n : StackData) : Prop where
  works : Works R
  start : Admits τ u
  stack : Stack route.nodes n
  zero : n 0 = u
  seam {i} (hi : i ∈ route.steps) :
    n (i + 1) = pass i (i + 1) (step R τ i (n i) 1)

theorem chain_of_fixed (h : Works R) (hu : Admits τ u) (hn : Stack route.nodes n)
    (hf : rack.same n (update R τ u n)) : Chain R τ u n := by
  have e k (hk : k ∈ route.nodes) :
      n k = seed u k + gain • roll (kick R τ n) k := rack_same hf hk
  refine ⟨h, hu, hn, ?_, ?_⟩
  · rw [e 0 routeGood.zero_node, roll_zero, smul_zero, add_zero, seed,
      pass_self routeGood.zero_node]
  · intro i hi
    refine (causal_step (stack_kick h hu.tension hn) e hi).trans ?_
    change pass _ _ (n i + gain • gain⁻¹ • (step R τ i (n i) 1 - n i)) = _
    rw [smul_inv_smul₀ gain_ok.ne, add_sub_cancel]

theorem chain_nodes (h : Works R) (hu : Admits τ u) : Chain R τ u (nodes R τ u) :=
  chain_of_fixed h hu (strict_update h hu).fp_mem (strict_update h hu).fp_eq

theorem plot_nodes (h : Works R) {τ : 𝓡 → 𝓡} {u : 𝓡 → State}
    (hu : ∀ z, ‖z‖ < 1 → Admits (τ z) (u z)) (dm : Disc τ)
    (du : ∀ x, Disc fun z => u z x) :
    rack.plot fun z => nodes R (τ z) (u z) :=
  Sig.Panel.plot_fp (fun z hz => strict_update h (hu z hz))
    fun _ => plot_update h (fun z hz => (hu z hz).tension) dm du

end Update

namespace Chain

variable (c : Chain R τ u n)
include c

omit [FarApart] [Sig.SolveTheory] in
theorem run {i} (hi : i ∈ route.steps) : Running R τ i (n i) :=
  run_node c.works c.start.tension c.stack hi

/-! ## Increment estimates at nodes -/

theorem eta_change {i} (hi : i ∈ route.steps) (x) :
    ‖vv ((n (i + 1)).get .eta) (route.fwd i x) - vv ((n i).get .eta) x‖ ≤ ‖route.q i‖⁻¹ := by
  rw [c.seam hi, vertical_eta (Route.src hi) (Route.dst hi) (le_add_of_nonneg_right zero_le_one)
    (c.run hi).final, pull_fwd hi]
  exact (c.run hi).eta_change x

omit [FarApart] [Sig.SolveTheory] in
theorem mer_step {i} (hi : i ∈ route.steps) (x) :
    n (i + 1) (route.fwd i x) .mer = step R τ i (n i) 1 x .mer := by
  rw [c.seam hi, pass_fwd hi, factor, ite_eq_right (by decide), one_mul]

theorem alpha_change {i} (hi : i ∈ route.steps) (x) :
    ‖route.B i * ((n (i + 1)).sample (i + 1)).alpha (route.fwd i x) -
      ((n i).sample i).alpha x‖ ≤ ‖route.q i‖⁻¹ ^ 2 := by
  have b : route.B i * (route.q (i + 1))⁻¹ = (route.q i)⁻¹ := by
    rw [Route.B, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (routeGood.node (Route.dst hi)).q_ne, one_mul]
  simp only [State.sample, Pi.smul_apply, State.get, smul_eq_mul]
  rw [← mul_assoc, b, ← mul_sub, norm_mul, norm_inv, sq, c.mer_step hi]
  exact mul_le_mul_of_nonneg_left ((c.run hi).mer_change x) (by positivity)

theorem evolves : tube.Evolves σ fun i => (n i).sample i where
  profile hi := profile (c.stack.mem hi).1 (c.stack.mem hi).2
  eta_ni := c.stack.ni.apply .eta
  alpha_ni :=
    ((routeGood.q_ni.inv (fun _ hi => (routeGood.node hi).q_ne)).comp NearlyInternalOn.id.fst
    (fun _ hp => hp.1)).mul (c.stack.ni.apply .mer)
  eta_change := c.eta_change
  alpha_change := c.alpha_change

/-! ## Exact marker propagation

Bootstrap a uniform sup bound for the defect by the small clock
factor, using a telescope over steps. This argument uses near
internality on nodes as well as on each piece.
-/

def Holds (R : Scene → State) (τ : 𝓡) (n : StackData) (A : ℝ) : Prop :=
  ∀ i ∈ route.steps, ∀ t ∈ times, ∀ x, ‖(step R τ i (n i) t).defect x‖ ≤ A

omit [FarApart] [Sig.SolveTheory] in
theorem carry {i j} (hi : i ∈ route.steps) (hj : j ∈ route.nodes) (x) :
    (n (i + 1)).defect (tube.pull (i + 1) j x) =
      (step R τ i (n i) 1).defect (tube.pull i j x) := by
  rw [c.seam hi]
  simp only [State.defect, pass, factor, reduceCtorEq, ite_false, one_mul,
    Setup.good.comp (Route.src hi) (Route.dst hi) hj]

theorem change_le {A} (ha : 0 ≤ A) (h : Holds R τ n A)
    {i t} (hi : i ∈ route.steps) (ht : t ∈ times) (x) :
    ‖(step R τ i (n i) t).defect x - (n i).defect x‖ ≤ maxClock * A :=
  (c.run hi).marker ha (h i hi) ht x

theorem node_le {A} (ha : 0 ≤ A) (h : Holds R τ n A)
    {j} (hj : j ∈ route.nodes) (x) :
    ‖(n j).defect x‖ ≤ maxClock * A := by
  let f i := (n i).defect (tube.pull i j x)
  have nx : NearlyInternalOn (fun i => tube.pull i j x) route.nodes :=
    Setup.good.pull_ni.comp
      ((NearlyInternalOn.id.prod (NearlyInternalOn.const j)).prod (NearlyInternalOn.const x))
      fun _ hi => ⟨⟨hi, hj⟩, trivial⟩
  have nf : NearlyInternalOn f route.nodes :=
    ni_defect (c.stack.ni.comp (NearlyInternalOn.id.prod nx) fun _ hi => ⟨hi, trivial⟩)
  have e : ‖f j - f 0‖ ≤ ‖j - 0‖ * (maxClock * A) := by
    apply norm_sub_le_of_forall_succ_le (zero_mem _) hj.1 hj.2.1
      (nf.mono (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.trans hj.2.2⟩))
    intro i hi
    have src := earlier_steps hj hi
    dsimp only [f]
    rw [c.carry src hj]
    exact c.change_le ha h src one_times _
  have z : f 0 = 0 := by
    dsimp only [f]
    rw [c.zero]
    exact c.start.full _
  have l : f j = (n j).defect x := by
    dsimp only [f]
    rw [Setup.good.self hj]
  rw [z, sub_zero, sub_zero, l] at e
  exact e.trans (mul_le_of_le_one_left (mul_nonneg maxClock_pos.le ha)
    ((norm_mono hj.2.1 hj.2.2).trans_eq routeGood.norm_N))

theorem improve {A} (ha : 0 ≤ A) (h : Holds R τ n A) :
    Holds R τ n (maxClock * A) := by
  intro i hi t ht x
  exact um_transfer (c.node_le ha h (Route.src hi) x) (c.change_le ha h hi ht x) le_rfl

theorem holds_zero : Holds R τ n 0 := by
  have z (k : ℕ) : Holds R τ n (maxClock ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact fun _ hi _ ht => norm_defect ((c.run hi).solution.mem _ ht)
    | succ k ih =>
      rw [pow_succ']
      exact c.improve (pow_nonneg maxClock_pos.le k) ih
  intro i hi t ht x
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one maxClock_pos.le
    (maxClock_lt.trans minError_lt_one)) (fun k => z k i hi t ht x)

theorem node_full {i} (hi : i ∈ route.nodes) : (n i).Full := by
  intro x
  have h := c.node_le le_rfl c.holds_zero hi x
  rwa [mul_zero, norm_le_zero_iff] at h

/-! ## Conclusion -/

theorem good [Sig.FlowTheory] : (stitch R τ n).Good R τ u where
  start := c.zero
  box hi := (c.stack.mem hi).1
  flat hi := (c.stack.mem hi).2
  last := ⟨_, c.evolves, rfl⟩
  last_full := (full_iff _ _).mp (c.node_full routeGood.N_node)
  ready hi := (c.run hi).ready
  full hi _ ht x := norm_le_zero_iff.mp (c.holds_zero _ hi _ ht x)
  deriv hi := (c.run hi).deriv
  ni := ni_piece c.works c.start.tension c.stack
  time hi := (c.run hi).time
  enter hi := (c.run hi).start
  final_flat hi := (c.run hi).final_flat (c.stack.mem (Route.src hi)).2
  seam := c.seam

end Chain

theorem stitch_plot (h : Works R) {τ : 𝓡 → 𝓡} {u : 𝓡 → State} {n : 𝓡 → StackData}
    (hc : ∀ z, ‖z‖ < 1 → Chain R (τ z) (u z) (n z))
    (dm : Disc τ) (dn : rack.plot n) :
    Trace.Plot (fun z => stitch R (τ z) (n z)) where
  last := sample_plot ((rack_plot.mp dn) _ routeGood.N_node) _
  piece hi _ ht :=
    disc_step h hi (fun z hz => (hc z hz).start.tension) dm
      (fun z hz => ((hc z hz).stack.mem (Route.src hi)).1)
      ((rack_plot.mp dn) _ (Route.src hi)) ht

theorem solves [Sig.FlowTheory] (h : Works R) :
    SolvesTrace R (fun τ u => stitch R τ (nodes R τ u)) where
  good hu := (chain_nodes h hu).good
  plot hu dm du :=
    stitch_plot h (fun z hz => chain_nodes h (hu z hz)) dm (plot_nodes h hu dm du)

end

public theorem solution [Sig.SolveTheory] [Sig.FlowTheory]
    [Scale] [Params] [FarApart] [Setup] {rhs : Scene → State} (h : Works rhs) :
    ∃ F, SolvesTrace rhs F :=
  ⟨_, solves h⟩

end HarmonicTransfer.FoldingLayer.Dyn.Solver

end

end OAI.MathematicalPhysics.NavierStokes
