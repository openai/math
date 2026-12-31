module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Flow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Packet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Unzoom

/-!
# Smoothness transfer and assembly

The final step besides wiring the estimates is transfer of
Quad-smoothness at a fixed scale. This is essentially qualitative:
we know that nearby solutions satisfy our robustness conditions,
so that in the limit we can use ordinary calculus including through
the ODE step (which has a limiting solution by confinement).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Pulse.Spatial.Seam
open SmoothBranching

/-! ## ODE limits under compact containment -/

section CompactFlow

open Filter
open scoped ContDiff Topology

open Set

/-- Transfer of confinement in an open ODE domain under local
convergence of the field there. Hypothesis is pointwise in time,
including the initial time. -/
lemma compact_flow
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ × E → E} {f₀ : ℝ × E → E}
    {K D : Set (ℝ × E)} (hc : IsCompact K) (ho : IsOpen D) (hk : K ⊆ D)
    (hf : ∀ q ∈ D, TendsCAt 1 l f f₀ q)
    {s t : ℝ} {x : ι → E} {x₀ : E} (hx : Tendsto x l (𝓝 x₀))
    (h : ∀ u ∈ uIcc s t, ∀ᶠ i in l, (u, (odeC (f i)).flow s (x i) u) ∈ K) :
    (odeC f₀).Lives s x₀ t ∧ ∀ u ∈ uIcc s t, (u, (odeC f₀).flow s x₀ u) ∈ K := by
  let F := ode D f₀
  have hg : F.Good := ode_good_of_contDiffOn ho
    (fun q hq => (hf q hq).contDiffAt.contDiffWithinAt)
  have h0 : (s, x₀) ∈ D := by
    apply hk
    apply hc.isClosed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hx)
    simpa only [Evolution.flow_self] using h s left_mem_uIcc
  have hstay (u) (hu : u ∈ uIcc s t) (hl : F.Lives s x₀ u) :
      (u, F.flow s x₀ u) ∈ K := by
    have hd (v) (hv : v ∈ uIcc s u) : TendsCAt 1 l f f₀ (v, F.flow s x₀ v) :=
      hf _ (hg.finish (hg.uIcc_life hl hv))
    have hm := hg.tendsCAt_flowMap (D' := fun i => {q | ContDiffAt ℝ 1 (f i) q})
      hl (.of_forall fun i => odeC_good (f i)) le_rfl
      (by simp) (fun v hv => (hd v hv).eventually_contDiffAt le_rfl (by simp)) hd
    have hz := hm.1.tendsto_apply
      (tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds tendsto_const_nhds))
    exact hc.isClosed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hz) (h u hu)
  have hsub : uIcc s t ⊆ F.life s x₀ :=
    hg.subset_life_of_isCompact_graph isPreconnected_uIcc left_mem_uIcc h0 hc hk hstay
  have ht : F.Lives s x₀ t := hsub right_mem_uIcc
  have hs : (odeC f₀).Sol (F.flow s x₀) (uIcc s t) := by
    intro u hu
    have r := hg.sol_segment ht u hu
    exact ⟨(hf _ r.1).contDiffAt, r.2⟩
  refine ⟨⟨_, hs, F.flow_self ..⟩, ?_⟩
  intro u hu
  have e := (odeC_good _).eq_of_sol isPreconnected_uIcc hs left_mem_uIcc hu
  rw [F.flow_self] at e
  rw [e]
  exact hstay u hu (hsub hu)

end CompactFlow

/-! ## Sensitivity of the shot

Smoothness in the sense of paired secants (Quad) transfers
from the inputs to the outputs. Unlike in the global decay
estimates, we work locally at finite points. In particular
the compact-containment margins ensure success of a *standard*
limiting shot, so one application of Quad stability for ODE
flow is enough.
-/

section Sensitivity

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt
open AP.Bundle

open SmoothBranching.Ultra Set

structure Forecast (A : ℝ) (a : V 3) (θ : Quad) (k : ℕ) (s : Hy (Four → Raw)) (s₀ : Raw) :
    Prop where
  ready : Ev (∀ i, Ready A a (s i))
  smooth {q} : Port A q → θ.SmoothAt (k + 8) s s₀ q.ap

lemma port_open (A) : IsOpen (port A) :=
  isOpen_iff_mem_nhds.mpr fun _ => Port.eventually_here

namespace Forecast
open scoped AP.Reg

variable {A : ℝ} {a : V 3} {θ : Quad} {k : ℕ} {s : Hy (Four → Raw)} {s₀ : Raw}
  {p q : Pt}

section
variable {E F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

private lemma withBase
    {g : Hy (Four → E → F)} {g₀ : E → F} {x : E} (hg : θ.SmoothAt k g g₀ x)
    (M : E × F → K)
    (h : ContDiffAt ℝ ∞ M (x, g₀ x)) :
    θ.SmoothAt k (fun i y => M (y, g i y)) (fun y => M (y, g₀ y)) x := by
  have ht : θ.SmoothAt k (fun _ => id) id x := .fixed contDiffAt_id
  exact (ht.prodMk hg).post h (by exact_mod_cast (show (k : ℕ∞) + 1 ≤ ⊤ from le_top))
end

variable (h : Forecast A a θ k s s₀)

include h

lemma some_ready : ∃ z, Ready A a z := by
  obtain ⟨i, hi⟩ := h.ready.exists_point
  exact ⟨_, hi (false, false)⟩

lemma lit (hp : Runway A p) : Lit p :=
  ((h.some_ready.choose_spec).hit hp).lit

lemma ref_in (hp : Runway A p) (hx : p.x = 1) : Port A (reference a p) := by
  apply hp.harbor_in
  obtain ⟨z, hz⟩ := h.some_ready
  rw [← landing_initial a z hx]
  exact (hz.hit hp).harbor

lemma smooth_cyl (hq : Port A q) :
    θ.SmoothAt (k + 8) (fun i => cyl (s i)) (cyl s₀) q := by
  have hx := (h.smooth hq).pre (contDiffAt_ap q)
  refine withBase hx (fun z => z.2.zoom (Real.exp z.1.t)) ?_
  ap_reg
  exact Real.exp_ne_zero _

lemma smooth_code (hq : Port A q) :
    θ.SmoothAt (k + 8) (fun i => coded (s i)) (coded s₀) q := by
  refine withBase (h.smooth_cyl hq) (fun z => code z.1.x z.1.q z.2) ?_
  ap_reg
  exact hq.valid

lemma smooth_back (hq : Port A q) :
    θ.SmoothAt (k + 8) (fun i => backdrop (s i)) (backdrop s₀) q :=
  withBase (h.smooth_cyl hq) (fun z => z.2.conn) (by ap_reg)

lemma limit_det (hq : Port A q) :
    det q.x (backdrop s₀ q) ≠ 0 := by
  have hx := withBase (h.smooth_back hq) (fun z => det z.1.x z.2) (by ap_reg)
  have hge : (1 / 2 : ℝ) ≤ det q.x (backdrop s₀ q) :=
    (hx.near (false, false)).closed isClosed_Ici
      (h.ready.mono fun hh => (hh (false, false)).past_det hq)
  exact (lt_of_lt_of_le (by norm_num) hge).ne'

lemma smooth_pad (hp : Runway A p) (hx : p.x = 1) :
    θ.SmoothAt (k + 8) (fun i => pad a (s i)) (pad a s₀) p := by
  have hl := h.lit hp
  have hq := h.ref_in hp hx
  have hv := hq.valid
  have hd := h.limit_det hq
  have hg := (h.smooth_back hq).pre (g := reference a) (by ap_reg; exact hl)
  have hb : θ.SmoothAt (k + 8) (fun i => padBoost a (s i))
      (padBoost a s₀) p := by
    refine withBase hg (fun z => boost (red z.1) (reference a z.1).x z.2) ?_
    ap_reg
    · exact hl
    · exact ⟨hl.red_pos.ne', hv.x, hd⟩
  have hboost : (1 / 4 : ℝ) ≤ padBoost a s₀ p :=
    (hb.near (false, false)).closed isClosed_Ici
      (h.ready.mono fun hh => ((hh (false, false)).hit hp).boost hx)
  refine withBase hg (fun z =>
    (z.1, reference a z.1, initialG (red z.1) (reference a z.1).x z.2)) ?_
  ap_reg
  · exact hl
  · exact ⟨lt_of_lt_of_le (by norm_num) hboost, hl.red_pos.ne', hv.x, hd⟩

lemma smooth_launch (hp : Runway A p) :
    θ.SmoothAt (k + 8) (fun i => launch a (s i)) (launch a s₀) p :=
  (h.smooth_pad (hp.atX_here left_mem_uIcc) rfl).pre (g := fun y => atX y 1) (by ap_reg)

private def D (A : ℝ) : Set (ℝ × Vehicle) :=
  univ ×ˢ runway A ×ˢ port A ×ˢ univ

omit h in
private lemma open_D (A) : IsOpen (D A) :=
  isOpen_univ.prod ((runway_strip A).isOpen.prod ((port_open A).prod isOpen_univ))

private lemma smooth_push {v} (hv : v ∈ D A) :
    θ.SmoothAt (k + 8) (fun i => push a (s i)) (push a s₀) v := by
  have hl := h.lit hv.2.1
  have hq : Port A v.2.2.1 := hv.2.2.1
  have hg := (h.smooth_back hq).pre
    (g := fun z : ℝ × Vehicle => z.2.2.1) (w := v) (by ap_reg)
  refine withBase hg (fun z =>
    let p := z.1.2.1
    let q := z.1.2.2.1
    (dw, velocity (ratio p q) q.x q.q z.2 z.1.2.2.2 (phaseAt a p) 0 (radialN p.x))) ?_
  ap_reg
  · exact ⟨hl.red_pos.ne', hl.q⟩
  · exact hl.x.ne'
  · exact ⟨ratio_ne _ _, hq.valid, h.limit_det hq⟩

private def box (p : Pt) : Set (ℝ × Vehicle) :=
  let I := uIcc 1 p.x
  I ×ˢ (atX p '' I) ×ˢ harbor p ×ˢ Metric.closedBall 0 4

omit h in
private lemma compact_box (p) : IsCompact (box p) := by
  have hc : Continuous (atX p) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  exact isCompact_uIcc.prod ((isCompact_uIcc.image hc).prod
    ((compact_harbor p).prod (isCompact_closedBall ..)))

omit h in
private lemma box_subset (hp : Runway A p) : box p ⊆ D A := by
  rintro ⟨t, u, q, g⟩ ⟨_, ⟨x, hx, rfl⟩, hq, _⟩
  exact ⟨trivial, hp.atX_here hx, hp.harbor_in hq, trivial⟩

omit h in
private lemma confinement (hp : Runway A p) {r} (hr : Ready A a r)
    {x} (hx : x ∈ uIcc 1 p.x) :
    (x, (odeC (push a r)).flow 1 (launch a r p) x) ∈ box p := by
  have hi := hr.hit (hp.atX_here hx)
  rw [← flight_atX]
  refine ⟨hx, ⟨x, hx, (flight_fst hi.lives).symm⟩, hi.harbor, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hi.norm

attribute [local irreducible] push launch

private lemma standard (hp : Runway A p) :
    (odeC (push a s₀)).Lives 1 ((launch a s₀) p) p.x ∧
    ∀ x ∈ uIcc 1 p.x,
      (x, (odeC (push a s₀)).flow 1 ((launch a s₀) p) x) ∈ box p := by
  have hk : (1 : ℕ∞ω) ≤ ((k + 8 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 1 ≤ k + 8 by omega)
  refine compact_flow (compact_box p) (open_D A) (box_subset hp)
    (fun v hv => ((h.smooth_push hv).base (false, false)).of_le hk)
    ((h.smooth_launch hp).near (false, false)).tendsto ?_
  intro x hx
  exact h.ready.mono (fun hh => confinement hp (hh (false, false)) hx)

lemma landing_in (hp : Runway A p) :
    Port A (landing a s₀ p) := by
  rw [landing, flight]
  exact (box_subset hp ((h.standard hp).2 _ right_mem_uIcc)).2.2.1

lemma smooth_flight (hp : Runway A p) :
    θ.SmoothAt (k + 6) (fun i => flight a (s i)) (flight a s₀) p := by
  obtain ⟨hl, hc⟩ := h.standard hp
  have hm := Quad.smoothAt_flowMap (k := k + 7) hl
    (fun x hx => h.smooth_push (box_subset hp (hc x hx)))
  have hz := withBase (h.smooth_launch hp) (fun z => ((1 : ℝ), z.2, z.1.x)) (by ap_reg)
  unfold flight
  exact (hz.of_le (show k + 6 ≤ k + 8 by omega)).andThen hm le_rfl

lemma smooth_landing (hp : Runway A p) :
    θ.SmoothAt (k + 6) (fun i => landing a (s i)) (landing a s₀) p :=
  withBase (h.smooth_flight hp) (fun z => z.2.2.1) (by ap_reg)

lemma smooth_gauge (hp : Runway A p) :
    θ.SmoothAt (k + 6) (fun i => gauge a (s i)) (gauge a s₀) p :=
  withBase (h.smooth_flight hp) (fun z => z.2.2.2) (by ap_reg)

lemma smooth_crossed (hp : Runway A p) :
    θ.SmoothAt k (fun i => crossed a (s i)) (crossed a s₀) p := by
  have hf := h.smooth_landing hp
  have hg := h.smooth_gauge hp
  have hx := h.smooth_code (h.landing_in hp)
  have hk : k ≤ k + 6 := by omega
  have hkk : k + 1 ≤ k + 6 := by omega
  have hu := ((hf.prodMk hg).of_le hk).prodMk
    ((hf.fderiv_right hkk).prodMk (hg.fderiv_right hkk))
  have hw := (hf.of_le hk).andThen hx (by omega)
  refine withBase (hu.prodMk hw) (fun z =>
    let q := z.2.1.1.1
    let g := z.2.1.1.2
    let r := ratio z.1 q
    let w := z.2.2
    (carry r g z.2.1.2.1 z.2.1.2.2 w.1, r⁻¹ ^ 2 • actW g w.2)) ?_
  ap_reg
  exact ratio_ne _ _

lemma smooth_collar (hp : Runway A p) :
    θ.SmoothAt k (fun i => recipe.collar a (s i)) (recipe.collar a s₀) p.ap := by
  have hq : Runway A (fromAP p.ap) := by simpa using hp
  have hz := withBase (h.smooth_crossed hq)
    (fun z => (uncode z.1.x z.1.q z.2).zoom (mass z.1))
    (by
      ap_reg
      · exact hq.port_here.valid
      · exact mass_ne _)
  exact hz.pre (contDiffAt_fromAP p.ap_v_pos)

end Forecast

lemma recipe_smooth
    {A : ℝ} {a : V 3} {θ : Quad} {k : ℕ} {s : Hy (Four → Raw)} {s₀ : Raw}
    (h : Ev (∀ i, Ready A a (s i)))
    (hs : ∀ p : Pt, A < Real.exp p.t → p.x ∈ Set.Ioo (0 : ℝ) (7 / 5) → p.q ≠ 0 →
      θ.SmoothAt (k + 8) s s₀ p.ap)
    (p) (hp : Wing.future.band A p) :
    θ.SmoothAt k (fun i => recipe.collar a (s i)) (recipe.collar a s₀) p.ap ∧
    θ.SmoothAt k (fun i => recipe.transition a (s i)) (recipe.transition a s₀) p := by
  have f : Forecast A a θ k s s₀ :=
    ⟨h, fun hq => hs _ hq.t ⟨hq.x_pos, hq.x.2.trans (by norm_num)⟩ hq.q⟩
  have hu := runway_of_band hp
  exact ⟨f.smooth_collar hu, (f.smooth_landing hu).of_le (by omega)⟩

end Sensitivity

/-! ## Assembly: spatial seam -/

section Assembly

open SmoothBranching.Ultra Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ} {k : ℕ}
  {s : Hy (Bool → Raw)} {H K : Hy (Bool → Crit)}
  {p : Hy Pt} {x : ℝ} {u : AP.Q}

private theorem sq_toll (p) : toll p ^ 2 = σ p.t ^ 30 := by
  rw [toll, ← pow_mul]

private theorem price (hp : Far p x u) (e : ℝ) :
    α * (σ p.t ^ 30 * p.x ^ e) ≲ α * toll p ^ 2 := by
  have hc : ContinuousAt (fun z : ℝ => z ^ e) x :=
    continuousAt_id.rpow continuousAt_const (.inl hp.xv.1.ne')
  have he := AuxJet.near_real (hp.nx.map_nhds hc)
  simpa only [sq_toll, mul_one] using
    (Bound.refl α).mul ((Bound.refl (σ p.t ^ 30)).mul he)

private theorem gather (r : Regime A a d α)
    (w : Ev (∀ i, Works (Wing.past.domain A) (s i)))
    (pr : Ev (∀ i, (H i).Good ∧ (K i).Good ∧ Crit.Flip (H i) (K i)))
    (hc : Estimate.O α (critCost d (k + 20) H))
    (hi : Estimate.O α (interiorCost .past (Wing.past.domain A) a d (k + 20) H s)) :
    Packet A a d α k s H K where
  toRegime := r
  past := w
  profiles := pr
  critReg h :=
    ((critCost_iff.mp hc) _ (h.mono And.left) (h.mono And.right)).of_le (by omega)
  errorsReg {p} h := by
    have hr := h.mono fun h => h.2
    obtain ⟨_, _, hp⟩ := port_far r.large (h.mono fun h => h.1) hr
    obtain ⟨c, v⟩ := interiorCost_iff.mp hi p (h.mono fun h => h.1.domain) hr
      (h.mono fun h => h.1.x_pos)
    have hx := hp.xv.1.ne'
    exact ⟨(c.of_le (by omega)).unzoom_pt hp.nx hx,
      ((v.mono (price hp _)).of_le (by omega)).unzoom_pt hp.nx hx⟩

private theorem shaft (P : Packet A a d α k s H K)
    (hc : Estimate.O α (critCost d k K)) :
    Estimate.O α (seedCost .future A (-a) d k (fun i => recipe.seed a (s i) (K i))) := by
  refine seedCost_iff.mpr ⟨hc, ?_, fun _ he => by cases he⟩
  intro p hb hr hx
  change Ev (p.x = 1) at hx
  have r : Ev (Runway A p) := by
    filter_upwards [hb, hx] with _ hb hx
    refine runway_of_band ⟨hb, ?_⟩
    change 0.95 ≤ p.x
    rw [hx]; norm_num
  obtain ⟨_, _, h⟩ := runway_far P.large r hr
  have g := P.curvature h r hx
  simp only [sq_toll] at g
  exact ⟨(P.connection h r).comp_right (r := p.freeze) Packet.freeze_center.jet, g⟩

private theorem passage (P : Packet A a d α k s H K) :
    Estimate.O α (seamCost A a d k (fun i => recipe.transition a (s i))) := by
  simp only [seamCost, Estimate.o_all, Estimate.o_jet]
  intro p hp
  have r := hp.mono fun hp => runway_of_band hp.1
  obtain ⟨_, _, h⟩ := runway_far P.large r (hp.mono fun hp => hp.2)
  exact (P.path h r).err.of_le (Nat.le_succ k)

end Assembly

end Pulse.Spatial.Seam
end

public section

namespace Pulse.Spatial.Seam

theorem hasSeamTheory [AP.PhysicalAPI] : Nonempty SeamTheory := by
  refine ⟨{ recipe := recipe, robust := Ready, estimate := ?_, smooth := recipe_smooth }⟩
  intro _ _ _ _ r _ _ _ _ w pr hc hc' hi
  have P := gather r w pr hc hi
  refine ⟨?_, ?_, shaft P hc', passage P, P.ready⟩
  · filter_upwards [P.ready, pr] with _ ready g
    exact fun i => (ready i).ok (g i).2.1
  · filter_upwards [P.ready] with _ ready
    exact fun i _ he _ hp => (ready i).seam he hp

@[expose, instance_reducible]
noncomputable def provider [AP.PhysicalAPI] : SeamTheory :=
  Classical.choice hasSeamTheory

end Pulse.Spatial.Seam

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Spatial.Seam.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
