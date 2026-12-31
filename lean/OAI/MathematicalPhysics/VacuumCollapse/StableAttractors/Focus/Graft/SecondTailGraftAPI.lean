module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft.SecondTailGraft
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TangencyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import Mathlib.Analysis.Calculus.LineDeriv.Basic

-- internal

/-!
# Extending a finished plot: results

See `Graft`.
We give explicit formulas for extended primals (pinning case) and tangents:
`finish` and `response`. In the probing case the primal is instead the
original base. In either case:

* `response_same` checks agreement with the lab variation on-domain.
* `linG_response` gives the aligned variation globally, with no `p.g`
  regularity requirement off-domain in the probing case (chart static).
* `Driver.tangent`: apply tangency for cusp, defect and velocity variation;
  hence the desired linearized equations, and the global variation of
  the cusp-subtracted aligned tail is precisely the CK repair we used.
* `pin_driver`: the CK extension of the primal meets these requirements.

These qualitative arguments only require certain ordinary regularity
properties (derived later from the estimates).

Quantitatively, we run symbol calculus at any scale `L` rising faster than
all powers of `K`, giving global bounds for the formulas at unit cost.
Hence moderateness by saturation. For the dust (acceleration errors)
we work at `K` through CK extension first; by saturation, this leaves
some decay to spend even at some faster `L`. See `Test.dust_bounds`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft

set_option autoImplicit false

noncomputable section

open Tail Aug ER

variable {c : Source.Config}

/-- Deterministic construction for pin, depending only on the primal plot value. -/
public def finish (j : Job c) (q : Play c) : Play c := /-impl-/
  { q with
    path := ((repair j.D q.tail + q.cusp) ∘ q.psi, q.slots)
    feed := (q.rates, q.profile, extend j.D.wedge (acc q) ∘ q.psi) }

section
open scoped Dominance Price Sat.Tactic Source.Config
open Set Filter Topology
open scoped Accelerate

-- begin internal

/-!
## Formula for the variation

We extend the tail in aligned coordinates, as well as the tiny error `e`.
In lab coordinates we must account for the motion of the chart.
-/

def effect (q : ℝ → Play c) (f : TenF) := dot (fun y => f ∘ (q y).phi)

def signal (j : Job c) (q : ℝ → Play c) :=
  repair j.D (dot (fun y => (q y).tail)) + dot (fun y => (q y).cusp)

def response (j : Job c) (q : ℝ → Play c) (p : Play c) : Run c ℝ :=
  ((signal j q - effect q p.g) ∘ (q 0).psi, (Play.dot q).slots)

def error (j : Job c) (q : ℝ → Play c) (p : Play c) (e : TenF) :=
  (extend j.D.wedge e - effect q p.force) ∘ (q 0).psi

-- end internal

variable [c.Ready] {j : Job c} {K L : Scale}

-- begin internal

/-! ## Regularity levels -/

abbrev floorReg (c : Source.Config) := 99 * c.r / 100

local macro &"rank " c:term:max : tactic =>
  `(tactic| budget $c [] [cuspLow, floorReg])

lemma reserve : ((c.r + 20000 : ℕ) : ℝ) + 1 ≤ Tail.order c - 1 := by
  have : 30000000 ≤ c.α * c.D := by
    rw [Source.Config.α, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    rank c
  unfold Tail.order
  push_cast
  price only [this]

/-! ## Differentiating in the plot parameter -/

section

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ × E → F} {x : E}

lemma chain {g : ℝ → E} (hg : DifferentiableAt ℝ g 0)
    (hf : DifferentiableAt ℝ f (0, g 0)) :
    deriv (fun y => f (y, g y)) 0 =
      deriv (fun y => f (y, g 0)) 0 + deriv (fun y => f (0, g y)) 0 := by
  let d (z : ℝ × ℝ) := f (z.1, g z.2)
  have hd : DifferentiableAt ℝ d (0, 0) :=
    hf.comp (f := fun z : ℝ × ℝ => (z.1, g z.2)) (0, 0)
      (differentiableAt_fst.prodMk (hg.comp (f := Prod.snd) (0, 0) differentiableAt_snd))
  have i := hasDerivAt_id' (0 : ℝ)
  have e := (hd.hasFDerivAt.comp_hasDerivAt (f := fun y => (y, y)) _ (i.prodMk i)).deriv
  exact e.trans (fderiv_split hd _ _)

lemma dot_germ [Axes E ι] (hf : CAt 1 f (0, x)) :
    (fun x => deriv (fun y => f (y, x)) 0) =ᶠ[𝓝 x] fun x => pd (.inl ()) f (0, x) := by
  refine ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hf.ev (by simp))).mono fun z hz => ?_
  exact (pd_inl _ hz.diff1).symm

variable {G : Gauge} {k l : ℕ∞} {s : ℋ ℝ}
  {f : ℋ (ℝ × E → F)} {x : ℋ E}

lemma slice_uc (h : UCAt ⊤ f (0, x)) : UCAt ⊤ (fun y => f (0, y)) x := by
  intro n hn
  evt [h n hn] with h
  exact h.right

variable [Axes E ι]
include ι

lemma dot_uc (h : UCAt ⊤ f (0, x)) :
    UCAt ⊤ (fun x => deriv (fun y => f (y, x)) 0) x := by
  apply (slice_uc (h.pd (.inl ()) le_top)).congr
  evt [h 1 le_top] with h
  exact dot_germ (by simpa using h)

lemma dot_sym (h : G.Sym k f (0, x) 1 s (Mask.limit 1).left) (hl : l + 1 ≤ k) :
    G.Sym l (fun x => deriv (fun y => f (y, x)) 0) x 1 s := by
  have h' := h.pd_mask (m' := (Mask.limit 0).left) (.inl ()) hl (by
    intro w hw
    rw [Mask.mem_via, Mask.mem_limit] at hw ⊢
    simpa using hw)
  simp only [Pi.one_apply, mul_one] at h'
  apply (Petal.slice h').congr
  evt [h.uc 1 (by simpa using LE.le.trans (le_add_self) hl)] with h
  exact dot_germ (by simpa using h)

end

/-! ## Exact response identities -/

section

variable {q : ℝ → Play c} {msg : Source.Profile} {W : Play c → TenF}
  {e : TenF} {p : Play c}

/-- Common finite, qualitative regularity conditions on the plot. -/
structure Braided (q : ℝ → Play c) : Prop where
  slots (t : ℝ) : CAt (6 * c.W : ℕ) (fun z => (q z.1).slots z.2) (0, t)
  cusp (x : X 4) : CAt 1 (fun z => (q z.1).cusp z.2) (0, x)
  phi (x : X 4) : CAt 1 (fun z => (q z.1).phi z.2) (0, x)

section
omit [c.Ready]
variable (h : Exact j q msg W e) (hc : Copy (q 0) p)

include h in
lemma Exact.D : (q 0).D = j.D.wedge := by rw [h.stage]; rfl

include hc

lemma Copy.pose : p.pose = (q 0).pose := by unfold Play.pose; rw [hc.slots]
lemma Copy.phi : p.phi = (q 0).phi := by unfold Play.phi; rw [hc.pose]
lemma Copy.psi : p.psi = (q 0).psi := by unfold Play.psi; rw [hc.pose]

lemma Copy.same : p.Same univ p.path (q 0).path := by
  refine ⟨fun t _ => congrFun hc.slots t, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change p.G x = (q 0).g (p.phi x)
  rw [hc.phi]
  exact hc.metric (show x ∈ (q 0).D by rw [← hc.stage]; exact hx.1)

lemma Copy.cusp (hv : p.Valid) : p.cusp = (q 0).cusp := by
  funext x
  have hp (t : ℝ) : p.g (p.ray t) = (q 0).g ((q 0).ray t) :=
    hc.metric (by rw [← hc.stage]; exact hv.ray _)
  unfold Play.cusp
  rw [hp, hc.slots, hc.rates, hc.stage, hc.profile]

include h in
lemma Copy.settings : p.Settings := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc.stage]; exact h.settings.periodic
  · rw [hc.stage]; exact h.settings.base
  · rw [hc.stage]; exact h.settings.scale
  · rw [hc.stage]; exact h.settings.noScale
  · have hi : p.inside = (q 0).inside := by
      unfold Play.inside Play.lab Play.ray
      rw [hc.stage, hc.phi]
    rw [hi, hc.stage]
    exact h.settings.channels

end

lemma Exact.aligned (h : Exact j q msg W e) (hb : Braided q)
    {x : X 4} (hx : x ∈ j.D.wedge) :
    CAt 1 (fun z => (q z.1).G z.2) (0, x) :=
  ((h.field _ hx).lower (by rank c)).chain (f := fun z : ℝ × X 4 => (z.1, (q z.1).phi z.2))
    (x := (0, x)) (contDiffAt_fst.prodMk (hb.phi x))

lemma wedge_eq (hg : Ground j) {x : X 4} (hx : x ∈ j.D.wedge)
    {u v : TenF} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (h : ∀ y ∈ interior j.D.wedge, y ∈ j.D.punct → u y = v y) :
    u x = v x := by
  have hx' : x ∈ closure (interior j.D.wedge) := by
    have ge : LipDomain j.D.wedge := (Petal.host hg).stage.lip
    rw [ge.closure_interior]
    exact subset_closure hx
  exact tendsto_nhds_unique_of_frequently_eq hu hv
    ((mem_closure_iff_frequently.mp hx').mono fun y hy =>
      h y hy (hg.deck.sound.interior_punct_wedge hy))

omit [c.Ready] in
lemma response_aligned (h : Exact j q msg W e) (hc : Copy (q 0) p) (x : X 4) :
    (response j q p).g (p.phi x) = signal j q x - effect q p.g x := by
  rw [hc.phi]
  have hp : (q 0).psi ((q 0).phi x) = x := Source.unchart_chart (h.pose _)
  simp [response, Run.g, hp]

/-- On-domain this really is the derivative of the lab metric, computed in laboratory
coordinates. Enough to check on interior (by continuity), where:

* `signal` is the aligned derivative (CK doesn't change tails there);
* the effect (`deriv` due to motion of the chart) is the same for any copy.

So we have subtracted precisely the needed effect: chain rule. -/
lemma response_same (hg : Ground j) (h : Exact j q msg W e) (hb : Braided q)
    (hc : Copy (q 0) p) (hs : p.Solves)
    (hr : p.Reg univ c.W (response j q p)) :
    p.Same univ (response j q p) (Play.dot q) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : x ∈ j.D.wedge := by rw [← h.D, ← hc.stage]; exact hx.1
  have hp := (hs.charts.phi_reg x).continuousAt
  change ((response j q p).g ∘ p.phi) x = ((Play.dot q).g ∘ p.phi) x
  apply wedge_eq hg hw
  · exact (hr.g _ ⟨x, hx, rfl⟩).continuousAt.comp hp
  · refine ContinuousAt.comp ?_ hp
    rw [hc.phi]
    exact ((h.field _ hw).pd_fst () (l := 0) (by rank c)).right.continuousAt
  · intro y hy hz
    simp only [Function.comp_apply, response_aligned h hc]
    have hy' := interior_subset hy
    have hd := (h.aligned hb hy').left.diff1
    have hsig : signal j q y = deriv (fun r => (q r).G y) 0 := by
      rw [signal, Pi.add_apply, repair_eqOn hg.deck.nest.sturdy.choose_spec _ ⟨hy', hz⟩]
      simp only [dot, Play.tail, Pi.sub_apply]
      rw [deriv_fun_sub hd (hb.cusp y).left.diff1, sub_add_cancel]
    have hdp := (hb.phi y).left.diff1
    have he : effect q p.g y = deriv (fun r => (q 0).g ((q r).phi y)) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      have ht := (hs.charts.psi_reg _).continuousAt.tendsto.comp hdp.continuousAt
      dsimp only at ht
      rw [← hc.phi, hs.charts.psi_phi] at ht
      filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hy)] with r hr
      apply hc.same.g
      exact ⟨p.psi ((q r).phi y), ⟨by rw [hc.stage, h.D]; exact hr, trivial⟩, hs.charts.phi_psi _⟩
    rw [he, hc.phi, hsig, sub_eq_iff_eq_add]
    exact chain hdp ((h.field _ hy').diff (by rank c))

lemma shift_deriv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℝ → E} {f g : E → F} (hz : DifferentiableAt ℝ z 0)
    (hg : DifferentiableAt ℝ g (z 0))
    (hf : DifferentiableAt ℝ f (z 0) ∨ ∀ y, z y = z 0) :
    let v := fun y : ℝ => z 0 + y • deriv z 0
    deriv (fun y => f (v y) + y • g (v y)) 0 = g (z 0) + deriv (fun y => f (z y)) 0 := by
  intro v
  have hfv : HasLineDerivAt ℝ f (deriv (fun y => f (z y)) 0) (z 0) (deriv z 0) := by
    rcases hf with hf | hs
    · rw [show deriv (fun y => f (z y)) 0 = _ from
        (hf.hasFDerivAt.comp_hasDerivAt _ hz.hasDerivAt).deriv]
      exact hf.hasFDerivAt.hasLineDerivAt _
    · rw [show z = fun _ => z 0 from funext hs]
      simpa only [deriv_const] using (hasLineDerivAt_zero (𝕜 := ℝ) (f := f) (x := z 0))
  have hgv := hg.hasFDerivAt.hasLineDerivAt (deriv z 0)
  have := (HasDerivAt.fun_add hfv ((hasDerivAt_id' (0 : ℝ)).fun_smul hgv)).deriv
  rw [add_comm (g (z 0))]
  simpa only [zero_smul, add_zero, zero_add, one_smul] using this

/-- `signal` is the formal variation of the aligned metric (`linG`). In this
formal variation the slot and metric move on straight lines, not via a curved
plot. This too gives change due to response plus effect by `shift_deriv` applied to
metric-as-function-of-slot (`γ`: lab point for given slot). -/
lemma linG_response (h : Exact j q msg W e) (hb : Braided q) (hc : Copy (q 0) p)
    (hd : Differentiable ℝ (response j q p).g)
    (hm : Differentiable ℝ p.g ∨ ∀ y, (q y).slots = (q 0).slots) (x : X 4) :
    p.linG (response j q p) x = signal j q x := by
  let γ (s : Source.Slots c) := X.cons (x 0) (s.pose.fwd (X.tail x))
  have hz := (hb.slots (x 0)).left.diff (by rank c)
  have hγ : DifferentiableAt ℝ γ ((q 0).slots (x 0)) := by
    refine (X.differentiable_cons _).comp _
      (differentiableAt_const _ |>.prodMk ?_)
    exact ((h.pose _).smooth_fwd (X.tail x)).diff le_top |>.comp
      (f := fun s : Source.Slots c => (s.pose, X.tail x)) _
      (differentiableAt_id.fst.fst.prodMk (differentiableAt_const _))
  have h' := shift_deriv (f := p.g ∘ γ) hz ((hd _).comp _ hγ)
    (hm.imp (fun hm => (hm _).comp _ hγ) (fun hm y => congrFun (hm y) (x 0)))
  let γ' (s : Source.Slots c) (y : ℝ) := γ (s + y • (response j q p).slots (x 0))
  change deriv (fun y => p.g (γ' (p.slots (x 0)) y) +
    y • (response j q p).g (γ' (p.slots (x 0)) y)) 0 = _
  rw [hc.slots]
  refine h'.trans ?_
  change (response j q p).g ((q 0).phi x) + effect q p.g x = signal j q x
  rw [← hc.phi, response_aligned h hc, sub_add_cancel]

/-- The exact primal, about which we'll linearize (`Driver.tangent`). -/
structure Driver (q : ℝ → Play c) (p : Play c) : Prop where
  copy : Copy (q 0) p
  feed : p.feed.Good c
  solves : p.Solves
  either : Differentiable ℝ p.g ∨ ∀ y, (q y).slots = (q 0).slots

lemma Driver.tangent (hd : Driver q p) (hg : Ground j) (h : Exact j q msg W e)
    (hb : Braided q)
    (hr : COn c.W (response j q p).g univ)
    (hs : COn c.W (response j q p).slots univ) :
    p.Lin univ (0, msg, W p + error j q p e) (response j q p) ∧
    ∀ f, p.linTail (0, msg, f) (response j q p) =
      repair j.D (dot (fun y => (q y).tail)) := by
  have hc := hd.copy
  have hv : p.Valid := by rw [hc.stage, h.stage]; exact (Petal.host hg).stage
  have hx : p.Reg univ c.W (response j q p) := ⟨hs, fun x _ => hr x trivial⟩
  -- Freeze feed force at primal. Tangency computes defect variation.
  let Q (y : ℝ) : Play c :=
    { q y with feed := ((q y).rates, (q y).profile, p.force) }
  have feed (y) : (Q y).feed = p.feed + y • (0, msg, (0 : TenF)) := by
    change (_, _, _) = (p.rates + y • 0, p.profile + y • msg, p.force + y • 0)
    rw [hc.rates, h.rates, h.rates, h.profile y, hc.profile,
      smul_zero, smul_zero, add_zero, add_zero]
  obtain ⟨slot, defo, cusp⟩ := Play.test_univ hv (Copy.settings h hc)
    hd.feed hd.solves.sol hd.solves.periodic (u := (0, msg, 0))
    ⟨h.message.1, _, CBd.zero⟩ (q := Q)
    (.of_forall fun y => (h.stage y).trans (hc.stage.trans (h.stage 0)).symm)
    (.of_forall feed) hc.same hb.slots (by
      rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
      rw [hc.stage, h.D] at hx
      rw [hc.phi]
      exact (h.field _ hx).lower (by rank c)) h.velocity hx
    (response_same hg h hb hc hd.solves hx)
  refine ⟨⟨hx, ?_, fun t _ => slot t⟩, ?_⟩
  · -- Check linearized acceleration against proposed feed force.
    -- Defect variation = linearized acceleration by tangency (`defo`).
    -- Alternatively compute from `wave`, subtracting the effect on the primal feed.
    rintro _ ⟨x, hx', rfl⟩
    have hw : x ∈ j.D.wedge := by rw [← h.D, ← hc.stage]; exact hx'.1
    have hreg : p.Reg univ (6 * c.W) p.path :=
      ⟨hd.solves.reg.slots.lower (by rank c), hd.solves.reg.g.lower (by rank c)⟩
    have he := h.wave p hc hreg x hw
    obtain ⟨_, hf⟩ := hd.feed.force
    have he' : HasDerivAt (fun y => p.force ((q y).phi x)) (effect q p.force x) 0 :=
      ((hf.cAt _).diff (by rank c) |>.comp _ (hb.phi x).left.diff1).hasDerivAt
    have he := (defo x hx').unique (he.sub he')
    change p.law.linF p.g (response j q p).g (p.phi x) - 0 = _ at he
    rw [sub_zero] at he
    change p.law.linF p.g (response j q p).g (p.phi x) =
      W p (p.phi x) + error j q p e (p.phi x)
    rw [he, error, Function.comp_apply, ← hc.psi, hd.solves.charts.psi_phi, Pi.sub_apply,
      (wedge_repairable hg.deck.nest.sturdy.choose_spec).eqOn _ hw, add_sub_assoc]
  · -- Check tail variation (independent of force) globally.
    intro f
    funext x
    rw [Play.linTail, Pi.sub_apply, linG_response h hb hc (fun y =>
      (hr y trivial).diff (by rank c)) hd.either]
    have := (cusp x).deriv
    change dot (fun y => (q y).cusp) x = p.linCusp (0, msg, f) (response j q p) x at this
    rw [signal, Pi.add_apply, this, add_sub_cancel_right]

lemma Probes.driver (hp : Probes j q e) (hg : Ground j) : Driver q j.base :=
  ⟨hp.base, (Petal.host hg).feed, (Petal.host hg).solves,
    .inr (fun y => (hp.slots y).trans (hp.slots 0).symm)⟩

/-! ## Exact finish for pins -/

omit [c.Ready] in
lemma finish_G (h : Exact j q msg W e) :
    (finish j (q 0)).G = repair j.D (q 0).tail + (q 0).cusp := by
  funext x
  change (_ + _ : TenF) ((q 0).psi ((q 0).phi x)) = _
  rw [Play.phi, Play.psi, Source.unchart_chart (h.pose _)]

omit [c.Ready] in
lemma Repeats.repair_period (hg : Ground j) {f : TenF} (h : Repeats j f) :
    Cyl.Periodic (repair j.D f) j.root.L :=
  repair_periodic hg.deck.nest.sturdy.choose_spec hg.deck.nest.echo (fun y hy => h y hy.1)

omit [c.Ready] in
lemma Repeats.extend_period (hg : Ground j) {f : TenF} (h : Repeats j f) :
    Cyl.Periodic (extend j.D.wedge f) j.root.L := by
  have hd := wedge_repairable hg.deck.nest.sturdy.choose_spec
  intro x
  rw [hd.shift]
  · exact hd.past _ _ _ (fun y hy _ => h y hy)
  · exact fun y => j.D.wedge_echo y hg.deck.nest.echo

omit [c.Ready] in
lemma periodic_psi {L : ℝ} (hp : Function.Periodic p.slots L)
    {f : TenF} (hf : Cyl.Periodic f L) : Cyl.Periodic (f ∘ p.psi) L := by
  intro x
  have he : p.psi (x + X.cons L 0) = p.psi x + X.cons L 0 := by
    simp only [Play.psi, Source.unchart, Pi.add_apply, X.cons_zero, X.tail_add,
      X.tail_cons, add_zero, Play.pose, hp _, ← X.cons_add]
  rw [Function.comp_apply, he, hf]
  rfl

omit [c.Ready] in
lemma periodic_add {L : ℝ} {f g : TenF} (hf : Cyl.Periodic f L) (hg : Cyl.Periodic g L) :
    Cyl.Periodic (f + g) L := fun x => by rw [Pi.add_apply, hf, hg]; rfl

lemma pin_driver (hg : Ground j) (h : Exact j q msg W e) (hp : Pins j q e) {r : ℝ}
    (hf : CBd (forceReg c) (finish j (q 0)).force r)
    (hm : COn (mid c) (finish j (q 0)).g univ)
    (hb : Braided q) :
    Driver q (finish j (q 0)) ∧ (finish j (q 0)).tail = repair j.D (q 0).tail := by
  let p := finish j (q 0)
  have st : p.toStage = j.base.toStage := h.stage _
  have hv : p.Valid := by rw [st]; exact (Petal.host hg).stage
  have hc : Copy (q 0) p := by
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    rw [h.D] at hx
    apply wedge_eq hg hx
    · exact (hm _ trivial).continuousAt.comp (hb.phi x).right.continuousAt
    · exact (h.aligned hb hx).right.continuousAt
    intro y hy hz
    change (finish j (q 0)).G y = _
    rw [finish_G h, Pi.add_apply, repair_eqOn hg.deck.nest.sturdy.choose_spec _
      ⟨interior_subset hy, hz⟩, Play.tail, Pi.sub_apply, sub_add_cancel]
  have hr {k} (hk : k ≤ mid c) : p.Reg univ k p.path :=
    ⟨h.slots.lower le_top, fun _ _ => (hm _ trivial).lower (by exact_mod_cast hk)⟩
  obtain ⟨ht, hvel⟩ := h.transfer p hc (hr (by rank c))
  change Driver q p ∧ p.tail = _
  refine ⟨⟨hc, ?_, ⟨?_, ?_, hr le_rfl⟩, .inl fun y =>
    (hm y trivial).diff (by rank c)⟩, ?_⟩
  · refine ⟨⟨h.valid.1, _, hf⟩, ?_, ?_⟩
    · change Source.Good c (q 0).rates
      rw [h.rates]
      exact (Petal.host hg).feed.rates
    · change |(q 0).rates.s - _| < _
      rw [h.rates]
      exact (Petal.host hg).feed.near
  · constructor
    · rw [st]
      exact hp.slots
    · rw [st]
      exact periodic_psi hp.slots (periodic_add (hp.tail.repair_period hg) hp.cusp)
    · rw [st]
      exact periodic_psi hp.slots (hp.acceleration.extend_period hg)
  · refine ⟨hr (by rank c), ⟨fun t _ => h.pose t, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
      change Temporal (unpack (p.G x))
      rw [hc.metric hx]
      exact h.temporal _ (by rw [← h.D]; exact hx)
    · rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
      rw [st] at hx
      change acc p x = extend j.D.wedge (acc (q 0)) ((q 0).psi ((q 0).phi x))
      rw [Play.phi, Play.psi, Source.unchart_chart (h.pose _), ht hx,
        (wedge_repairable hg.deck.nest.sturdy.choose_spec).eqOn _ hx]
    · intro t _
      rw [hvel]
      exact (h.velocity t).self_of_nhds
  · rw [Play.tail, hc.cusp hv, finish_G h, add_sub_cancel_right]

/-! ## Periodicity and the zero past for variations -/

omit [c.Ready] in
lemma Probes.effect (hs : Probes j q e) (f : TenF) : effect q f = 0 := by
  have he (y) : (q y).phi = j.base.phi := by
    unfold Play.phi Play.pose
    rw [hs.slots]
  funext x
  simp [Graft.effect, dot, he]

lemma probe_rhythm (hg : Ground j) (h : Exact j q msg W e)
    (hp : Probes j q e) (hb : Braided q)
    (hr : j.base.Reg univ c.W (response j q j.base)) :
    (response j q j.base).slots = 0 ∧
    (response j q j.base).g ∘ j.base.phi = signal j q ∧
    EqOn ((response j q j.base).g ∘ j.base.phi) (dot (fun y => (q y).G)) j.D.wedge ∧
    Cyl.Periodic (response j q j.base).g j.base.L ∧
    Cyl.Periodic (error j q j.base e) j.base.L := by
  have hs := (Petal.host hg).solves
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext t
    simp [Run.slots, response, Play.dot, hp.slots]
  · funext x
    rw [Function.comp_apply, response_aligned h hp.base, hp.effect, Pi.zero_apply, sub_zero]
  · intro x hx
    rw [Function.comp_apply, (response_same hg h hb hp.base hs hr).g
      (show j.base.phi x ∈ j.base.lab univ from ⟨x, ⟨hx, trivial⟩, rfl⟩)]
    have he (y) : (q y).phi = j.base.phi := by
      unfold Play.phi Play.pose
      rw [hp.slots]
    simp only [dot, Play.G, he]
    rfl
  · rw [response, hp.effect, sub_zero, ← hp.base.psi]
    exact periodic_psi hs.periodic.slots (periodic_add (hp.tail.repair_period hg) hp.cusp)
  · rw [error, hp.effect, sub_zero, ← hp.base.psi]
    exact periodic_psi hs.periodic.slots (hp.error.extend_period hg)

section
omit [c.Ready]

lemma zero_nonpos {E : Type} [TopologicalSpace E] [T2Space E] [Zero E]
    {f : ℝ → E} (hc : Continuous f) (hf : ∀ t, t < 0 → f t = 0) :
    ∀ t ≤ 0, f t = 0 := by
  change Iic 0 ⊆ {t | f t = 0}
  rw [← closure_Iio]
  exact closure_minimal hf (isClosed_eq hc continuous_const)

lemma vanishes {u : TenF} (hc : Continuous u) (hf : ∀ x, x 0 < 0 → u x = 0)
    (x : X 4) (hx : x 0 ≤ 0) : u x = 0 := by
  nth_rw 1 [← X.cons_tail x]
  exact zero_nonpos (f := fun t => u (X.cons t (X.tail x)))
    (hc.comp (X.continuous_cons.comp (continuous_id'.prodMk continuous_const)))
    (fun t ht => hf _ (by simpa only [X.cons_zero])) _ hx

lemma pin_rhythm (hg : Ground j) (hp : Pins j q e)
    (hr : Continuous (response j q p).g)
    (hs : Continuous (response j q p).slots)
    (he : Continuous (error j q p e)) :
    (∀ y, y 0 ≤ 0 → error j q p e y = 0) ∧
    (∀ t ≤ 0, (response j q p).slots t = 0) ∧
    (∀ y, y 0 ≤ 0 → (response j q p).g y = 0) := by
  have hd := hg.deck.nest.sturdy.choose_spec
  have ht {y : X 4} (hy : y 0 < 0) : (q 0).psi y 0 < 0 := by simpa
  have eff (f : TenF) (x : X 4) (hx : x 0 < 0) : effect q f x = 0 := by
    unfold effect dot
    refine (Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => f ((q 0).phi x)) ?_).trans
      (deriv_const ..)
    filter_upwards [hp.slot_past _ hx] with y hy
    simp only [Function.comp_apply, Play.phi, Play.pose, Source.chart, hy]
  refine ⟨vanishes he (fun y hy => ?_), zero_nonpos hs (fun t ht => ?_),
    vanishes hr (fun y hy => ?_)⟩
  · have hw := wedge_repairable hd
    rw [error, Function.comp_apply, Pi.sub_apply, eff _ _ (ht hy),
      sub_zero, hw.past _ _ 0, hw.zero]
    · rfl
    · exact fun z hz hz' => hp.error_past z hz (hz'.trans_lt (ht hy))
  · exact (Filter.EventuallyEq.deriv_eq (hp.slot_past _ ht)).trans (deriv_const ..)
  · simp only [response, Run.g, Function.comp_apply, Pi.sub_apply, eff _ _ (ht hy),
      sub_zero, signal, Pi.add_apply, hp.cusp_past _ (ht hy), add_zero]
    rw [repair_past hd _ _ 0, repair_zero hd]
    · rfl
    · exact fun z hz hz' => hp.tail_past z hz.1 (hz'.trans_lt (ht hy))

end
end

-- end internal

/-! ## Controlling uniform norms

We estimate ordinary global C bounds by doing symbol algebra at
all bigger scales. At every such scale the costs are subpower;
this yields moderateness at the original scale.
For negligible fields, we work at one sufficiently slow bigger
scale so the decay remains visible.
-/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Axes E ι] [Fintype ι]

variable {f g : ℋ (E → F)} {n : ℕ}

/-- Testing moderateness by running symbol calculus at larger scales. -/
public lemma mod_from_symbol
    (h : ∀ L : Scale, L.Bd 0 K.val → ∀ x : ℋ E, L.g.Sym n f x 1 1) :
    CMod K n f := /-impl-/ by
  by_contra hn
  obtain ⟨L, hL, he⟩ := K.exists_bigger
    (fun L => ¬ Ev (CBd n f L.val)) (by sati)
    (fun _ hm he => hn ⟨_, hm, he⟩)
  obtain ⟨M, hM, hc⟩ := Gauge.cb_of_sym (h L hL)
  have hb : Ev (M ≤ L.val) := by dominance only [hM]
  apply he
  evt [hc, hb] with hc hb
  exact hc.mono hb

-- begin internal

lemma neg_from_symbol (hL : L.Bd 0 K.val)
    (h : ∀ x : ℋ E, L.g.Sym n f x 1 (L.val ^ (-2 : ℝ))) : CNeg K n f := by
  obtain ⟨M, hM, hc⟩ := Gauge.cb_of_sym h
  exact ⟨_, Scale.Negl.of_boost hL (a := -2) (by dominance only [hM]) (by norm_num), hc⟩

omit [Fintype ι] in
lemma mod_congr (hf : CMod K n f) (he : Ev (g = f)) : CMod K n g := by
  obtain ⟨r, hr, hf⟩ := hf
  refine ⟨r, hr, ?_⟩
  evt [hf, he] with hf he
  rwa [he]

omit [Fintype ι] in
lemma mod_reg (hf : CMod K n f) {k : ℕ∞} (hk : k ≤ n) : Ev (COn k f univ) := by
  obtain ⟨_, _, hf⟩ := hf
  evt [hf] with hf
  exact fun x _ => (hf.cAt x).lower hk

-- end internal

end
variable {q : ℋ (ℝ → Play c)} {e : ℋ TenF}

-- begin internal

lemma larger (K : Scale) : ∃ L : Scale, L.Bd 0 K.val := by
  obtain ⟨L, hL, _⟩ := K.exists_bigger (fun _ => True) (by sati) (by simp)
  exact ⟨L, hL⟩

omit [c.Ready] in
lemma dust_cb (hg : Ground j) {u : ℋ TenF} (hd : Dust j K u) (hL : K.Modt L.val) :
    Ev (CBd (c.r + 20000) (extend j.D.wedge u) (L.val ^ (-2 : ℝ))) := by
  obtain ⟨b, hb⟩ := hL
  have hs := (Tidy.const K.g hg.deck.nest.sturdy.choose_spec).wedge
  have hc (x : ℋ (X 4)) :
      K.g.Sym ↑(c.r + 20000) (extend j.D.wedge u) x 1 (K.val ^ (-(2*b + 1))) := by
    refine sym_extend_past hs (R := 1) (w := fun _ => _) (I := univ)
      (by dominance only) (by evt []; exact .univ) (by intros; dominance only)
      (by simpa using hd.cont) (fun y hy => ?_) x (by evt []; trivial)
    exact (hd.neg y (by simpa using hy) _).lower (by norm_cast; omega)
  obtain ⟨M, hM, hc⟩ := Gauge.cb_of_sym hc
  have he : Ev (M ≤ L.val ^ (-2 : ℝ)) := by dominance only [hb, hM]
  evt [hc, he] with hc he
  exact hc.mono he

/-! ## Estimates in aligned coordinates -/

section
variable {msg : ℋ Source.Profile} {W : ℋ (Play c → TenF)}

section
variable (hg : Ground j)
include hg
variable {u : ℋ TenF}
  (hw : ∀ L : Scale, L.Bd 0 K.val → WSmooth L.g j.D univ 1 (Tail.order c - 1) u)
include hw

lemma repair_sym {n : ℕ} (hn : n ≤ c.r + 20000) (hL : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Sym n (repair j.D u) x 1 1 :=
  (hw L hL).sym_repair (.const _ hg.deck.nest.sturdy.choose_spec)
    (by evt []; exact .univ) (.one _ (le_refl _) _)
    (le_trans (by gcongr) reserve) x (by simp)

lemma repair_mod {n : ℕ} (hn : n ≤ c.r + 20000) : CMod K n (repair j.D u) :=
  mod_from_symbol (fun _ => repair_sym hg hw hn)

lemma repair_uc (x : ℋ (X 4)) (hx : Ev (x ∈ j.arena)) : UCAt ⊤ (repair j.D u) x := by
  obtain ⟨L, hL⟩ := larger K
  have hd := Tidy.const L.g hg.deck.nest.sturdy.choose_spec
  exact ((hw L hL).repair hd (by evt []; exact .univ) (.one _ (le_refl _) _)
    (by price only [reserve (c := c)])).ucAt hd.sound (hx.mono (fun hy => ⟨trivial, hy⟩))

end

namespace Test
variable (h : Test j K q msg W e) (hg : Ground j)
include h

section
omit [c.Ready]
variable {f : ℋ TenF} {k : ℕ∞} {s : ℋ ℝ}

lemma ride (hL : L.Bd 0 K.val) (t : ℋ ℝ) :
    Petal.Ride L.g 0 (Mask.limit 1) (fun y => (q y).pose) t :=
  .slots (h.slots _ hL t) (h.pose _)

lemma unalign (hL : L.Bd 0 K.val)
    (hf : ∀ x : ℋ (X 4), L.g.Sym k f x 1 s) (x : ℋ (X 4)) :
    L.g.Sym k (f ∘ (q 0).psi) x 1 s := by
  have hr := (h.ride hL _).psi (x := x)
  exact Petal.slice ((hf _).comp (hr.lower le_top).fits_one)

lemma motion (hL : L.Bd 0 K.val)
    (hf : ∀ x : ℋ (X 4), L.g.Sym (k + 1) f x 1 s) (x : ℋ (X 4)) :
    L.g.Sym k (effect q f) x 1 s := by
  have hr := (h.ride hL _).phi (x := x)
  exact dot_sym ((hf _).comp (hr.lower le_top).fits_one) le_rfl

lemma slots_mod (n : ℕ) : CMod K n (q 0).slots :=
  mod_from_symbol fun L hL t => (Petal.slice (h.slots L hL t)).lower le_top

lemma slots_dot_mod (n : ℕ) : CMod K n (Play.dot q).slots :=
  mod_from_symbol fun L hL t => dot_sym (h.slots L hL t) le_top

end

lemma braided : Ev (Braided q) := by
  obtain ⟨L, hL⟩ := larger K
  have hs : Ev (∀ t, CAt (6 * c.W : ℕ) (fun z => (q z.1).slots z.2) (0, t)) :=
    Ev.forall_iff.mpr (fun t => (h.slots _ hL t).uc (6 * c.W) le_top)
  have hc : Ev (∀ x, CAt (1 : ℕ) (fun z => (q z.1).cusp z.2) (0, x)) :=
    Ev.forall_iff.mpr (fun x => (h.cusp _ hL x).uc 1 (by rank c))
  have hf : Ev (∀ x, CAt (1 : ℕ) (fun z => (q z.1).phi z.2) (0, x)) :=
    Ev.forall_iff.mpr (fun x => ((h.ride hL _).phi (x := x)).uc 1 le_top)
  evt [hs, hc, hf] with hs hc hf
  exact ⟨hs, by simpa using hc, by simpa using hf⟩

include hg

lemma finish_metric (hL : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Sym (cuspLow c) (finish j (q 0)).g x 1 1 :=
  h.unalign hL (fun _ =>
    (repair_sym hg h.tail0 (by rank c) hL _).add (Petal.slice (h.cusp _ hL _))) x

lemma signal_sym (hL : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Sym (floorReg c) (signal j q) x 1 1 :=
  (repair_sym hg h.tail1 (by rank c) hL x).add (dot_sym (h.cusp _ hL x) (by rank c))

lemma finish_uc (x : ℋ (X 4)) (hx : Ev (x ∈ j.arena)) :
    UCAt ⊤ (finish j (q 0)).G x := by
  refine ((repair_uc hg h.tail0 x hx).add (slice_uc (h.cusp_uc x hx))).congr ?_
  evt [h.exact] with he
  rw [finish_G he]
  exact .rfl

lemma signal_uc (x : ℋ (X 4)) (hx : Ev (x ∈ j.arena)) : UCAt ⊤ (signal j q) x :=
  ((repair_uc hg h.tail1 x hx).add (dot_uc (h.cusp_uc x hx)) :)

lemma finish_mod : CMod K (floorReg c) (finish j (q 0)).g :=
  mod_from_symbol fun _ hL _ => (h.finish_metric hg hL _).lower (by rank c)

lemma pin_mod : CMod K (floorReg c) (response j q (finish j (q 0))).g :=
  mod_from_symbol fun _ hL => h.unalign hL (fun x =>
    (h.signal_sym hg hL x).sub (h.motion hL
      (fun x => (h.finish_metric hg hL x).lower (by rank c)) x))

lemma probe_mod (hp : Ev (Probes j q e)) :
    CMod K (floorReg c) (response j q j.base).g := by
  have hc : CMod K (floorReg c) (signal j q ∘ (q 0).psi) :=
    mod_from_symbol fun _ hL => h.unalign hL (h.signal_sym hg hL)
  refine mod_congr hc ?_
  evt [hp] with hp
  simp [response, hp.effect, Run.g]

omit [c.Ready] in
lemma dust_bounds :
    CNeg K (c.r + 20000) (finish j (q 0)).force ∧
    CNeg K (c.r + 18000) (Graft.error j q (finish j (q 0)) e) ∧
    (Ev (Probes j q e) → CNeg K (c.r + 18000) (Graft.error j q j.base e)) := by
  -- We can choose one bigger scale so close that both CK extensions still
  -- decay at least as fast as (bigger scale)^(-2).
  obtain ⟨L, hL, ha, he⟩ := K.exists_bigger
    (fun L => Ev (CBd (c.r + 20000) (extend j.D.wedge (acc (q 0))) (L.val ^ (-2 : ℝ))) ∧
      Ev (CBd (c.r + 20000) (extend j.D.wedge e) (L.val ^ (-2 : ℝ))))
    (by sati) (fun _ hL => ⟨dust_cb hg h.acceleration hL, dust_cb hg h.error hL⟩)
  have hforce := h.unalign hL (Gauge.Sym.of_cb ha)
  have he (x) := (Gauge.Sym.of_cb (G := L.g) he x).lower
    (l := ↑(c.r + 18000 : ℕ)) (by norm_cast; omega)
  refine ⟨neg_from_symbol hL hforce, neg_from_symbol hL ?_, fun hp => neg_from_symbol hL ?_⟩
  · exact h.unalign hL fun x => (he x).sub
      (h.motion hL (fun y => (hforce y).lower (by norm_cast; omega)) x)
  · intro x
    apply (h.unalign hL he x).congr
    evt [hp] with hp
    rw [Graft.error, hp.effect, sub_zero]

end Test
end

-- end internal

/-! ## Gathering the outputs -/

/-- Extend the primal and steer it with the required response to a target. -/
public theorem pin (hg : Ground j) {W} (h : Test j K q 0 W e) (hp : Ev (Pins j q e)) :
    PinOutput j K q W (finish j (q 0)) := /-impl-/ by
  let p : ℋ (Play c) := finish j (q 0)
  let v : ℋ (Run c ℝ) := response j q p
  let u : ℋ TenF := error j q p e
  obtain ⟨hf, hu, _⟩ := h.dust_bounds hg
  obtain ⟨hd, htail⟩ : Ev (Driver q p) ∧ Ev (p.tail = repair j.D (q 0).tail) := by
    rw [← Ev.and_iff]
    obtain ⟨_, _, hf⟩ := hf
    have hm := mod_reg (h.finish_mod hg) (k := mid c) (by rank c)
    evt [h.exact, hp, hf, hm, h.braided] with he hp hf hm hb
    exact pin_driver hg he hp (hf.lower (by rank c)) hm hb
  obtain ⟨hl, ht, hu0, hv0⟩ :
      Ev (p.Lin univ (.ofForce (W p + u)) v) ∧
      Ev (p.linTail 0 v = repair j.D (dot (fun y => (q y).tail))) ∧
      Ev (∀ y, y 0 ≤ 0 → u y = 0) ∧
      Ev ((∀ t ≤ 0, v.slots t = 0) ∧ (∀ y, y 0 ≤ 0 → v.g y = 0)) := by
    simp only [← Ev.and_iff]
    obtain ⟨_, _, hu⟩ := hu
    have hr := mod_reg (h.pin_mod hg) (k := c.W) (by rank c)
    have hs := mod_reg (h.slots_dot_mod c.W) le_rfl
    evt [h.exact, hp, hd, h.braided, hu, hr, hs] with he hp hd hb hu hr hs
    obtain ⟨hl, ht⟩ := hd.tangent hg he hb hr hs
    exact ⟨hl, ht 0, pin_rhythm hg hp (continuousOn_univ.mp hr.continuousOn)
      (continuousOn_univ.mp hs.continuousOn) hu.continuous⟩
  refine ⟨hd.mono (fun hd => hd.copy), ?_, h.finish_uc hg, v, ?_⟩
  · exact
      { fixed := h.exact.mono fun he => ⟨he.stage _, he.rates _⟩
        feed := hd.mono fun hd => hd.feed
        solves := hd.mono fun hd => hd.solves
        profile := h.exact.mono fun he => he.valid.2
        force := hf
        metric := h.finish_mod hg
        slots := h.slots_mod
        smooth := h.exact.mono fun he => he.slots
        msg := fun k => mod_from_symbol fun _ hL _ => (h.msg0 _ hL _).lower le_top
        tail := mod_congr (repair_mod hg h.tail0 le_rfl) htail }
  · exact
      { lin := ⟨u, hu, Ev.and_iff.mpr ⟨hl, hu0⟩⟩
        metric := h.pin_mod hg
        slots := h.slots_dot_mod
        tail := mod_congr (repair_mod hg h.tail1 (by omega)) ht
        past := hv0 }

/-- Obtain a periodic linearized solution probing the original base. -/
public theorem probe (hg : Ground j) {msg} (h : Test j K q msg 0 e) (hp : Ev (Probes j q e)) :
    ∃ p, ProbeOutput j K q msg p := /-impl-/ by
  let p : ℋ Probe := ⟨(response j q j.base).g, msg, error j q j.base e⟩
  obtain ⟨hl, ht, heq, hv, hp'⟩ :
      Ev (j.base.Lin univ p.feed p.run) ∧
      Ev (j.base.linTail p.feed p.run = repair j.D (dot (fun y => (q y).tail))) ∧
      Ev ((p.g ∘ j.base.phi) = signal j q) ∧
      Ev (EqOn (p.g ∘ j.base.phi) (dot (fun y => (q y).G)) j.D.wedge) ∧
      Ev (Cyl.Periodic p.g j.base.L ∧ Cyl.Periodic p.force j.base.L) := by
    simp only [← Ev.and_iff]
    have hr := mod_reg (h.probe_mod hg hp) (k := c.W) (by rank c)
    have hs := mod_reg (h.slots_dot_mod c.W) le_rfl
    evt [h.exact, hp, h.braided, hr, hs] with he hp hb hr hs
    obtain ⟨hl, ht⟩ := (hp.driver hg).tangent hg he hb hr hs
    obtain ⟨hz, hrest⟩ := probe_rhythm hg he hp hb ⟨hs, fun x _ => hr x trivial⟩
    have hx : p.run = response j q j.base := Prod.ext rfl hz.symm
    rw [hx]
    rw [Pi.zero_apply, zero_add] at hl
    exact ⟨hl, ht _, hrest⟩
  refine ⟨p, ?_⟩
  exact
    { msg := by evt []; rfl
      lin := hl
      periodic := hp'
      force := (h.dust_bounds hg).2.2 hp
      metric := h.probe_mod hg hp
      tail := mod_congr (repair_mod hg h.tail1 (by omega)) ht
      variation := hv
      uc := fun x hx => (h.signal_uc hg x hx).congr (heq.mono fun heq => by rw [heq])
      msg_bd := fun n => mod_from_symbol fun _ hL _ => (h.msg1 _ hL _).lower le_top }

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft
