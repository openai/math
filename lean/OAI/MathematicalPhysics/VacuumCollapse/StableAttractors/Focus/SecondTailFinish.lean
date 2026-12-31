module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Mock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailSpray -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft.SecondTailGraftAPI

-- internal

/-!
# Finishing a mock evaluation

[V] H6 for the focused construction.

Public theorems `Mock.finish`, `Mock.batch`, `Mock.probe` at bottom.
Here we extend the finished plot to play solutions, deriving all
the final deliverables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

-- begin internal

section
namespace Stem
open scoped Dominance EvRW

open Set Filter Topology ER Wedge Tail Aug Petal Cyl Veil Gauge
open Function (uncurry)
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {v : j.Venue}
variable {x : ℋ Pt} [c.Ready] {K : Scale}
local notation "k" => K.val
open Graft (dot)
variable {r : ℋ Cut}

omit [c.Ready] in
lemma null_target (j : Job c) (K : Scale) : Admissible j K Target.zero :=
  ⟨Ev.all (fun _ _ => contDiffAt_const (c := 0)), fun _ => Gauge.Sym.zero,
   Ev.all (fun _ _ => rfl), 1, zero_lt_one, Ev.all (fun _ _ => rfl)⟩

omit [c.Ready] in
lemma play_AT {x : Pt} {b : Chord c} {u : ℝ → Source.Pose c}
    (e : (b.play j).pose = u) (hc : CAt 1 u (x 0)) (hv : (u (x 0)).Valid) :
    toAT u x ((b.play j).G x) = b.metric x := by
  subst u
  rw [playG hv, inverseAL hc hv]

/-! ### Probe

Normalize the plot derivative to agree with `Mock.readback` and
extend via `Graft`. On the wedge our final probe metric derivative in
AT is exactly the normalized one, so differs negligibly (weight m)
from `readback`. For symbol estimates up to wedge boundary we need
the stated high regularity of extensions; estimates then transport
by thickness.
-/

section

variable {n : ℕ} {d : ℋ (Plan v false n K.val)}

/-- Normalizing factor for the derivative in probe mode. -/
abbrev pace (x : ℝ) := x / (2 * a x)

lemma pace_modt (K : Scale) : K.Modt (pace K.val) :=
  (K.val_mag.div ((K.const_mag (two_ne_zero' ℝ)).mul (K.pow_mag _))).bd.modt

/-- Probe extension, with its plot already normalized to `Mock.readback`. -/
abbrev Launched (K : Scale) (d : ℋ (Plan v false n K.val)) (r : ℋ Cut) (p : ℋ Probe) :=
  Graft.ProbeOutput j K (fun y => d.q r (pace K.val * y)) (pace K.val • d.impulse) p

lemma Smart.launch (h : Smart K d r) :
    ∃ p, Launched K d r p := by
  have hm [Cur] : d.note = d.impulse := by simp [Plan.note]
  have hz : Ev (pace k • d.goal = 0) := by
    evt [h.silent rfl] with e
    have : d.goal = 0 := by
      funext p x
      rw [Plan.goal, e, Pi.smul_apply, zero_target p EventuallyEq.rfl, smul_zero]
      rfl
    rw [this, smul_zero]
  have t := Speed.test h.test (pace_modt K)
  simp only [hm] at t
  have t' : Graft.Test j K (fun y => d.q r (pace k * y))
      (pace k • d.impulse) 0 (pace k • d.lag r) :=
    { t with
      exact := by evt [hz, t.exact] with e g; rw [← e]; exact g }
  exact Graft.probe h.ground t' ((h.probes rfl).mono fun g => Speed.probes g _)

omit [c.Ready] in
lemma Good.transmit (g : Good K d)
    {μ : ℋ Source.Profile} (h : Pulse.Regular j v K μ) :
    Ev (Source.Valid (pace k • μ) ∧ tsupport (pace k • μ) ⊆ j.box) := by
  evt [h.valid, g.boxed h] with hv hb
  exact ⟨hv.smul _, (tsupport_smul_subset_right (fun _ => pace k) _).trans hb⟩

namespace Launched

variable {p : ℋ Probe} (g : Smart K d r) (h : Launched K d r p)
include g h

lemma plus : Probe.Plus j K n p := by
  obtain ⟨μ, hm, e⟩ := g.toGood.input.primitive g.ground g.venue g.order n
  change Ev (_ = d.impulse) at e
  refine ⟨pace k • μ, fun m => ?_, ?_⟩
  · have mder (L : Scale) (hl : Bigger L K) (x : ℋ (X 3)) :
        L.g.Sym m (pace k • μ) x 1 1 := by
      simpa only [one_mul] using!
        ((Sym.const (free hl (pace_modt K))).smul (Good.fire_sym hl hm x)).lower le_top
    exact Graft.mod_from_symbol mder
  evt [e, g.toGood.transmit hm, hm.valid, h.msg] with e ht hv msg
  refine ⟨ht.1, ht.2, ?_⟩
  rw [msg, ← e]
  funext x
  exact pds_clm (pace k • .id ℝ _) _ ((hv.smooth x trivial).lower le_top)

lemma h_uc (hx : Ev (x ∈ j.arena)) : UCAt ⊤ (p.h j) x := by
  intro m _
  evt [h.uc _ hx m le_top] with hg
  rw [Probe.h, funext (pullTen_eq j.base.phi p.g)]
  exact map_c (jac_reg ((g.toGood.base.charts.phi_reg _).lower le_top)) hg

lemma aligned :
    Ev (EqOn (p.h j) (pace k • dot (d.field r)) j.D.wedge) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  evt [hx, h.variation, g.AL_c hx, g.probes rfl] with hx e u probes
  let F := fun y => (d.q r y).G
  have q : p.g (j.base.phi x) = pace k • dot F x := by
    exact (e hx).trans (congrFun (Speed.speed_dot F _) x)
  let A := toAT j.base.pose x
  have f : (fun y => A (F y x)) = fun y => d.field r y x := by
    funext y
    have v : (d.q r y).pose = j.base.pose := by unfold Play.pose; rw [probes.slots]
    exact play_AT v ((g.toGood.base.charts.pose_reg _).lower le_top)
      (g.toGood.base.charts.pose_valid _)
  have d1 := hasDot (f := F) (u.lower (level3.trans' (by decide)))
  have d2 : dot (d.field r) x = A (dot F x) := by
    unfold dot
    rw [← f]
    exact (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ d1).deriv
  rw [Probe.h, pullTen_eq, q, map_smul, Pi.smul_apply, d2]; rfl

lemma dark_side : Ev (∀ x ∈ cove j, j.D.v x ≤ j.D.lo (j.D.θ x) → p.h j x = 0) := by
  have cont : Ev (∀ x ∈ j.D.wedge, ContinuousAt (dot (d.field r)) x) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx =>
      (g.field_c hx).mono fun hc => dot_cont (hc.lower (level3.trans' (by decide)))
  evt [cont, h.aligned g, g.toGood.field_below r, g.toGood.silent_base rfl] with cont e f b
  have hz : MapsTo (dot (d.field r)) (below j) {0} := by
    intro x hx
    simp only [mem_singleton_iff, dot, f _ hx, (b.2.2 _).2, deriv_const]
  intro x hc hx
  have hd := closure_mono interior_subset (below_dense g.ground hc hx)
  have hw : x ∈ j.D.wedge := closure_minimal (fun _ h => (below_arena g.ground h).1)
    g.toGood.base.valid.closed hd
  have z : dot (d.field r) x = 0 := by
    simpa using (cont _ hw).continuousWithinAt.mem_closure hd hz
  rw [e hw, Pi.smul_apply, z, smul_zero]

variable {b : ℝ} (m : Mock.Quiet v K b d.u d.m)

lemma readout :
    Ev (∀ x ∈ j.arena, p.h j x - d.m.readback k x = pace k • dot (d.prune r - d.H) x) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  evt [hx, h.aligned g, g.toGood.silent_base rfl,
    g.source.smooth, g.field_c (hx.mono And.left)] with hx e s raw f
  have e2 := d.delta r
  rw [s.2.1, add_zero] at e2
  have hd := hasDot (f.lower (level3.trans' (by decide)))
  have hu := hasDot ((raw (0, x) ⟨trivial, hx⟩).lower le_top)
  rw [e hx.1, ← e2]
  change pace k • _ - pace k • dot d.m.metric x = _
  rw [← smul_sub]
  exact congrArg (pace k • ·) (hd.sub hu).deriv.symm

include m

lemma matched (hx : Ev (x ∈ j.arena)) (a : ℝ) :
    K.g.Sym ⊤ (p.h j - d.m.readback k) x (j.cost x) (k ^ a * j.ρ x ^ j.m) := by
  obtain ⟨s, hs⟩ := pace_modt K
  have f := tilt (g.pruned_diff ⟨g.ground, hx⟩ (a-s))
  have e [Cur] : k^s * (k^(a-s) * j.ρ x ^ j.m) = k^a * j.ρ x ^ j.m := by
    rw [← mul_assoc, ← Real.rpow_add K.pos, add_sub_cancel]
  have bd := (Sym.const hs.dom).smul f
  simp only [e] at bd
  refine bd.via_thick ?_ (hx.mono fun hx => j.wedge_dense g.ground.deck hx.1) ?_
  · intro l _
    evt [h.h_uc g hx l le_top, (m.cost _ hx).uc l le_top] with hu hv
    exact hu.sub hv
  · exact (h.readout g).mono fun t => .of_forall fun y hy => (t y hy).symm

lemma probe : Probe.Good j K b p where
  lin := h.lin
  periodic := h.periodic
  profile := by
    evt [h.msg, g.toGood.transmit g.toGood.fire] with e v
    rw [e]
    exact v
  msg := h.msg_bd
  force := h.force
  metric := h.metric
  tail := h.tail
  below := h.dark_side g
  cost x hx := by
    have f := h.matched g m hx 5
    have cost (i) : K.g.Dom (j.cost x i) ((k • j.cost x) i) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      dominance only
    simp only [Real.rpow_ofNat] at f
    simpa only [Pi.sub_apply, sub_add_cancel] using (f.cost cost).add (m.cost _ hx)
  dark e he x hx ha a := by
    have f := h.matched g m (hx.mono And.left) a
    simpa only [Pi.sub_apply, sub_add_cancel] using f.add (m.dark e he _ hx ha a)

end Launched

end

/-! ### Pinning

The requested target and mock variations can be chosen *after*
the primal finish. Not only is the repair deterministic; we can
keep precisely the first cutoff radius.
-/

section

variable {d : ℋ (Plan v true 0 K.val)}

/-- Final play, pin mode. -/
def Plan.result {w : ℝ} (d : Plan v true 0 w) (r : Cut) :=
  Graft.finish j (d.q r 0)

lemma Smart.pin_output (h : Smart K d r) :
    Graft.PinOutput j K (d.q r) d.r.force (d.result r) := by
  have hm [Cur] : k • d.note = 0 := by simp [Plan.note]
  have hs [Cur] : k • d.goal = d.r.force := by
    funext p
    exact smul_inv_smul₀ K.pos.ne' _
  have t := Speed.test h.test K.val_mag.bd.modt
  simp only [hm, hs] at t
  have u := Graft.pin h.ground t ((h.pins rfl).mono fun g => Speed.pins g k)
  simp only [mul_zero] at u
  exact ⟨by simpa only [mul_zero] using! u.copy, u.approx, u.uc, u.lin⟩

omit [c.Ready] in
lemma transport_lin {p p' : ℋ (Play c)} {w : ℋ Target} {z : ℋ (Run c ℝ)}
    (h : ApproxLin K p (w.force p) z) (e : Ev (p = p')) :
    ApproxLin K p' (w.force p') z :=
  { h with
    lin := by evrw [← e]; exact h.lin
    tail := by unfold CMod; evrw [← e]; exact h.tail }

omit [c.Ready] in
lemma primal_phi (s : Scroll c) (a : ℝ) :
    s.primal.phi (a, 0) = s.phi (a, 0) :=
  finsum_congr fun t => by cases hd : t.δ <;> simp [Tick.mono, Scroll.primal, hd]

namespace Plan

variable {w : ℝ} {d d' : Plan v true 0 w}
omit [c.Ready]

lemma keep (e : d'.m.primal = d.m.primal) (u : d'.u = d.u) :
    d'.H 0 = d.H 0 ∧ ∀ r r' : Cut, r'.1 = r.1 → d'.result r' = d.result r := by
  have s : d'.s.primal = d.s.primal := congrArg Mock.scroll e
  have m : d'.m.metric 0 = d.m.metric 0 := congrFun (congrArg Mock.metric e) 0
  have f : d'.s.floor j (a w, 0) = d.s.floor j (a w, 0) := by
    rw [← d'.s.floor_primal, s, d.s.floor_primal]
  have c : d'.bend 0 = d.bend 0 := by unfold bend Scroll.flat; rw [f]
  have b : d'.bump 0 = d.bump 0 := by unfold bump Scroll.bump Scroll.flat; rw [f]
  have i : d'.impulse = d.impulse := by
    unfold impulse Pulse.msg
    rw [u, ← primal_phi d'.s, s, primal_phi]
  have g : d'.glue 0 = d.glue 0 := by unfold glue; rw [b]
  have q : d'.b 0 = d.b 0 := by unfold Plan.b frame B; rw [c, g, b, i]
  have eB : d'.B 0 = d.B 0 := congrArg Chord.metric q
  have h : d'.H 0 = d.H 0 := by
    simp only [H, Pi.sub_apply, Pi.add_apply, T, m, g, q, eB]
  refine ⟨h, fun r r' hr => ?_⟩
  have p : d'.prune r' 0 = d.prune r 0 := by
    funext x
    simp [prune, rock, cut, hr, h]
  exact congrArg (fun b : Chord _ => Graft.finish j (b.play j))
    (congrArg₂ (Loop.add j) q p)

end Plan

namespace Smart

variable (h : Smart K d r)
include h

lemma pin_any (w : ℋ Target) (hw : Admissible j K w)
    (m' : ℋ (Mock c)) (e : Ev (m'.primal = d.m.primal))
    (hm : Mock.Prepared v K true d.u w m') :
    ∃ z, ApproxLin K (d.result r) (w.force (d.result r)) z := by
  let d' : ℋ (Plan v true 0 k) := ⟨d.u, w, m'⟩
  have g : Good K d' := ⟨h.ground, h.venue, h.order, h.harp, hw, hm,
    by simp, by simp, by simp⟩
  have pair : Ev (d'.H 0 = d.H 0 ∧ ∀ s : ℝ, d'.result (r.1, s) = d.result r) := by
    evt [e] with e
    have t := Plan.keep (d' := d') e rfl
    exact ⟨t.1, fun _ => t.2 _ _ rfl⟩
  obtain ⟨s, h'⟩ := h.repin g (pair.mono And.left)
  obtain ⟨z, hz⟩ := h'.pin_output.lin
  exact ⟨z, transport_lin hz (pair.mono fun a => a.2 s)⟩

/-! ### Exact fields of the extended primal -/

lemma copy : Ev (Graft.Copy (d.q r 0) (d.result r)) := h.pin_output.copy

lemma positions : Ev ((d.result r).slots = (d.bend 0).slots) :=
  h.copy.mono fun e => e.slots

lemma poses : Ev ((d.result r).pose = (d.q r 0).pose) := h.copy.mono fun e => by
  unfold Play.pose; rw [e.slots]

lemma same_frozen : Ev ((d.result r).frozen = (d.raw 0).frozen) := by
  evt [h.studio, h.copy, h.frozen] with s e f
  exact (s.frozen e).trans f

lemma same_ice : Ev ((d.result r).ice = (d.raw 0).ice) := by
  evt [h.same_frozen, h.poses, h.toGood.same_pose] with e f g
  unfold Play.ice Play.phi
  rw [e, f, g]
  rfl

lemma pull_eq : Ev (EqOn (d.result r).pull (d.field r 0) j.D.wedge) := by
  evt [h.studio, h.copy, h.poses] with s e f
  intro x hx
  have u : (d.result r).pull x = toAT (d.result r).pose x ((d.result r).G x) := pullTen_eq _ _ _
  rw [u, f, e.metric hx]
  exact play_AT rfl ((s.booth.charts.pose_reg _).lower le_top)
    (s.booth.charts.pose_valid _)

lemma pull_uc (p : Point j x) : UCAt ⊤ (d.result r).pull x := by
  intro l _
  evt [h.studio, h.poses, h.pin_output.uc _ p.here l le_top] with s f g
  have u : CAt ⊤ (d.result r).phi x := by
    unfold Play.phi
    rw [f]
    exact s.booth.charts.phi_reg _
  rw [Play.pull, funext (pullTen_eq (d.result r).phi (d.result r).g)]
  exact map_c (jac_reg (u.lower le_top)) g

/-- Nothing lost by extending: zero symbol to all orders. -/
lemma extension_zero (p : Point j x) {G : Gauge} (b : ℋ (Fin 4 → ℝ)) (s : ℋ ℝ) :
    G.Sym ⊤ ((d.result r).pull - d.field r 0) x b s := by
  refine Sym.zero.via_thick (fun m hm => ?_)
    (p.here.mono fun hx => j.wedge_dense p.ground.deck hx.1) ?_
  · evt [h.pull_uc p m hm, h.field_uc p m hm] with f g
    exact f.sub (slice_c g)
  exact h.pull_eq.mono fun e => .of_forall fun _ hy => (sub_eq_zero.mpr (e hy.1)).symm

/-! ### Comparing the primal with the mock and base -/

lemma change (p : Point j x) (t : ℝ) :
    K.g.Sym ⊤ ((d.result r).pull - d.m.metric 0) x (j.cost x) (k^t) := by
  have w := (h.extension_zero p _ _).add (pick (h.field_change p t))
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! w

lemma cores : Ev (EqOn (d.result r).pull (d.m.metric 0) v.cores) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have e := hx.mono fun e => h.venue.cores_subset h.ground.deck e
  have p : Point j x := ⟨h.ground, e.mono fun e => interior_subset e.1⟩
  have hf : ¬ near x := fun h => Ev.not_iff.mp (e.mono And.right)
    ((near_cove p.ground h).mono fun h => interior_subset h)
  evt [p.here, h.pull_eq, h.raw_eq p hf] with x f g
  exact (f x.1).trans g.eq_of_nhds

end Smart

namespace Plan

variable {w : ℝ} (d : Plan v true 0 w) (r : Cut)

/-- Difference metric for the primal. -/
def shift := (d.result r).pull - d.m.metric 0

omit [c.Ready] in
lemma shifts :
    d.shift r - d.glue 0 = ((d.result r).pull - d.field r 0) + (d.prune r 0 - d.H 0) := by
  have e := congrFun (d.delta r) 0
  simp only [Pi.add_apply, Pi.sub_apply] at e
  rw [shift, ← sub_add_sub_cancel (d.result r).pull (d.field r 0), e]
  abel

end Plan

namespace Smart

variable (h : Smart K d r)
include h

lemma finer (p : Point j x) (t : ℝ) :
    K.g.Sym ⊤ (d.shift r - d.glue 0) x (j.cost x) (k^t * j.ρ x ^ j.m) := by
  simp only [Plan.shifts]
  exact (h.extension_zero p _ _).add (pick (h.pruned_diff p t))

lemma ws_change :
    WSmooth K.g j.D univ (fun _ => j.drift k) j.m (d.shift r) := by
  obtain ⟨t, ht⟩ := drift_lo j K
  refine split_full h.ground (a := d.glue 0)
    (fun x _ _ => (slice (h.toGood.glue_neg x t)).mono ht)
    ?_ (fun _ _ p => (h.finer p t).mono (by dominance only [ht]))
  intro x hx
  evt [hx, h.pull_eq, h.toGood.prune_below r, h.toGood.H_below] with hx e a b
  simpa [e (below_arena h.ground hx).1, a _ hx, b _ hx, sub_eq_zero] using! congrFun (d.shifts r) x

lemma split :
    WSmooth K.g j.D univ (fun _ => j.drift k) j.m
      (d.m.enhanced k (d.result r) - j.base.pull) := by
  simp only [Mock.enhanced, add_sub_right_comm]
  exact h.toGood.settle.split.add h.ws_change

/-! ### Eikonal defect deep on the strip

Zoom into a much larger scale based on depth. In these estimates
all powers of the evaluation frequency are free. The enhanced
metric differs from the one in `LoopData` by order m: the
pre-enhancement slow tail plus the even smaller shift tail.
-/

lemma enhanced_high (p : Point j x) :
    K.g.Sym ⊤ (d.m.enhanced k (d.result r) - d.B 0)
      x (j.cost x) (j.ρ x ^ j.m) := by
  have f := h.finer p 0
  simp only [Real.rpow_zero, one_mul] at f
  apply ((h.toGood.settle.ring x p.here).add f).congr
  evt []
  filter_upwards with y
  simp only [Mock.enhanced, Pi.sub_apply, Pi.add_apply, Plan.shift, Plan.B_floor, Plan.s]
  abel

lemma eik (ho : j.Optic x) (hd : K.Negl (j.ρ x)) (t : ℝ) :
    K.g.Sym ⊤ (d.m.faint k (d.result r)).eik x (j.cost x) (k^t / j.ρ x) := by
  have p : Point j x := ⟨h.ground, ho.1.1⟩
  obtain ⟨L, hl, hx, -⟩ := zoom p hd
  have inc : v.IncPhase L.g univ (d.m.faint k (d.result r)).Φ := by
    intro i n
    have b := h.toGood.packed.phi_incoming i n
    exact ⟨fun _ hx => (b.all _ hx).fatten hl, fun _ hx => (b.time _ hx).fatten hl⟩
  have e := Loop.eik h.ground (h.toGood.loop_data hl) h.venue inc hx ho
    ((h.enhanced_high p).fatten hl)
  refine (e.bank ?_).of_ordinary
  dominance only [p.pos, hx.cold, margin (c := c), costless hl]

/-! ### Gain near upper lip

There is room between the upper lip and all pulses (and hence all
incoming waves) by geometry of the venue. The metric is not necessarily
unchanged here, but the lower-order cusp estimate can be improved.
-/

end Smart

def clear (j : Job c) : Set Pt :=
  interior (cove j) ∩ {x | (j.D.upper - 2) * j.D.ρ x < j.D.v x}

omit [c.Ready] in
lemma clear_nhds (hg : Ground j) {x : Pt} (hx : x ∈ clear j) :
    ∀ᶠ y in 𝓝 x, y ∈ clear j :=
  (isOpen_interior.inter (isOpen_lt (continuous_const.mul hg.deck.sound.ρ_reg.continuous)
    j.D.v_reg.continuous)).mem_nhds hx

omit [c.Ready] in
lemma clear_side {x : Pt} (hx : x ∈ clear j) : freeSide j x := .inr hx.2

omit [c.Ready] in
lemma lip (hg : Ground j) {x : Pt} (hc : x ∈ interior (cove j)) (hx : x ∈ j.arena)
    (hv : j.D.v x ∈ Icc (barrier j.D.b (j.D.upper - 1/2) (j.D.θ x)) (j.D.hi (j.D.θ x))) :
    x ∈ clear j := by
  have s := hg.deck.sound
  have hr := (interior_subset hc).1
  have hlow : j.D.lo (j.D.θ x) ≤ j.D.v x :=
    le_trans ((weights hg).barrier_mono _ (by linarith only [s.lower, s.upper])) hv.1
  have hs : x ∈ j.D.strip := ⟨hr, hlow, hv.2⟩
  refine ⟨hc, ?_⟩
  obtain ⟨hp, h1⟩ := s.strip_ρ hs hx.2
  refine lt_of_lt_of_le ?_ (((weights hg).mul_le_barrier h1.le le_rfl).trans hv.1)
  exact mul_lt_mul_of_pos_right (by linarith only) hp

namespace Smart

variable (h : Smart K d r)
include h

lemma side_gain (p : Point j x) (hc : Ev (x ∈ clear j)) :
    K.g.Sym ⊤ (d.prune r 0 - Scroll.baseGap j) x (j.cost x)
      (j.drift k * j.ρ x ^ ampleDust c) := by
  have ba := h.toGood.settle.base_gap _ p.here
  by_cases hd : K.Negl (j.ρ x)
  · -- Deep: both remainders have order higher than wanted.
    have a := pick (h.crown_ok p hd)
    refine (a.of_ordinary.mono ?_).sub (ba.of_ordinary.mono ?_)
    all_goals
      simp only [crown, ampleDust, Job.drift, Focus.a]
      dominance only [p.pos, hd]
  -- Shallow: no effect from pruning. In this sector H coincides
  -- with the settled gap. Choose tail error to suit the test depth.
  have mz : ¬ K.Negl (j.drift k * j.ρ x ^ ampleDust c) := by
    unfold Job.drift Focus.a
    dominance only [p.pos, p.small, hd]
  obtain ⟨N, hn⟩ := not_forall.mp mz
  have w : K.g.Dom (j.drift k * j.ρ x ^ Tail.order c + k ^ N * j.ρ x ^ j.m)
      (j.drift k * j.ρ x ^ ampleDust c) := by
    unfold ampleDust at hn ⊢
    dominance only [p.pos, p.small, hn, low_ok p.ground]
  refine ((h.toGood.settle.gap_drift _ p.here N).mono w).via_thick ?_
    (p.here.mono fun hx => j.wedge_dense h.ground.deck hx.1) ?_
  · obtain ⟨L, hl⟩ := larger K
    intro l ht
    evt [(pick (h.prune_high hl p)).uc l ht, ba.uc l ht] with g b
    exact g.sub b
  · evt [hc, h.prune_eq p hd, h.toGood.side] with hc he g
    have e : d.prune r 0 =ᶠ[𝓝 x] d.H 0 :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
    filter_upwards [e, clear_nhds h.ground hc] with y e hy hz
    rw [Pi.sub_apply, Pi.sub_apply, e,
      g 0 y hz (interior_subset hy.1) (clear_side hy)]

lemma lip_gain (p : Point j x) (hc : Ev (x ∈ clear j)) :
    K.g.Sym (long c) ((d.result r).pull - j.base.pull) x 1 (j.drift k) := by
  have dust := trade p (h.side_gain p hc) (long c)
  have wt : K.g.Dom (j.drift k * j.ρ x ^ ampleDust c * j.ρ x ^ (-(long c : ℝ))) (j.drift k) := by
    dominance only [depth_ok p.ground, p.pos, p.small]
  have w := (dust.mono wt).add ((h.toGood.B_drift x).lower le_top)
  apply (w.add ((h.extension_zero p _ _).lower le_top)).congr
  evt [hc, h.toGood.envelope] with hc g
  filter_upwards [mute h.ground (clear_side hc)] with y h0
  have ba := (h0 (j.chord.under j) h.ground.cover).2
  have bg := (h0 (d.b 0) (g.2 0)).2
  simp only [Scroll.baseGap, Pi.sub_apply, Plan.field, Plan.T, Pi.add_apply, ba, bg]
  abel

/-! ### Profile for Carve and assembly -/

lemma pulse (ho : j.order ≠ 1) :
    Ev ((d.result r).profile - j.base.profile = d.impulse) := by
  evt [h.copy, h.source.carve ho, h.toGood.packed.neat, h.toGood.settle.profile 0]
    with cp carve neat b
  have e : (d.bend 0).profile = j.base.profile := by
    rw [b]
    change Book.eval (a k, 0) d.m.scroll.profile = _
    rw [Book.eval_sum {0} (by simpa using carve), Finset.sum_singleton,
      Tick.mono_zero, one_smul]
    exact congrArg Chord.profile neat.base
  rw [cp.profile]
  change (d.bend 0).profile + (1 : ℝ) • d.impulse - _ = _
  rw [e, one_smul, add_sub_cancel_left]

theorem done : Mock.Done v K d.u d.m (d.result r) where
  approx := h.pin_output.approx
  pins := h.pin_any
  slots t := by evrw [h.positions]; exact h.toGood.settle.slot_drift t
  slot_change t a := by evrw [h.positions]; exact slice (h.toGood.settle.slot_change t a)
  frozen := h.same_frozen
  ice := h.same_ice
  cores := h.cores
  change _ hx := h.change ⟨h.ground, hx⟩
  split := h.split
  eik _ := h.eik
  upper := by
    have hs := h.ground.deck.sound
    obtain ⟨δ, pos, ok⟩ := hs.cove_ball hs.tail_pos
    refine ⟨j.D.upper - 1/2, by linarith only, δ, pos, fun _ hx => ?_⟩
    have hw := hx.mono fun hx => lip h.ground (ok _ hx.2.1) hx.1 hx.2.2
    exact (h.lip_gain ⟨h.ground, hx.mono And.left⟩ hw).lower (by unfold long; norm_cast; omega)
  support ho := by
    evt [h.pulse ho, h.toGood.fire.support] with e f
    rw [e]; exact f
  msg x ho := by evrw [h.pulse ho]; exact h.toGood.fire.sym x

end Smart

end

theorem Smart.consistent {d d' : ℋ (Plan v true 0 K.val)} {r' : ℋ Cut}
    (h : Smart K d r) (h' : Smart K d' r') (ho : j.order ≠ 1) :
    Mock.Consistent v K d.u d'.u d.m d'.m (d.result r) (d'.result r') := by
  intro hu hf x
  have y : K.Negl (d.impulse x - d'.impulse x) :=
    h.toGood.input.consistent h.ground h.venue h.order h'.toGood.input hu hf x
  evrw [← h.pulse ho, ← h'.pulse ho] at y
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using y

omit [c.Ready]

lemma good_pin (hg : Ground j) (hv : v.Sound) (ho : 1 ≤ j.order)
    {u : ℋ (Harp j)} (hu : Harp.OK j K 0 u) {m : ℋ (Mock c)}
    (hm : Mock.Prepared v K true u Target.zero m) :
    Good K (v := v) (pin := true) (n := 0) ⟨u, Target.zero, m⟩ :=
  ⟨hg, hv, ho, ⟨0, le_rfl, div_pos hv.pos (by norm_num), hu⟩,
    null_target _ _, hm, by simp, by simp, by simp⟩

lemma good_probe (hg : Ground j) (hv : v.Sound) (ho : j.order = 1)
    {b : ℝ} (hb : 0 ≤ b) (hw : b < j.w / 8)
    {u : ℋ (Harp j)} (hu : Harp.OK j K b u) {m : ℋ (Mock c)}
    (hm : Mock.Quiet v K b u m) (n : ℕ) :
    Good K (v := v) (pin := false) (n := n) ⟨u, Target.zero, m⟩ :=
  ⟨hg, hv, ho.ge, ⟨b, hb, hw, hu⟩, null_target _ _, hm.toPrepared,
    fun _ => Ev.all rfl, fun _ => hm.primal_metric, fun _ =>
      Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr (hm.only z)⟩

end Stem
end

-- end internal

public section

namespace Mock
open Set Aug Tail ER Veil Wedge

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale} [c.Ready]

/-- Finish a single mock, including pinning. (Train application.) -/
theorem finish (hg : Ground j) (hv : v.Sound) (ho : 1 ≤ j.order)
    {u : ℋ (Harp j)} (hu : Harp.OK j K 0 u) {m : ℋ (Mock c)}
    (hm : Prepared v K true u Target.zero m) :
    ∃ p, Done v K u m p := /-impl-/ by
  obtain ⟨_, g⟩ := (Stem.good_pin hg hv ho hu hm).harvest
  exact ⟨_, g.done⟩

/-- Finish an internal family with internal output; messages consistent
modulo negligible. (Carve application.) -/
theorem batch {N : ℕ} (hg : Ground j) (hv : v.Sound) (ho : 8 ≤ j.order)
    (u : ℋ (X N → Harp j)) (m : ℋ (X N → Mock c))
    (h : ∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) →
      Harp.OK j K 0 (u z) ∧ Prepared v K true (u z) Target.zero (m z)) :
    ∃ p : ℋ (X N → Play c),
      (∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) → Done v K (u z) (m z) (p z)) ∧
      (∀ z z' : ℋ (X N), Ev (‖z‖ ≤ 1) → Ev (‖z'‖ ≤ 1) →
        Consistent v K (u z) (u z') (m z) (m z') (p z) (p z')) := /-impl-/ by
  let d : ℋ (X N → Stem.Plan v true 0 K.val) := fun z => ⟨u z, Target.zero, m z⟩
  obtain ⟨r, g⟩ := Stem.harvest d {z | ‖z‖ ≤ 1} fun z hz =>
    Stem.good_pin hg hv (by omega) (h z hz).1 (h z hz).2
  refine ⟨fun z => (d z).result r, fun z hz => (g z hz).done, fun z z' hz hz' => ?_⟩
  have w := (g z hz).consistent (g z' hz') (by omega)
  exact w

/-- Single quiet mock: probe with aligned derivative identified up to
negligible terms of tail order m. -/
theorem probe (hg : Ground j) (hv : v.Sound) (ho : j.order = 1)
    {b : ℝ} (hb : 0 ≤ b) (hw : b < j.w / 8)
    {u : ℋ (Harp j)} (hu : Harp.OK j K b u) {m : ℋ (Mock c)}
    (hm : Quiet v K b u m) (n : ℕ) :
    ∃ p : ℋ Probe, Probe.Good j K b p ∧ Probe.Plus j K n p ∧
      ∀ x : ℋ Pt, Ev (x ∈ j.arena) → ∀ d : ℝ,
        K.g.Sym ⊤ (p.h j - m.readback K.val) x (j.cost x) (K.val ^ d * j.ρ x ^ j.m) := /-impl-/ by
  obtain ⟨_, g⟩ := (Stem.good_probe hg hv ho hb hw hu hm n).harvest
  obtain ⟨p, h⟩ := g.launch
  have w := fun x => h.matched g hm (x := x)
  exact ⟨p, h.probe g hm, h.plus g, w⟩

end Mock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
