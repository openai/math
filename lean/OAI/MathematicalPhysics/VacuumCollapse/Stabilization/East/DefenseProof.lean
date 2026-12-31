module

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Germ
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB.Aperture
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Causal barrier on the expanding side

Isolate a closed region. Supply past propagation sets for points off
that region, starting at the forced-zero edge of the chamber. Two ways
to do so:

* take a cut in the overlap and use radial propagation,
* take the actual horizon cut and use that from the exterior one can see
  only the exterior, and only a finite time back (`Rise`).

Then, on a station with its channels inside the region, **every** whole-line
homogeneous solution of any of our causal machines vanishes off that
region. (Solutions throughout are in the chamber shop, with zero inflow;
regions and supports are understood relative to the pitch.) Similarly
inhomogeneous solutions whose forcing is inside.

## Relay across the barrier

The spectral data, including the neutral square, do not depend on
extensions across a causal barrier.

We work with **whole-line** solutions. A supported force on the
island has the property that every whole-line response is also
supported there (Island). Changing coefficients off-island
therefore has no effect on responses: on the island use Germ and the
fact that sensors are inside; off the island the equation is homogeneous
(on the shop) and the field vanishes, with its jets. This works for the
metric wave and both auxiliaries.

In particular the spectral past, the gap property, and (at a gap) the
mode fields and the action in reader coordinates transfer. We needn't
compare stable subspaces (or the spectral projection as a whole).

To see the square, make a secular-drift whole-line solution for the
resonant Hessian force on the neutral modes. The forcing is supported
on the island as well, by the same locality property applied to the
Hessian. Transfer this solution. The drift across one period is in
the common past; hence in *either* spectral system it must realize
the neutral quadratic. This is a variant on the argument identifying
spectral projections on supported inputs in Ho4.2.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.PB

section Island

abbrev deck := tube (pitch shop)

theorem allowed : Allowed 0.196 :=
  ⟨by norm_num, by norm_num⟩

theorem theater [PanelAPI] : Theater shop :=
  theaterE allowed

variable {W : Set (V 4)} {γ : ℕ} {u : U} {z : V 4}

structure Island (g : V 4 → Mat 4 4) (W : Set (V 4)) : Prop where
  closed : IsClosed W
  cone : ∀ z ∈ deck \ W, ∃ D B, z ∈ D ∧ D ⊆ deck \ W ∧
    D ∩ B ⊆ tube (closure (shop.inner 0)) ∧ PDE.Depends g D B

/-- Machine with propagator geometry off-island and senders ashore. -/
structure Protected {I : Type} [Fintype I] (r : ℝ) (l : Machine I) (W : Set (V 4)) : Prop where
  service : Service l shop r
  island : Island l.g W
  confined : Confined l W

def Shelved (W : Set (V 4)) {E : Type} [Zero E] (w : Ground E) : Prop :=
  ∀ z ∈ deck \ W, w.uncurry z = 0

namespace Protected

variable {I : Type} [Fintype I] {r : ℝ} {l : Machine I} (h : Protected r l W)
variable [PanelAPI] {w : Ground (I → ℝ)}
include h

open SmoothBranching.WJ Stabilization.Branching.WJ in
theorem vanish [PDE.FinitePropagation] (hw : w.Class 2 univ)
    (hs : ∀ t, shop.Safe t (w t))
    (he : Shelved W (l.raw w)) :
    Shelved W w := by
  intro z hz
  obtain ⟨D,B,hz,hD,hB,hd⟩ := h.island.cone _ hz
  -- Compare with zero, using the local differential equation.
  have e₂ : (0 : Ground (I → ℝ)).j2 = 0 := by simpa using Ground.j2_smul 0 w
  have e₁ : (0 : Ground (I → ℝ)).j1 = 0 := by simpa using Ground.j1_smul 0 w
  apply congrArg Prod.fst
    (a₁ := WJ.j1 w.uncurry z) (a₂ := WJ.j1 ((0 : Ground (I → ℝ)).uncurry) z)
  refine lc_unique (v := uncurry 0) (l := l.lc.uncurry) hd (fun _ _ => h.service.layout.good ..)
    (fun _ _ => h.service.lcd.continuousAt.continuousWithinAt) (fun _ _ => h.service.gcd)
    (fun _ _ => hw.at trivial) (fun _ _ => contDiffAt_const) ?_ ?_ hz
  · intro y hy
    have hem := h.service.homogeneous
      (h.confined.off (theater.central (hD hy).1) (hD hy).2) (he y (hD hy))
    rw [← uncurry_j2, hem, ← uncurry_j2, e₂]
    change 0 = (l.lc.uncurry y).resid 0
    rw [← LC.residL_apply, map_zero]
  · rw [← uncurry_j1, ← uncurry_j1, e₁]
    intro y hy
    exact congrArg Prod.fst (theater.jets_zero .univ hw (fun _ _ => hs _) trivial (hB hy))

omit h [PanelAPI] in
theorem cube_zero (hs : ∀ t, shop.Safe t (w t))
    (hw : Shelved W w) (hc : sp z ∈ cube) (hz : z ∉ W) :
    w.uncurry z = 0 := by
  by_cases hi : sp z ∈ shop.inner 0
  · exact hs _ _ hi
  · exact hw _ ⟨⟨⟨hc,subset_closure trivial⟩,hi⟩,hz⟩

theorem jets (hs : ∀ t, shop.Safe t (w t)) (hw : Shelved W w) :
    Shelved W w.j2 := by
  intro z hz
  have he : w.uncurry =ᶠ[𝓝 z] (0 : Ground (I → ℝ)).uncurry := by
    filter_upwards [continuous_sp.continuousAt.eventually (mem_interior_iff_mem_nhds.mp
      (theater.sub hz.1)), h.island.closed.isOpen_compl.mem_nhds hz.2] with y hy hy'
    exact cube_zero hs hw hy hy'
  have e₂ : (0 : Ground (I → ℝ)).j2 = 0 := by simpa using Ground.j2_smul 0 w
  rw [uncurry_j2, WJ.j2_congr he, ← uncurry_j2, e₂]
  rfl

theorem raw (hs : ∀ t, shop.Safe t (w t)) (hw : Shelved W w) :
    Shelved W (l.raw w) := by
  intro z hz
  have ha := sender_off (w := w) z (h.confined.off (theater.central hz.1) hz.2)
  have hj := h.jets hs hw z hz
  unfold uncurry at *
  rw [h.service.raw, ha, add_zero, hj, ← WJ.LC.residL_apply, map_zero]

end Protected

/-! ## Building barriers -/

variable [PanelAPI]

theorem deck_closed : IsClosed deck :=
  theater.compact.isClosed.preimage continuous_sp

open SmoothBranching.Lor in
theorem Island.of_rise {I : Type} [Fintype I] {r : ℝ} {l : Machine I}
    (h : Service l shop r) [Lor.LimitAPI] [Lor.PathCalc]
    (hr : Rise l.g (pitch shop) W)
    (hc : IsClosed W) :
    Island l.g (deck ∩ W) := by
  refine ⟨deck_closed.inter hc, fun z hz => ?_⟩
  have hn : z ∉ closure W := hc.closure_eq.symm ▸ fun hz' => hz.2 ⟨hz.1,hz'⟩
  obtain ⟨d,hd⟩ := hr z ⟨hz.1,hn⟩
  let a := z 0 - d - 1
  have past (y) (hy : Reach l.g (pitch shop) y z) : a < y 0 :=
    (sub_lt_self _ zero_lt_one).trans_le (sub_le_comm.mp (hd y hy).2)
  let B := Ha.PB.frame (pitch shop) a (z 0)
  have hz' : z ∈ B := ⟨hz.1,(past z (.refl hz.1)).le,le_rfl⟩
  refine ⟨{y | (Lor.ofSlice l.g).Causal B y z}, tube (closure (shop.inner 0)),
    Causal.refl hz', ?_, inter_subset_right, ?_⟩
  · intro y (hy : (Lor.ofSlice l.g).Causal B y z)
    exact ⟨hy.left_mem.1, fun hy' => (hd y (hy.mono inter_subset_left)).1 hy'.2⟩
  · refine .causal (compact_frame theater.compact)
      (fun _ _ => h.gcd.continuousAt.continuousWithinAt) (fun _ _ => h.sliced)
      (fun y hy => ?_)
    by_cases hi : sp y ∈ closure (shop.inner 0)
    · exact .inr hi
    · exact .inl (frame_step hy.left_mem (past y (hy.mono inter_subset_left))
        (theater.past h hy.left_mem.1 hi))

/-- The cut is on the inflow strip. -/
def front (r : ℝ) := {z : V 4 | r ≤ radF (sp z)}

omit [PanelAPI] in
theorem machine_g (s : Setup) :
    (machine γ (cell s u)).g = panelMet γ u := rfl

namespace Base

variable {θ : Turf} {P r : ℝ} {k : ℕ} {s : Setup} (h : Base θ γ P k s u)
include h

omit [PanelAPI] in
theorem locus_front (hi : r ≤ 0.138) : s.locus ⊆ front r :=
  fun _ hz => hi.trans (h.hall.studio.setup.supp hz).1.le

theorem locus_deck : s.locus ⊆ deck :=
  fun _ hz => (pitchE allowed).mpr
    ⟨(h.locus_front (by norm_num : (0.130 : ℝ) ≤ 0.138)) hz,
      (h.hall.studio.setup.supp hz).2.le.trans (by norm_num)⟩

variable [BaseAPI] [LabelAPI]

section
omit [PanelAPI]

theorem service :
    Service (machine γ (cell s u)) shop (precision k) :=
  let hh := h.frozen_ret le_rfl
  Service.of_station hh.est hh.fit

theorem protectedRet (g : Island (panelMet γ u) W) (hl : s.locus ⊆ W) :
    Protected (precision k) (machine γ (cell s u)) W :=
  ⟨h.service, g, fun i _ =>
    (Duty.delay_sender_subset ((clip γ).duty (s.expand 0) u) (s.expand 0) i).trans (by
      rw [s.expand_senders]; exact fun _ hz => hl (.inr hz))⟩

theorem protectedAux (g : Island (panelMet γ u) W) (hl : s.locus ⊆ W) (a : Aux) :
    Protected (precision k) (aux γ P s u a).m W :=
  ⟨Service.of_station (h.frozen_aux a).est (h.frozen_aux a).fit, by cases a <;> exact g,
    fun _ _ => a.senders.trans (fun _ hz => hl (.inr hz))⟩

end

variable [ClipAPI]

/-- Supply a horizon cut in the conformal geometry, which need match
the effective propagation metric only on the deck. -/
theorem rising [Lor.LimitAPI] [Lor.PathCalc]
    {g : V 4 → Mat 4 4} (he : EqOn (met u) g deck)
    (hc : IsClosed W) (hr : Rise g (pitch shop) W) :
    Island (panelMet γ u) (deck ∩ W) := by
  suffices Rise (panelMet γ u) (pitch shop) W by
    rw [← machine_g s] at this ⊢
    exact Island.of_rise h.service this hc
  intro z hz
  obtain ⟨d,hd⟩ := hr z hz
  refine ⟨d, fun y hy => hd y (Reach.widen hy (fun x hx v hv => ?_))⟩
  have hs : Safe γ (u.uncurry x) := h.ready _ _ trivial
  obtain ⟨c,hc,eq⟩ := conformal (ClipAPI.safe_good hs)
  rwa [panelMet, (ClipAPI.clips _).eq _ hs, eq, Cone.ofSlice_smul hc, Cone.scale_causal _ hc,
      he hx] at hv

theorem frontIsland (hi : r ≤ 0.138) :
    Island (panelMet γ u) (front r) := by
  refine ⟨isClosed_le continuous_const (continuous_radF.comp continuous_sp), ?_⟩
  intro z hz
  let b := radF (sp z)
  have hb : b < r := lt_of_not_ge hz.2
  have hf : EffluxE (panelMet γ u) 1 {r | 1 * r ∈ Icc 0.130 b} := by
    have t (y : V 4) (hy : 1 * radF (sp y) ∈ Icc 0.130 b) :=
      eff_panelE (σ := 1) h.ready (by exact fun _ _ => trivial)
        (r := radF (sp y)) (fun x hx => by
          rw [one_smul]
          apply h.hall.studio.rim
          rw [hx]
          rw [one_mul] at hy
          exact ⟨le_trans (by norm_num) hy.1, (hy.2.trans (hb.le.trans hi)).trans (by norm_num)⟩)
    exact ⟨fun _ hy => (t _ hy).sliced _ rfl, fun _ hy => (t _ hy).temporal _ rfl⟩
  have hp : Function.Periodic (panelMet γ u) (tx P 0) := by
    rw [← machine_g s]
    exact periodic_g (h.frozen_ret le_rfl).est.period
  have hg : Continuous (panelMet γ u) := by
    rw [← machine_g s]
    exact service_continuous h.service
  refine ⟨radialZoneE univ 0.130 b, _, ⟨trivial, ?_⟩, ?_, ?_,
    PanelAPI.depends_radialE isLowerSet_univ (zero_lt_one.trans_le h.one) hp one_ne_zero
      (fun hn => (by norm_num : ¬(0.130 : ℝ) ≤ 0) hn.1)
      hg.continuousOn hf⟩
  · rw [one_mul]
    exact ⟨((pitchE allowed).mp hz.1).1, le_rfl⟩
  · rintro y ⟨_,hy⟩
    rw [one_mul] at hy
    have hu := hy.2.trans_lt hb
    exact ⟨(pitchE allowed).mpr ⟨hy.1,(hu.le.trans hi).trans (by norm_num)⟩, not_le_of_gt hu⟩
  · rintro y ⟨_,(hy : 1 * radF (sp y) = _)⟩
    rw [one_mul] at hy
    refine (mem_closure_ballE (by norm_num) (by norm_num)).mpr ?_
    rw [torRadF_eq (mem_cube_of_radF (by rw [hy]; norm_num)), hy]

end Base
end Island

section Relay

variable {W : Set (V 4)} {P β : ℝ}

/-! ## Whole-line spectral data -/

section
variable {I : Type} [Fintype I]

structure Relay (r : ℝ) (W : Set (V 4)) (l m : Machine I) : Prop where
  left : Protected r l W
  right : Protected r m W
  raw (w) : SameOn W (l.raw w) (m.raw w)

variable {r : ℝ} {l m : Machine I}
variable {w f f' : Ground (I → ℝ)}

local notation "𝕃" => Stabilization.Return.mk l shop P β
local notation "𝕄" => Stabilization.Return.mk m shop P β

theorem Relay.symm (h : Relay r W l m) : Relay r W m l :=
  ⟨h.right,h.left,fun _ => (h.raw _).symm⟩

theorem fits (hw : (𝕃).Global 32 f w) : shop.FitsOn univ w :=
  fun _ _ => (Shop.state_mem.mp (hw.pair_mem _)).1

theorem safe (hw : (𝕃).Global 32 f w) (t) : shop.Safe t (w t) :=
  (fits hw _ trivial).1.2

theorem per (hw : (𝕃).Global 32 f w) : w.Per univ := by
  intro t _
  obtain ⟨_,hu⟩ := (hw t _ (lt_add_one t)).wave
  exact WS_per (Wave_iff.mp hu).2.1 _ (left_mem_Icc.mpr (lt_add_one t).le)

variable [RunAPI]

theorem Protected.raw_eq (h : Protected r l W) (hw : (𝕃).Global 32 f w) :
    l.raw w = f := by
  funext t x
  rw [← h.service.op_eq h.service.ready.window_univ hw.smooth trivial]
  exact (hw t _ (lt_add_one t)).eqn t (left_mem_Icc.mpr (lt_add_one t).le)
    (show x ∈ shop.out from trivial)

variable [PanelAPI] [PDE.FinitePropagation]

theorem Protected.shelved (h : Protected r l W) (hw : (𝕃).Global 32 f w) (hf : Shelved W f) :
    Shelved W w :=
  h.vanish hw.smooth (safe hw) (by rwa [h.raw_eq hw])

namespace Relay

variable (h : Relay r W l m)
include h

theorem send (hw : (𝕃).Global 32 f w)
    (hs : Shelved W f) (he : SameOn deck f f')
    (hf : (𝕄).Force 32 f') :
    (𝕄).Global 32 f' w := by
  have sh := h.right.raw (safe hw) (h.left.shelved hw hs)
  have eq : SameOn deck (m.raw w) f := by
    apply SameOn.of_eqOn
    intro z hz
    by_cases hi : z ∈ W
    · rw [← (h.raw w).eqOn hi, h.left.raw_eq hw]
    · exact (sh _ ⟨hz,hi⟩).trans (hs _ ⟨hz,hi⟩).symm
  intro a b hab
  obtain ⟨_,hf⟩ := hf a b hab
  have band := Shop.forceBall hf
  have sol := hw a b hab
  refine ⟨sol.wave, sol.fits, sol.smooth, fun t ht => ?_⟩
  change EqOn (m.op w t) _ _
  have hr := h.right.service
  rw [hr.op_eq hr.ready.window_univ hw.smooth trivial]
  refine theater.eqOn_out
    (hr.raw_per .univ hw.smooth (per hw) _ trivial) (WS_per band.ws _ ht)
    (hr.raw_safe theater.toStatic .univ hw.smooth (fits hw) trivial) (band.safe _ ht)
    (fun x hx => ?_)
  have hd : tx t x ∈ deck := by simpa [deck, tube]
  exact (eq hd).trans (he hd)

theorem homogeneous (hw : (𝕃).Global 32 0 w) : (𝕄).Global 32 0 w :=
  h.send hw (fun _ _ => rfl) (fun _ _ _ => rfl) .zero

variable [Stabilization.Return.API]
variable (hl : (Stabilization.Return.mk l shop P β).Base r) (hm : (Stabilization.Return.mk m shop P β).Base r)
include hl hm

theorem past_le : (𝕃).past ≤ (𝕄).past := by
  intro v hv
  obtain ⟨w,hw,hw'⟩ := hl.dynamics.glue.past_iff.mp hv
  exact hm.dynamics.glue.past_iff.mpr ⟨w,h.homogeneous hw,hw'⟩

theorem past : (𝕃).past = (𝕄).past :=
  (h.past_le hl hm).antisymm (h.symm.past_le hm hl)

theorem gap (hg : (𝕃).gap) : (𝕄).gap := by
  by_contra hn
  obtain ⟨w,hw,hw'⟩ := hm.dynamics.glue.path_iff.mp hn
  exact hl.dynamics.glue.path_iff.mpr ⟨w,h.symm.homogeneous hw,hw'⟩ hg

end Relay
end

/-! ## Comparing two stations -/

/-- Matching bases with a protected common region. -/
structure Matched (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ)
    (W : Set (V 4)) (s : Setup) (u : U) (s' : Setup) (u' : U) : Prop where
  left : Base θ γ P k s u
  right : Base θ γ P k s' u'
  island : Island (panelMet γ u) W
  island' : Island (panelMet γ u') W
  same : Germ W s u s' u'

variable {θ : Turf} {γ k d : ℕ} {s s' : Setup} {u u' : U} {R : Reader d}
variable [ClipAPI]

namespace Matched

theorem raw (γ : ℕ) (s : Setup) (u w : U) :
    (machine γ (cell s u)).raw w = (clip γ).deval (s.expand 0) u w := by
  funext t x
  rw [Machine.raw_simple_pb rfl rfl, Doctrine.deval_split _ ((ClipAPI.regular _).smooth _)]
  rfl

theorem rawAux (b : Base θ γ P k s u) (a) (w) :
    (aux γ P s u a).m.raw w = (s.expand 0).aux a u w :=
  funext fun _ => funext fun _ =>
    b.ready.windRaw (s := s.expand 0) (fun _ _ => trivial) _ _ _ trivial

variable (h : Matched θ γ P k W s u s' u')
include h
variable [BaseAPI] [LabelAPI]

theorem relayRet :
    Relay (precision k) W (machine γ (cell s u)) (machine γ (cell s' u')) :=
  ⟨h.left.protectedRet h.island h.same.locus,
    h.right.protectedRet h.island' h.same.symm.locus,
    fun w => by
      rw [raw, raw]
      exact h.same.deval 1 _ _⟩

theorem relayAux (a) :
    Relay (precision k) W (aux γ P s u a).m (aux γ P s' u' a).m :=
  ⟨h.left.protectedAux h.island h.same.locus a,
    h.right.protectedAux h.island' h.same.symm.locus a,
    fun w => by
      rw [rawAux h.left, rawAux h.right]
      exact h.same.aux 1 a _⟩

variable [RunAPI] [PanelAPI] [PDE.FinitePropagation] [Stabilization.Return.API]

theorem pastAux (a) :
    (aux γ P s u a).past = (aux γ P s' u' a).past :=
  (h.relayAux a).past (h.left.frozen_aux a).toBase (h.right.frozen_aux a).toBase

theorem stable (hl : East.Stable θ γ P k s u) :
    East.Stable θ γ P k s' u' :=
  ⟨h.right,h.right.armored_iff.mpr fun a => (h.pastAux a).symm.trans (hl.auxPast a)⟩

local notation "L" => ret γ P β s u
local notation "M" => ret γ P β s' u'

theorem past (hb : -0.1 ≤ β) : (L).past = (M).past :=
  h.relayRet.past (h.left.frozen_ret hb).toBase (h.right.frozen_ret hb).toBase

variable (hl : Frame θ γ P k s u β R)
include hl

theorem frame : Frame θ γ P k s' u' β R :=
  ⟨h.stable hl.toStable, hl.rate,
    h.relayRet.gap hl.frozen.toBase (h.right.frozen_ret hl.rate).toBase hl.gap,
    hl.reads.bound, h.past hl.rate ▸ hl.reads.bij⟩

omit h [ClipAPI] [LabelAPI] [RunAPI] [PanelAPI] [PDE.FinitePropagation] in
theorem read (x) :
    R (((L).mode R x).pair 0) = x := by
  rw [hl.facts.mode_pair, hl.facts.read_emb]

theorem mode (x) : (L).mode R x = (M).mode R x := by
  have ht : (M).twists ((L).auto R) ((L).mode R) := by
    intro a t
    rw [hl.facts.auto]
    exact hl.facts.mode_twists _ _
  have hg a : (M).Global 32 0 ((L).mode R a) :=
    h.relayRet.homogeneous ((hl.facts.mode_global a).of_le hl.frozen.toBase.high)
  have e := (h.frame hl).facts.identify hl.facts.grows ht hg x
  rwa [read hl] at e

omit h [ClipAPI] [LabelAPI] [RunAPI] [PanelAPI] [PDE.FinitePropagation] in
theorem read_action (x) :
    R (((L).mode R x).pair P) = (L).action R x := by
  have e := hl.facts.mode_twists.pair x 0
  rw [zero_add] at e
  change ((L).mode R x).pair P = _ at e
  rw [e, read hl]

theorem action : (L).action R = (M).action R := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← read_action hl, h.mode hl, read_action (h.frame hl)]

end Matched

/-! ## The neutral square -/

def source (γ : ℕ) (P β : ℝ) (s : Setup) (u : U) (R : Reader d) (x y : V d) : U :=
  (cell s u).force2 γ ((ret γ P β s u).mode R x) ((ret γ P β s u).mode R y)

variable [BaseAPI] [Stabilization.Return.API]
local notation "L" => ret γ P β s u
local notation "M" => ret γ P β s' u'

variable [LabelAPI] [PanelAPI] [PDE.FinitePropagation] [RunAPI]
variable [Taylor.API]

omit [ClipAPI] in
theorem shelved_source (hl : Frame θ γ P k s u β R)
    (g : Island (panelMet γ u) W) (hs : s.locus ⊆ W)
    (x y : V d) :
    Shelved W (source γ P β s u R x y) := by
  have hw := (hl.facts.mode_global x).of_le hl.frozen.toBase.high
  have hp := hl.protectedRet g hs
  intro z hz
  have hj := hp.jets (safe hw) (hp.shelved hw (fun _ _ => rfl)) z hz
  have ho : Taylor.Off (s.expand 0) (z 0) (sp z) := by
    apply Taylor.Off.of_notMem (theater.central hz.1)
    rw [tx_sp, s.expand_senders]
    exact fun h => hz.2 (hs (.inr h))
  change (-1/2:ℝ) • (clip γ).d2eval (s.expand 0) u
    ((L).mode R x) ((L).mode R y) (z 0) (sp z) = 0
  rw [(Taylor.API.wave γ).off2 ho u (.inl hj), smul_zero]

namespace Matched

variable (h : Matched θ γ P k W s u s' u')
variable (hl : Frame θ γ P k s u β R)
include h hl

theorem same_source (x y : V d) :
    SameOn deck (source γ P β s u R x y) (source γ P β s' u' R x y) := by
  apply SameOn.of_eqOn
  intro z hz
  by_cases hi : z ∈ W
  · rw [source, source, ← h.mode hl x, ← h.mode hl y]
    exact congrArg ((-1/2:ℝ) • ·) ((h.same.d2eval 1 _ _ _).eqOn hi)
  · rw [shelved_source hl h.island h.same.locus x y z ⟨hz,hi⟩,
      shelved_source (h.frame hl) h.island' h.same.symm.locus x y z ⟨hz,hi⟩]

theorem square [Square.API] (hb : β ≤ 0) (hn : (L).action R = 1) :
    (cell s u).square γ P β R = (cell s' u').square γ P β R := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  have hr := h.frame hl
  have hn' : (M).action R = 1 := by rw [← h.action hl]; exact hn
  have l := hl.packet.facts.neutral hb hn
  have r := hr.packet.facts.neutral hb hn'
  obtain ⟨w,hw,he⟩ := l.shift x y
  have hw' := h.relayRet.send (hw.of_le l.high)
    (shelved_source hl h.island h.same.locus x y) (h.same_source hl x y) (r.force x y)
  refine (r.recover x y hw' ?_).symm
  exact he.trans (congrArg (w + ·) (h.mode hl _))

end Matched
end Relay

/-! ## Using the barrier -/

def buffer := {z | 0.136 < radF (sp z)}

theorem buffer_open : IsOpen buffer :=
  isOpen_lt continuous_const (continuous_radF.comp continuous_sp)
theorem buffer_sub : front 0.138 ⊆ buffer :=
  fun _ hz => lt_of_lt_of_le (by norm_num : (0.136 : ℝ) < 0.138) hz

variable [BaseAPI] [ClipAPI] [LabelAPI] [PanelAPI]
variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s s' : Setup} {u u' : U}

theorem matched_front (hl : Base θ γ P k s u) (hr : Base θ γ P k s' u')
    (g : s.locus ⊆ front 0.138 → Germ (front 0.138) s u s' u') :
    Matched θ γ P k (front 0.138) s u s' u' :=
  ⟨hl,hr,hl.frontIsland le_rfl,hr.frontIsland le_rfl,g (hl.locus_front le_rfl)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
