module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound.RatesAndNormalizations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cross
public import OAI.Analysis.AsymptoticField.MatrixNorm

/-! # Frames and basic geometry for the RR packet

Continue with one ray (frequencies, routing, rates and hence choice
of principal symbol algebra and construction of the normalized
chart) as in Ray. The frames along this ray are real and seen on
this one base path. Read them as principal symbols. Use Wrapper's
aperture calculus and bridge from the frozen apron to automatically
obtain the layer update identities for this stack.

* Passage setup `Warp`/`Ferry`.
* Common frames, exact layer relations (`Ferry.bridge`,
  `Ferry.stage`), near-final-node comparison to actual coefficients.
* Basic geometry on fibers of the packet. Early and Breeze tests,
  planarity, Light test, fast-slot criterion.

We leave only the strong-slot or ticket criteria for the leaf;
see Ballast.Stability, which will then invoke the result in Trip.

## Setup

The checked geometry may be through a longer watch (for the early
skim). We keep the same sector panel for both.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Sound

open Analysis.AsymptoticField Set PressureFeedback FinalInsertion Master Relay Wrapper Principal
open Matrix
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast ShearAmplifier.Estimates
open NonlinearStack

variable [Scale] [p : Params]
variable {g : Deck} {w : World Index} {r : RateParameters}

/-- One ray through a cast: actual deck; originating panel (possibly a longer
watch); and recast flight on the prism of the deck (coefficients
agreeing with the panel on the recast watch). Supplies the
geometric data needed for the principal certification on the ray. -/
structure Warp (g : Deck) (w : World Index) (r : RateParameters) where
  s : Score w 16
  f : Flight w 16
  b : ℝ
  stop : 𝓡
  turn : 𝓡
  P : Panel
  issue : r.Issued
  location : r.x ∈ g.lanes
  end_le : g.stop ≤ stop
  label : r.x ∈ w.W
  floor : Floor r.e g b g.stop s f
  center : f.CenterFacts s probe
  check : P.Checked ⟨g.start, stop⟩ turn r.dir r.slope (r.e.focus (r.x 2))
  F (n θ) : EqOn (P.F n θ) ((panel f r.x).F n θ) g.span
  B (n θ) : EqOn (P.B n θ) ((panel f r.x).B n θ) g.span
  near (t) (ht : t ∈ g.span) (θ) :
    ‖g.F (t, r.x, θ) - P.F 17 θ t‖ ≤ exp (-p.B 813) ∧
    ‖g.B (t, r.x, θ) - P.B 17 θ t‖ ≤ exp (-p.B 813)

/-- Restriction to this label point. -/
abbrev path (w : World Index) (r : RateParameters) (a : w.Sym) (t : 𝓡) (θ : Relay.Ang) :=
  a (w.here (t, r.x, θ))

namespace Warp

variable (z : Warp g w r)

/-- Longer watch. -/
def watch : Watch := ⟨g.start, z.stop⟩

lemma wave (i θ) {t} (ht : t ∈ w.U) :
    w.pathV (r.x, θ) (z.s.wave i) t = Master.pitch i • r.grad i :=
  (z.floor.normal z.location i θ ht).trans (z.issue.lane i).symm

lemma extend : g.span ⊆ z.watch.span :=
  Icc_subset_Icc_right z.end_le

/-- Late times (within the longer watch, this is `hot`). -/
abbrev late := Ioi z.turn

abbrev hot := Panel.hot z.watch z.turn

lemma heat : g.span ∩ z.late ⊆ z.hot := inter_subset_inter_left _ z.extend

include z

lemma site {t} (ht : t ∈ g.span) (θ : Relay.Ang) : (t, r.x, θ) ∈ w.S :=
  ⟨z.floor.board.span ht, z.label, trivial⟩

/-- An apron symbol restricts to a regular symbol of the appropriate
rates (so it may be emitted into the algebra). -/
lemma eligible {l} (hl : Rates l) (a : w.Sym) :
    Eligible g l (fun t θ => (path w r a t θ : 𝓒)) := by
  have hf := (z.floor.world.nice a).ofReal
  refine ⟨hf.reg.ni.comp (.prod (.fst .id) (.prod (.const _) (.snd .id)))
    (fun _ h => z.site h.1 _), ?_, ?_, ?_⟩
  · exact fun _ ht => hf.reg.comp (.prod (.const _) (.prod (.const _) .id))
      (fun _ _ => z.site ht _)
  · refine hf.jet.imp fun _ j t ht θ => (j _ (z.site ht θ)).comp
      (f := fun η => (t, r.x, η)) ?_
    let L : Relay.Ang →L[𝓡] Relay.Pt :=
      (0 : _ →L[𝓡] 𝓡).prod ((0 : _ →L[𝓡] AsymptoticVector3).prod (.id ..))
    rw [z.floor.dirs]
    simpa [L] using PositiveOrderJetBound.affine (x := θ) L (t, r.x, 0) Deck.zero_mem_cap
      (hl.subset z.b vert)
  · intro t ht i θ
    simpa [path, axis, SymbolAlgebra.ea] using hf.loops i _ (z.site ht θ)

/-- Frames of this packet (via panel nodes) ignore probe
angle on this watch. Needed because the actual stability test
uses probe angle zero in the coefficients. -/
lemma quiet (n θ) {t} (ht : t ∈ g.span) :
    z.P.F n (fix θ) t = z.P.F n θ t ∧ z.P.B n (fix θ) t = z.P.B n θ t := by
  rw [z.F n _ ht, z.F n _ ht, z.B n _ ht, z.B n _ ht]
  have quiet {M} (hM : DifferentialLayer.MPred (SymbolAlgebra.A.Indep probe) M) :
      w.pathM (r.x, fix θ) M t = w.pathM (r.x, θ) M t := by
    refine Matrix.ext fun i j => z.floor.world.eq_of_indep (z.site ht θ) fun k hk => ?_
    have : k = probe := by_contra fun a => hk (Function.update_of_ne a _ _)
    exact this.symm ▸ hM i j
  have m := z.center.F_quiet n
  exact ⟨quiet m.1, quiet ((z.floor.ready.solo.ok.indep_inv 0 probe).beta m)⟩

end Warp

/-- If needed, the trip is one for which we have a final slot ticket
at this probe mode (demand it at all moderate vertical shifts).
Recall the ticket may have to be granted on shorter watches. -/
def Sail (z : Warp g w r) (d : Trip g) : Prop :=
  ∀ {G B}, Tuned z.watch r.dir (r.e.focus (r.x 2)) G B →
    r.m ≠ 0 → ∀ ρ, ‖ρ‖ ≤ ShearAmplifier.cap 796.75 →
    Tine g.toWatch (Vertical.wave r.dir) (twist r.dir r.m ρ) G B d.w d.δ

/-- For chosen discount and weight (in d), rates (in r), algebra
(in R), frozen flight and panel (in z): principal algebra realizes
these rates and this trip, and a final-slot ticket is available for
our trip and ray if needed. -/
structure Ferry (z : Warp g w r) (d : Trip g) (R : Realm g.span Relay.Index) : Prop extends
    land : Terrain d r.rate R where
  sail : Sail z d

/-! ## Emit symbols

We only need to get into the principal algebra along one short
physical path. The peg set is a singleton; every real apron
symbol can be read on this base.
-/

namespace Ferry

variable {z : Warp g w r} {d : Trip g} {R : Realm g.span Relay.Index}
variable (h : Ferry z d R)

/-- One real peg; path through all times in this watch. -/
def base : Base R Unit where
  I := g.span
  interval := ordConnected_Icc
  path _ := d.clip
  ni _ := R.tests d.tube (by rw [h.tube]; rfl)
  ext e := Realm.A.ext fun x θ => d.clip_coe x ▸ e () _ x.prop θ

/-- Certificate for transferring rates along the peg path to
principal motion (integrated identities along all tubes). Here
just FTC, because our only tube takes exactly that path. -/
lemma tests : h.base.TestsMoves := by
  intro a b rate T hT t ht θ
  rw [h.tube] at hT
  obtain rfl : T = d.tube := hT
  simp only [Trip.tube, one_mul]
  exact rate.ftc d.start ht () θ

/-- Read along the peg path through this fixed label point. -/
def emit (a : w.Sym) := (h.write _ (z.eligible h.rates a)).choose

lemma eval_emit (a : w.Sym) {t} (ht : t ∈ g.span) (θ : Relay.Ang) :
    R.eval (d.clip t) θ (h.emit a) = path w r a t θ :=
  (h.write _ (z.eligible h.rates a)).choose_spec t ht θ

/-! ## Cross through the watch

The two worlds are the real apron flight (the cast one) and
the principal terrain symbols. We use their common real angle
behavior at our fixed label point.
-/

section

/-- Cross from the floor's frozen flight to a stack for Principal.

On the apron side we use the deformation pair at every node
(with its given "derivative", not necessarily the time
derivative) and the velocities updating slots; on the principal
side only those frames need to be defined here (as symbols).
With one peg, access at this label point is enough.

We also provide effective angles (`tick`). Use `lead` except in
the weak slot 1 (two angles), where we use the tick of the cup.
In particular use lead even in the final slot (the probe angle is
present on the apron side, but treated as passive by the principal
slot). -/
def bridge : PhaseCrossingData R Unit w 16 where
  base := h.base
  label _ := r.x
  peg _ := ()
  s := z.s
  f := z.f.F
  v := z.f.v
  F n := (z.f.F n).1.map h.emit
  D n := (z.f.F n).2.map h.emit
  tick j := if j = 1 then (z.f.cup j).tick else lead j
  k _ := r.k

abbrev stack := h.bridge.stack

variable {j : Fin 17}

lemma alone (ne : j ≠ 1) : h.bridge.tick j = lead j := ite_eq_right ne

lemma single (ne : j ≠ 1) : h.bridge.Single j :=
  fun _ hi => (lead_only ne (h.lev ▸ hi)).trans (h.alone ne).symm

lemma tick (j) : R.lev (h.bridge.tick j) = j.val + 2 := by
  rw [h.lev]
  by_cases ne : j ≠ 1
  · rw [h.alone ne, level_lead]
  obtain rfl := not_ne_iff.mp ne
  change level (z.f.cup 1).tick = _
  have eq := (z.floor.ready.path.cup 1).tick
  rw [z.floor.slot] at eq
  exact level_three.mpr eq

include h in
lemma real_slot {i} (hi : R.lev i = j.val + 2) : slot i = j :=
  (real_iff.mp (h.lev ▸ hi)).2

lemma lead_mask (ne : j ≠ 1) (θ) : h.bridge.Mask j () θ (r.k (lead j)) := by
  rw [← h.alone ne]
  exact (h.single ne).mask (h.tick j) () θ

/-- We have aperture masks on every slot. These must cover all
slot angles, including both angles of slot 1, but don't need
to include variations of the probe. -/
lemma mask (j θ) : ∃ k, h.bridge.Mask j () θ k := by
  by_cases ne : j ≠ 1
  · exact ⟨_, h.lead_mask ne θ⟩
  obtain rfl := not_ne_iff.mp ne
  let site := (r.x, θ)
  have sub {a} (ha : a ∈ PhaseCrossingData.circle R 3 0) : z.s.Here 1 a := fun i hi =>
    ha i fun e => hi (by rw [z.floor.slot]; exact h.real_slot e)
  -- Current principal aperture is also an aperture for the score,
  -- so test activity in the cup, and get its effective character.
  by_cases g : z.s.Active 1 site
  · obtain ⟨μ, m, gate, _⟩ := ((z.floor.ready.path.cup 1).here z.label g).character
    exact ⟨_, .inl ⟨μ, m, rfl, fun a ha e => .inr (gate a (sub ha) e)⟩⟩
  · exact ⟨0, .inr fun a ha => .inr (of_not_not fun n => g ⟨a, sub ha, n⟩)⟩

lemma rdF (n) : h.bridge.ReadsM (h.bridge.F n) (z.f.F n).1 :=
  fun _ _ _ _ ht _ => h.eval_emit _ ht _

lemma rdD (n) : h.bridge.ReadsM (h.bridge.D n) (z.f.F n).2 :=
  fun _ _ _ _ ht _ => h.eval_emit _ ht _

variable [Separated p]

/-- Bridge requirements including aperture masks, quiet probe
angle in the frozen data, relative slope normalization,
and apron layer relations. -/
lemma ok : h.bridge.OK (r.packet R) where
  score := z.floor.ready.solo.ok
  frozen := ⟨z.center.F, fun j => (z.center.X j).1, z.center.child⟩
  label _ := z.label
  times := z.floor.board.span
  tests := h.tests
  lift x := by
    intro a b θ β hab
    rw [← d.clip_coe x]
    exact hab x x.prop
  F := h.rdF
  D := h.rdD
  det n _ _ _ _ := by
    apply Filter.Eventually.of_forall
    intro _
    rw [← SymbolAlgebra.A.det_apply]
    change (z.f.F n).1.det _ = _
    rw [z.center.det]
    simp
  count := h.n
  level i := by
    rw [h.lev]
    change _ → _ = (z.s.slot i).val + 2
    rw [z.floor.slot]
    exact fun hi => real_level (mt level_zero.mpr hi)
  tick := h.tick
  quiet i hi e θ u := by
    obtain rfl : i = probe := level_zero.mp (h.lev ▸ hi)
    change (r.x, θ) ∈ z.s.gate (z.s.slot probe) _
    rw [z.floor.ready.solo.last, Realm.smul_axis]
    exact z.floor.ready.solo.quiet _ z.label _
  mask j _ θ := h.mask j θ
  packet _ t _ θ i _ c := congrFun (r.ve_k R (d.clip t) θ i) c
  slopes j e := by
    refine ⟨r.scale j, r.scale_ne j, fun i hi t ht θ => ?_⟩
    exact (z.wave i θ ht).trans
      (by rw [← h.real_slot hi]; exact (r.pay i).symm)

end

/-! ### Evaluation, completing the principal stage -/

section

omit [Params] in
/-- Frames of real type automatically meet the sector condition. -/
lemma sector (A : AsymptoticMatrix3) : Sector (cMat A) := by
  have real (M : AsymptoticMatrix3) : (cMat M)ᴴ = (cMat M)ᵀ := by ext; simp [cMat_apply]
  have gram (v) :
      star v ⬝ᵥ ((cMat A)ᵀ * cMat A) *ᵥ v = star (cMat A *ᵥ v) ⬝ᵥ (cMat A *ᵥ v) := by
    rw [star_mulVec, real, ← mulVec_mulVec, dotProduct_mulVec]
  constructor
  · intro a; rw [gram]; exact star_dot_nonneg _
  · intro a; rw [gram, star_dot_norm]
  · rw [← cMat_adj, ← cMat_transpose]
    intro d hd
    dsimp only
    rw [← star_dot_norm, star_mulVec, real, hd, vecMul_transpose]
    exact norm_cre_le _

lemma rdB (n) : h.bridge.ReadsM (h.bridge.frame n).B (DifferentialLayer.beta (z.f.F n)) :=
  PhaseCrossingData.ReadsM.iff.mpr fun e t ht θ => by
    rw [PhaseCrossingData.frame_B (PhaseCrossingData.ReadsM.iff.mp (h.rdF n) e _ ht _)
      (PhaseCrossingData.ReadsM.iff.mp (h.rdD n) e _ ht _)]
    exact congrArg cMat (w.path_beta (r.x, θ) (z.f.F n) t).symm

/-! At any node the packet frames and pulled skew agree with the
panel. Thus paid. -/

lemma frameF (n t θ) :
    R.me t θ (h.bridge.F n) = cMat (z.P.F n θ t) := by
  rw [z.F n θ t.prop]
  exact (congrArg (fun x => R.me x θ (h.bridge.F n)) (d.clip_coe t).symm).trans
    (PhaseCrossingData.ReadsM.iff.mp (h.rdF n) () t t.prop θ)

lemma frameB (n t θ) :
    R.me t θ (h.bridge.frame n).B = cMat (z.P.B n θ t) := by
  rw [z.B n θ t.prop]
  exact (congrArg (fun x => R.me x θ (h.bridge.frame n).B) (d.clip_coe t).symm).trans
    (PhaseCrossingData.ReadsM.iff.mp (h.rdB n) () t t.prop θ)

variable [Separated p]

lemma paid : h.bridge.Paid (r.packet R) := by
  have pay : ShearAmplifier.cap 811.8 ≤ RateParameters.cost := by tfast
  constructor
  · intro n t θ
    rw [h.frameF, norm_cMat]; exact (z.check.cost n θ _ (z.extend t.prop)).1.trans pay
  · intro n t θ
    rw [h.frameB, norm_cMat]; exact (z.check.cost n θ _ (z.extend t.prop)).2.trans pay
  · intro n t θ
    rw [h.frameF]; exact sector _

include h in
lemma ready : (r.chart R).Ready :=
  z.issue.ready h.land

/-- Therefore the whole packet has a consistent stage (layer
relations). All active levels, not just the leaf. -/
lemma stage : (r.packet R).Stage h.stack :=
  h.ok.stage h.paid h.ready.valid r.route.leaf

end

/-! ### Node readings; actual-to-leading -/

section

variable {t : 𝓡}

lemma nodeF (q) (ht : t ∈ g.span) (θ) :
    R.me (d.clip t) θ (h.stack.N q).F = cMat (z.P.F (index 16 q) θ t) := by
  rw [← d.coe_clip ht, d.clip_coe]
  exact h.frameF _ _ _

lemma nodeB (q) (ht : t ∈ g.span) (θ) :
    R.me (d.clip t) θ (h.stack.N q).B = cMat (z.P.B (index 16 q) θ t) := by
  rw [← d.coe_clip ht, d.clip_coe]
  exact h.frameB _ _ _

lemma nodeG (q) (ht : t ∈ g.span) (θ) :
    R.me (d.clip t) θ (h.stack.N q).G = cMat (z.P.G (index 16 q) θ t) := by
  rw [Frame.G, map_mul, Realm.me_transpose, h.nodeF q ht, Panel.G,
    map_mul, cMat_transpose]

lemma nodeC (q) (ht : t ∈ g.span) (θ) :
    R.me (d.clip t) θ (h.stack.N q).C = cMat (z.P.K (index 16 q) θ t) := by
  rw [Frame.C, Realm.me_transpose, Realm.me_adjugate, h.nodeF q ht, Panel.K,
    cMat_transpose, cMat_adj]

variable [Separated p]

private lemma metric {A B : AsymptoticMatrix3} (low : ‖B‖ ≤ ShearAmplifier.cap 811.8)
    (near : ‖A - B‖ ≤ exp (-p.B 813)) :
    ‖Aᵀ * A - Bᵀ * B‖ ≤ (ShearAmplifier.cap 812)⁻¹ := by
  have high : ‖A‖ ≤ ShearAmplifier.cap 811.8 := by
    rw [← sub_add_cancel A B]
    trop [low, near]
  rw [← sub_add_sub_cancel _ (Bᵀ * A), ← sub_mul, ← transpose_sub, ← mul_sub]
  trop [low, near, high]

/-- Actual test coefficients close to final principal
node coefficients as needed for `Loaded`. -/
lemma near (ht : t ∈ g.span) (θ) :
    let n := h.stack.N R.n
    let F := g.F (t, r.x, fix θ)
    ‖cMat (Fᵀ * F) - R.me (d.clip t) θ n.G‖ ≤ (ShearAmplifier.cap 812)⁻¹ ∧
    ‖cMat (g.B (t, r.x, fix θ)) - R.me (d.clip t) θ n.B‖ ≤ (ShearAmplifier.cap 812)⁻¹ := by
  dsimp only
  rw [h.nodeG _ ht, h.nodeB _ ht, ← map_sub, ← map_sub, norm_cMat, norm_cMat,
    h.n, show index 16 19 = 17 from rfl]
  have k := z.near _ ht (fix θ)
  have a := z.quiet 17 θ ht
  rw [a.1, a.2] at k
  exact ⟨metric (z.check.cost 17 θ _ (z.extend ht)).1 k.1, k.2.trans (by tfast)⟩

end

/-! ## Basic geometry on fibers

* Early on all nodes.
* Late submotions.
* Every vorticity matrix is axial; we verify the plane condition
  in the same way for all slots, even the weak one with two angles.
-/

variable {q : ℕ}

/-- Fiber at slot q of our packet. -/
abbrev Crew (_h : Ferry z d R) (q : ℕ) := Fiber (r.packet R) q d.tube

abbrev Leaf := h.Crew (r.packet R).b

variable (f : h.Crew q) {t : 𝓡}

/-- Identify fiber evaluation for reading node coefficients. -/
lemma on_tube (f : Fiber (r.packet R) q d.tube) : f.me = fun t => R.me (d.clip t) := rfl

section

variable [Separated p]

lemma wind : RateParameters.wind ∈ Ioc 1 (r.packet R).C := by
  change _ ∈ Ioc _ RateParameters.cost
  constructor <;> tfast

/-- Early weight, for all nodes. -/
lemma early (a) : f.Early (h.stack.N a) z.late := by
  obtain ⟨δ, pos, w, c⟩ := z.check.early
  refine ⟨fun _ _ cold _ hu hotter => cold (lt_of_lt_of_le hotter hu.2),
    δ, pos, w, fun t ht cold => ?_⟩
  obtain ⟨⟨lo, hi⟩, k⟩ := c t ⟨z.extend ht, le_of_not_gt cold⟩
  refine ⟨⟨lo, hi.trans (by tfast : _ ≤ RateParameters.cost)⟩, fun u hu θ _ => ?_⟩
  have m : u ∈ g.span := ⟨hu.1, hu.2.trans ht.2⟩
  rw [on_tube f, h.nodeC a ht, h.nodeB a ht, h.nodeC a m, ← cMat_transpose, ← map_mul, ← map_mul,
    norm_cMat, mul_div_assoc]
  exact k _ _ _ hu

/-- Late wind bounds (between times for submotion;
single-time for vorticity). -/
lemma breeze (a) : Breeze f (h.stack.N a) z.late RateParameters.wind := by
  have l : ShearAmplifier.cap 724 ≤ RateParameters.wind := by tfast
  constructor
  · intro t ht u hu θ _
    rw [on_tube f, h.nodeF a ht.1, h.nodeC a hu.1, ← cMat_transpose, ← map_mul, norm_cMat,
      Panel.K, transpose_transpose, ← inv_of_det_one (z.check.det _ _ _ (z.extend hu.1))]
    exact (z.check.travels _ _ _ (z.heat ht) _ (z.heat hu)).trans l
  · intro t ht θ _
    rw [on_tube f, h.nodeC a ht.1, h.nodeB a ht.1, ← cMat_transpose, ← map_mul, ← map_mul,
      norm_cMat]
    exact (z.check.curl _ _ _ (z.heat ht)).trans l

end

/-! ### Axial geometry -/

/-- Every node: vorticity along common transverse direction. -/
lemma axial (a) (ht : t ∈ g.span) (θ) :
    ∃ c : 𝓒, f.me t θ (h.stack.N a).B = crossHat (c • cVec r.transverse) := by
  obtain ⟨skew, zero⟩ := z.check.axial (index 16 a) θ t (z.extend ht)
  rw [on_tube f, h.nodeB a ht]
  refine exists_crossHat_smul ?_ ?_ ?_
  · rw [← cMat_transpose, skew, map_neg]
  · rw [← norm_pos_iff, norm_cVec, norm_pos_iff]
    exact z.issue.transverse_ne
  · change _ *ᵥ r.transverse = 0 at zero
    rw [← cVec_mulVec, zero, map_zero]

lemma shift (f : Fiber (r.packet R) q d.tube) : f.xi = cVec (r.shift q) :=
  r.ve_xi R _ _ _

/-- This axial line annihilates every gradient of the principal slot. -/
lemma kills (t) (c : 𝓒) : f.Kills t (c • cVec r.transverse) := by
  intro θ _ a _
  let p := r.packet R
  have eq : (Principal.grad (p.D₀ q) a) = ∑ i ∈ R.slot q, R.d i a • p.k i := by
    funext j
    simp [Principal.grad, Packet.D₀_apply, mul_comm]
  change _ ⬝ᵥ R.ve (d.clip t) θ (Principal.grad (p.D q) a) = 0
  rw [smul_dotProduct]
  refine smul_eq_zero_of_right _ ?_
  rw [Packet.grad_split, eq, map_add, map_sum, map_smul, Realm.ve_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_sum]
  unfold p
  rw [r.ve_xi, cVec_dot, z.issue.orthogonal_shift, map_zero, smul_zero, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Realm.ve_smul, r.ve_k, dotProduct_smul, cVec_dot, RateParameters.k, dotProduct_smul,
    z.issue.orthogonal, smul_zero, map_zero, smul_zero]

variable [Separated p]

/-- Parent vorticity vector, read fixed at the center of the fiber,
annihilates the slot gradient (no error). -/
lemma planar : f.Planar h.stack := by
  intro t ht
  obtain ⟨c, eq⟩ := h.axial f q ht f.center
  refine ⟨_, h.kills f t c, ?_⟩
  rw [eq, sub_self, norm_zero]
  have : 0 < (r.packet R).C := one_pos.trans h.ready.valid.price
  positivity

/-- Similarly, at any node, any angle: on any plane tangent
to the leaf frequency shift the pulled axial form vanishes. -/
lemma plan (f : h.Leaf) (i) : Plan f (h.stack.N i) z.late := by
  intro t ht θ _ a b ha hb
  obtain ⟨c, eq⟩ := h.axial f i ht.1 θ
  rw [eq, crossHat_mulVec]
  refine triple_tangent _ _ _ _ (f.xi_ne h.ready.valid) ha ?_ hb
  rw [shift, dotProduct_smul, dotProduct_comm, cVec_dot, z.issue.orthogonal_shift,
    map_zero, smul_zero]

/-! ### Weak or slim fibers -/

/-- Weak fiber criterion via smallness of parent-child vorticity
increment, measured in child units even between times. -/
lemma weak (pos : 1 ≤ q) {δ : ℝ} (small : δ ∈ Ioo (0 : ℝ) 1)
    (low : let i := index 16 (q + 1); let j := index 16 q
           ∀ θ ∈ f.circle, ∀ t ∈ z.hot, ∀ u ∈ z.hot, u ≤ t →
             ‖z.P.K i θ t * (z.P.B i θ t - z.P.B j θ t) * (z.P.K i θ u)ᵀ‖ ≤ δ) :
    f.Weak (h.stack.N (q + 1)) := by
  refine ⟨z.late, h.early f _, δ, small, fun t ht => ?_⟩
  obtain ⟨c, eq⟩ := h.axial f q ht.1 f.center
  refine ⟨_, h.kills f t c, fun u hu θ hθ => ?_⟩
  have k : u ∈ g.span := ⟨hu.1.1, hu.1.2.trans ht.1.2⟩
  -- Parent independent of angle on the fiber; subtract its common axial field.
  rw [← eq, ← f.matrix (h.ok.node h.paid pos).freeB hθ, on_tube f,
    h.nodeC _ ht.1, h.nodeC _ k, h.nodeB _ ht.1, h.nodeB _ ht.1,
    ← map_sub, ← cMat_transpose, ← map_mul, ← map_mul, norm_cMat]
  exact low θ hθ t (z.heat ht) u (z.heat ⟨k, hu.2⟩) hu.1.2

lemma dummy (one : q = 1) : f.Weak (h.stack.N (q + 1)) := by
  subst q
  obtain ⟨δ, lo, hi⟩ := exists_between (zero_lt_one' ℝ)
  refine h.weak f le_rfl ⟨lo, hi⟩ ?_
  rw [show index 16 (1 + 1) = index 16 1 from rfl]
  simp [lo.le]

variable {j : Fin 17}

omit [Separated p] in
lemma circle (eq : q = j.val + 2) :
    f.circle ⊆ Panel.fiber j f.center := by
  subst q
  exact fun _ hθ i hi => hθ i (mt h.real_slot hi)

/-- One-angle slots give a Line for the derivative on *arbitrary*
symbols, not just aperture-gated ones. -/
lemma line (eq : q = j.val + 2) (ne : j ≠ 1) :
    f.Line (lead j) (cVec (r.k (lead j))) := by
  subst q
  rw [← h.alone ne]
  exact ⟨h.tick j, fun _ _ _ _ _ _ _ => h.ok.single (h.single ne) _ _ _ _⟩

/-- Weak criterion from Light, at any real slot. -/
lemma light (eq : q = j.val + 2) (low : z.P.Light j z.hot f.center) :
    f.Weak (h.stack.N (q + 1)) := by
  obtain ⟨δ, small, low⟩ := low
  refine h.weak f (by omega) small ?_
  subst q
  rw [index_prev, index_next]
  exact fun θ hθ => low θ (h.circle f rfl hθ)

/-- Slot 1 always meets the weak criterion. -/
lemma weak_slot (f : h.Crew 3) : f.Weak (h.stack.N 4) := by
  rcases z.check.slots 1 f.center with low | strong | last
  · exact h.light f rfl low
  · exact (strong.single.1 rfl).elim
  · simp at last

/-- Thus every fast fiber can be handled, even without using
tilt or any ticket. Split: weak, or just slim by planarity
and single-angle derivative. -/
lemma fast (hq : q ∈ Ioo (r.packet R).b R.n) :
    f.Weak (h.stack.N (q + 1)) ∨ f.Slim h.stack := by
  rcases slot_cases (m := 16) (r.route.leaf.trans hq.1.le) (hq.2.trans_eq h.n) with one | ⟨j, rfl⟩
  · exact .inl (h.dummy f one)
  · by_cases eq : j = 1
    · subst j; exact .inl (h.weak_slot f)
    · exact .inr ⟨h.planar f, _, _, h.line f rfl eq⟩

end Ferry

end PressureFeedback.Vertical.Sound

end

end OAI.MathematicalPhysics.NavierStokes
