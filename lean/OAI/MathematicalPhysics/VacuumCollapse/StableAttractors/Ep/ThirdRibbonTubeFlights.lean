module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeGearDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying.Sound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Low -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEDamp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq

-- internal

/-!
# Bringing the host inputs to the trajectory estimates

This completes the bridge between host queries and the trajectory
inputs. Works under Steering, in coordinates centered at launch
clock origin. Results:

* `Pilot.deepRef` and `Pilot.arcRef` set up the nominal reference.
* Given also a host ready to fly (`Reed.Eligible`), we set up
  Near and Jets (two meter settings). See `Traj.Low` and
  `Traj.High` for consequences, also at nearby launch keys.
* Gear estimates propagate more information on host fields —
  for use on the tubes. They use reserved parameter cost (`D.fee`).
* Damping in the tail.

Key steps here:

* Warm flights: query twice near nominal. The axis pose has regular
  charts; use their exact undo. No split.
* Cold flights: station regular base covers the chord back to the axis,
  by star geometry of the slow zone. Its exact skew cancellation is
  inherited from station by agreement under the barrier. After
  centering the seam, use its regular witness. To run the triple
  comparison, the intermediate field uses that witness plus the station
  defect. Both defects have a strong gain even through many free derivatives;
  this is where the two-cost split enters.
* This suffices for packets and hence the Near and Jets hypotheses.
  As an additional consequence, integrate in comoving chart to get
  ordinary trajectory gains; this uses only the trajectory Low API.
* Damping criterion. Query near the mark; compare metric jets of order 1
  using again the free derivatives of a packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

noncomputable section
open scoped Dominance
set_option autoImplicit false

-- begin internal

open Set Function Filter Topology

section
namespace Flying
open scoped EvRW Price
open scoped Accelerate
open Ribbon Ribbon.Launch Gauge Wedge Cyl Rail ER Mesh

attribute [local instance] Wheel.sb Wheel.ready' Wheel.ladder

variable [Epoch] [Wheel] {n : ℕ} {D : Reed n} {A : ℋ Rail}
  {x y : ℋ (X 4)} {t r : ℋ ℝ}

namespace Flight
open StableAttractors.Extensions
variable (h : Flight D A t x)

lemma pair_net (y : ℋ (X 4)) (b : ℋ TenF) (g : ℋ (X n → TenF))
    (fb : K.g.Sym ⊤ b y 1 1)
    (fg : h.ledger.J h.ledger.Cap y (fun q => g q - b) (pinch 0.8)) :
    h.slim.Net y (two (fun _ => b) g) 1 :=
  regular_twin ⟨fb.drift, fg⟩ (by dominance only [salt_pos, salt_lt]) fb.val

include h

lemma warm_base (w : ¬ Frost A t) :
    K.g.Sym ⊤ (basis A).aligned (keel x) 1 1 := by
  have f := h.map_halo.add (Fleck.refl A.c.offset)
  have p : Fleck (baseLoom.chart (keel x + A.c.offset)) (encounter A t) :=
    (Fleck.of_eq (.all (Loom.chart_center ..))).trans f
  have b := dry_high (Ticket.warm h.eligible h.reach h.early w p).2
  exact b.translate.congr (.all <| Eventually.of_forall fun _ => aligned_shift ..)

lemma warm_diff (w : ¬ Frost A t) :
    h.ledger.J h.ledger.Cap (keel x) (fun q => (loom D A q).aligned - (basis A).aligned)
      (pinch 0.8) := by
  have e : Ev ((D.L D.p).back (ship D A D.p x + A.c.offset) = keel x + A.c.offset) := by
    evt [h.here.germ] with v
    calc
      _ = (D.L D.p).back ((D.L D.p).chart (keel x + A.c.offset)) :=
        congrArg _ (Loom.chart_center ..).symm
      _ = _ := Source.unchart_chart v.self_of_nhds
  have u := (h.hot w).1.metric
  unfold Reed.J at u
  evrw [e] at u
  refine (Ledger.shift (keel x) A.c.offset (h.fund.enter ?_ u)).congr ?_
  · exact h.rich h.time
  · exact .all <| Eventually.of_forall fun _ =>
      congrArg₂ (· - ·) (aligned_shift ..) (aligned_shift ..)

/-- Warm flight packet. The intermediate is the actual aligned field. -/
def warm_packet (w : ¬ Frost A t) : h.Packet where
  mid q := (loom D A q).aligned
  reg := 0
  estimate := by
    have p := h.pair_net _ _ _ (h.warm_base w) (h.warm_diff w)
    exact widen_crew ⟨p.base, p.step, p.tail⟩
  fine c := (w c).elim
  regular c := (w c).elim
  skew c := (w c).elim

/-! ## Base regular part and its exact axial alignment -/

variable (c : Frost A t)

omit [Wheel] h in
lemma offset (A : Rail) (x : X 4) :
    A.toAligned (x + A.c.offset) = keel x + A.c.offset := by
  simpa only [zero_add] using! com_add focus rates 0 x A.c.center

omit h [Wheel] in
lemma chord_shift (hy : On x y) (A : ℋ Rail) :
    Ev (y + A.c.offset ∈ segment ℝ (root (x + A.c.offset)) (A.toAligned (x + A.c.offset))) := by
  evt [hy] with m
  have e : root (x + A.c.offset) = root x + A.c.offset := X.cons_add_time ..
  rw [offset, e, add_comm y, add_comm (root x), add_comm _ A.c.offset, mem_segment_translate]
  exact m

abbrev plain [Cur] := Spool.plain.slow
abbrev hem (A : ℋ Rail) : ℋ TenF := fun z => stillPart (z + A.c.offset)
abbrev edge (A : ℋ Rail) : ℋ GField := weave (tensor (hem A)) (basis A)

include c

lemma base_reg (hy : On x y) : K.g.Sym ⊤ (hem A) y 1 1 := by
  have m : Ev (y + A.c.offset ∈ Spool.plain.slow.zone) := by
    evt [(h.cold c).2.1, Wheel.slow.segment_zone, chord_shift hy A] with p s q
    exact s _ p.1.1 q
  exact ((Wheel.forward.host _).regular m).translate

lemma axial : Road A (root x) :=
  h.cold_road (fun w => h.frost_iff.mp c w.of_ordinary) (buoy x).on_root

lemma edge_uc : UCAt steps (edge A) (root x) := by
  intro k hk
  have j := drift_jac ((poise A).fw (root x)) steps_ok
  have b := (h.base_reg c (buoy x).on_root).clm unpackCLM
  evt [j.uc k hk, b.uc k le_top] with u v
  exact ((Mat.smooth_pull.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp _
    (v.prodMk u) : _)

omit h c in
lemma edge_agrees (A : ℋ Rail) :
    Ev (EqOn (skin (basis A)) (edge A) (Homeomorph.addRight A.c.offset ⁻¹' plain.under)) := by
  evt [Wheel.forward.host.agrees, still_aligned] with e m
  rw [m] at e
  intro z hz
  have w : (basis A).aligned z = hem A z := (aligned_shift ..).trans (e hz)
  exact congrArg (fun b => Mat.pull (unpack b) _) w

lemma skew_base : Ev (∀ᶠ s in 𝓝 (x 0),
    skew cfg rates (fun a => edge A (X.cons s a)) = 0) := by
  have le : ↑(cfg.N + 1) ≤ steps := Nat.cast_le.mpr (by omega)
  evt [Wheel.slow.under_axis, Wheel.slow.under_dense, edge_agrees A, skew_here A,
    (h.axial c).metric.uc _ le, (h.axial c).temporal,
    (h.edge_uc c) _ le] with axis dense e zero u m v
  have cont : ContinuousAt (fun s => X.cons s focus) (x 0) :=
    continuousAt_id.xcons continuousAt_const
  filter_upwards [cont.eventually u.ev_nat, cont.eventually m, cont.eventually v.ev_nat]
    with s u m v
  rw [← zero s]
  have chart : CAt ↑(cfg.N + 1) (X.cons s) focus := contDiffAt_const.xcons contDiffAt_id
  have cl : X.cons s focus ∈ closure (interior
      (Homeomorph.addRight A.c.offset ⁻¹' plain.under)) := by
    rw [← Homeomorph.preimage_interior, ← Homeomorph.preimage_closure]
    change X.cons s focus + A.c.offset ∈ closure (interior plain.under)
    rw [Case.offset, ← X.cons_add_time]; exact dense (axis _)
  have j := (JEq.of_closure u v (closure_mono (interior_mono e) cl)).pre chart
  exact (skew_eq_tape j.left j.right (j.tape le_rfl) m).symm

omit h c [Wheel] in
lemma fill_depth (x : X 4) (A : Rail) :
    depth rates A.c.center ((x + A.c.offset) 0) = floorD (x 0) := by
  simpa using! depth_add rates 0 (x 0) A.c.center

abbrev loose (A : ℋ Rail) : ℋ TenF := (basis A).aligned - hem A

lemma base_tail :
    K.g.Sym ⊤ (loose A ∘ keel) x 1 (dep x ^ (10000 : ℝ)) := by
  obtain ⟨p, q⟩ := (h.cold c).2
  have d : K.g.Dom (X.tail (x + A.c.offset)) 1 := h.tight.of_ordinary.congr
    (.all (by intro; ext; simp [X.tail, Case.offset]))
  have u := (Wheel.forward.host _).tail_com Wheel.slow
    (c := A.c.center) (.all rfl) p d q []
  change K.g.Sym ⊤ ((still.host - stillPart) ∘ A.toAligned) (x + A.c.offset)
    (twoCap rates (depth rates A.c.center _) 1 1)
    (1 * depth rates A.c.center _ ^ Source.m rates * _ ^ 0) at u
  simp only [fill_depth, pow_zero, mul_one, one_mul] at u
  have cap : Ev (twoCap rates (floorD (x 0)) 1 1 = 1) := by
    evt [h.dep_small] with m
    ext i
    obtain ⟨l, r⟩ := twocmp _ 1 1 m le_rfl (by simp) i
    exact le_antisymm (by simpa using (le_min_iff.mp r).2) l
  evrw [cap] at u
  refine (u.translate.congr ?_).mono ?_
  · evt [still_aligned] with e
    rw [e]
    exact Eventually.of_forall fun y => by
      simp [loose, hem, basis, aligned_shift, offset]
      rfl
  · change K.g.Dom (dep x ^ Source.m rates) (dep x ^ (10000 : ℝ))
    have l : (10000 : ℝ) ≤ _ := le_trans (by norm_num) (Tariff.many Wheel.rg)
    dominance only [h.dpos, h.dle, l]

/-! ## Centered form of the seam -/

abbrev leak (D : Reed n) (A : ℋ Rail) (b : ℋ (X n → TenF)) : ℋ (X n → TenF) :=
  fun q => (loom D A q).aligned - b q - loose A

structure Seam (b : ℋ (X n → TenF)) : Prop where
  skew : Ev (∀ᶠ z : X n × ℝ in 𝓝 (D.p, x 0),
    Wedge.skew cfg rates
      (fun a => weave (tensor (b z.1)) (loom D A z.1) (X.cons z.2 a)) = 0)
  reg (y : ℋ (X 4)) (hy : On x y) : h.ledger.J h.ledger.Cap y
    (fun q => b q - hem A) (pinch 0.8)
  fine : h.ledger.J h.cap x (fun q => leak D A b q ∘ keel)
    (pinch 0.8 * dep x ^ (10000 : ℝ))

lemma seam : ∃ b : ℋ (X n → TenF), h.Seam b := by
  obtain ⟨B, s, u, v⟩ := (h.cold c).1.seam
  refine ⟨fun q z => B q (z + A.c.offset), ?_, ?_, ?_⟩
  · evt [s, (h.chord_rig (buoy x).on_root).germ] with e p
    have m : Tendsto (fun z => (z.1, z.2 + A.c.center)) (𝓝 (D.p, x 0))
        (𝓝 (D.p, (x + A.c.offset) 0)) :=
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousAt
    have l : Tendsto (fun z => (z.1, X.cons z.2 focus)) (𝓝 (D.p, x 0)) (𝓝 (D.p, root x)) :=
      (continuous_fst.prodMk (continuous_snd.xcons continuous_const)).continuousAt
    filter_upwards [m.eventually e, l.eventually p] with z e p
    rw [← e]
    congr 1
    funext a
    have undo : (D.L z.1).back ((D.L z.1).chart (X.cons (z.2 + A.c.center) a))
        = X.cons (z.2 + A.c.center) a := Source.unchart_chart p
    simp only [weave, loom, tensor, Loom.reg, pullMetric, comp_apply, jac_shift,
      Case.offset, ← X.cons_add_time, undo]
  · intro y hy
    refine Ledger.shift y A.c.offset (h.fund.enter ?_ (u _ (chord_shift hy A)))
    exact h.rich ((Fleck.of_eq hy.time).trans h.time)
  · simp only [fill_depth] at v
    have l := h.ledger.enter (d := h.cap) h.valid.count (h.rich h.time) v (fun _ => .refl)
    refine (Ledger.shift x A.c.offset l).congr (.all (Eventually.of_forall fun z => ?_))
    simp only [uncurry, leak, loose, hem, loom, basis, comp_apply,
      Pi.sub_apply, offset, aligned_shift]
    unfold Case.offset; abel

/-! ## Fine tail estimates through free aligned derivatives -/

omit c

lemma tooth (i : Fin 4) :
    h.ledger.J 1 x (fun _ z => pd i unkeel (keel z)) (dep x)⁻¹ := by
  refine (Net.enter (M := h.mesh) ?_).base
  refine Sym.pi (sym_pd_uncom (β := fun _ => (dep x)⁻¹)
    ⟨rates, .all rfl⟩ h.tight.of_ordinary (fun _ => .refl) ?_ ?_ i)
  · intro j; dominance only [h.dpos, h.dle]
  · intro j
    change K.g.Dom (dep x ^ (-wt rates j)) _
    dominance only [h.dpos, h.dle, (Wheel.rg.weights.wt_mem j).2]

include c in
lemma loose_crew : h.spot.Crew 300 (fun _ _ => loose A) (dep x ^ 2) := by
  intro w hw
  refine ⟨?_, Sym.zero.congr (.all (Eventually.of_forall fun _ => sub_self _)),
    Sym.zero.congr (.all (Eventually.of_forall fun _ => sub_self _))⟩
  refine (h.spot.flip.cross (f := fun _ => loose A)
    (Net.enter (M := h.mesh) (h.base_tail c)).base h.tooth
    (c₀ := 1) (fun _ => .refl) w).mono ?_
  dominance only [h.dpos, h.dle, hw]

variable {h} {b : ℋ (X n → TenF)} (p : h.Seam b)
include p

lemma leak_crew :
    h.spot.Crew 300 (triple 0 0 (leak D A b)) (dep x ^ 2) := by
  intro w hw
  have u := h.spot.flip.cross p.fine
    (fun i => Ledger.boost (h.tooth i) (fun j =>
      h.ledger.spend.unit.trans (h.cap_lo j))) h.cap_hi w
  refine ⟨Sym.zero.congr (.all (Eventually.of_forall fun _ => ?_)),
    Sym.zero.congr (.all (Eventually.of_forall fun _ => sub_self _)),
    (u.congr (.all (Eventually.of_forall fun _ => ?_))).mono ?_⟩
  · exact pds_zero _
  · exact sub_eq_self.mpr (pds_zero _)
  · change K.g.Dom _ (pinch 0.3 * dep x ^ (1024 : ℝ) * dep x ^ 2)
    have price : K.g.Dom (pinch 0.8 * D.R ^ w.length) (pinch 0.3) :=
      h.ledger.spend.get w.length (by omega) (by norm_num)
    have pos : Ev (0 < D.R) := h.ledger.spend.pos
    dominance only [h.dpos, h.dle, hw, price, pos, salt_pos]

include c

lemma cold_packet : Nonempty h.Packet := by
  let m : ℋ (X n → TenF) := fun q => b q + loose A
  let r : ℋ (Cloth n) := two (fun _ => hem A) b
  have u (y : ℋ (X 4)) (hy : On x y) : h.slim.Net y r 1 :=
    h.pair_net y _ _ (h.base_reg c hy) (p.reg y hy)
  have f : h.spot.Crew 300 (outfit D A m - r) (dep x ^ 2) := by
    refine ((h.loose_crew c).add (leak_crew p)).congr
      (fun i => .all (Eventually.of_forall fun z => ?_))
    fin_cases i <;> simp [uncurry, r, m, outfit, two, triple, leak, loose]
  refine ⟨m, r, ?_, fun _ => f, fun _ => u, ?_⟩
  · exact ((f.mono (t := 1) (by dominance only [h.dpos, h.dle])).add
      (widen_crew (u _ (buoy x).on_y))).congr (fun _ =>
        .all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  · intro _ i
    fin_cases i
    · evt [h.skew_base c] with k
      exact (continuous_snd.continuousAt (x := (D.p, x 0))).eventually k
    · exact p.skew
    · exact p.skew

omit p c
def packet (h : Flight D A t x) : h.Packet := Classical.choice (by
  by_cases c : Frost A t
  · obtain ⟨_, p⟩ := h.seam c
    exact cold_packet c p
  · exact ⟨h.warm_packet c⟩)

end Flight

/-! ## Bridge conclusions -/

variable {z w : ℋ (Ray.Phase 3)}

structure Early (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) : Prop where
  eligible : D.Eligible A
  reach : Rail.Reach A t
  early : Ev (t ≤ A.mast + 2)

namespace Early
variable (h : Early D A t)
include h

lemma pilot : Pilot A := Ticket.pilot h.eligible

lemma phase (f : Fleck z (A.zed t)) : Flight D A t (Ray.event t z) :=
  ⟨Track.phase_dive h.pilot h.reach h.early f, h.eligible⟩
lemma mom (f : Fleck z (A.zed t)) : Flight.Momentum t z :=
  Track.momentum h.pilot h.reach h.early f

lemma past (hr : Ev (r ∈ uIcc A.nominal.lo t)) : Early D A r := by
  obtain ⟨a, b⟩ := (h.phase (.refl _)).past hr
  exact ⟨h.eligible, a, b⟩

lemma deep : NearDeep K A.nominal t A.key (D.plot A D.p) mist where
  toDeepRef := Track.deepRef h.pilot h.reach h.early
  tiny := mist_small
  same := .all rfl
  geomet _ a _ b :=
    have p := ((h.past a).phase b).packet
    ⟨p.chart.mono fun k => k.self_of_nhds, p.mist_wind ((h.past a).mom b)⟩

lemma jets (pay : Pays D (t + A.c.center) (r + A.c.center)) :
    DeepJets K A.nominal t A.key (D.plot A) D.p (D.high A r) ∧
    DeepJets K A.nominal t A.key (D.plot A) D.p (D.low A r) := by
  have f := h.phase (.refl _)
  have winds (s : ℋ ℝ) (hs : Ev (s ∈ uIcc A.nominal.lo t)) (z : ℋ (Ray.Phase 3))
      (hz : Fleck z (A.zed s)) := ((h.past hs).phase hz).packet.meters ((h.past hs).mom hz)
      ((f.pays_past f.valid hs).trans pay)
  refine ⟨⟨f.high _, .all (Eventually.of_forall fun _ => rfl),
    fun _ i _ j => (winds _ i _ j).1, ?_⟩, ⟨Flight.low _,
    .all (Eventually.of_forall fun _ => rfl), fun _ i _ j => (winds _ i _ j).2, ?_⟩⟩
  all_goals
    intro s hs z hz
    have p := (h.past hs).phase hz
    exact ⟨p.packet.chart, p.ship_flip.fw, p.packet.metric_layer.uc, p.clock_germ⟩
end Early

namespace Ticket
variable (h : D.Eligible A)
include h

lemma early : Early D A A.mast := ⟨h, Track.mast (pilot h), Track.mast_le A⟩

lemma stitch : SeamStitch (valid h) A :=
  fun _ i => ((early h).phase i).ship_stitch
end Ticket

/-! ## Gain -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
omit [Epoch] [Wheel]

abbrev now : Index := Sum.inl ()

lemma now_slice {f : Z → F} {t w} (d : DifferentiableAt ℝ f (t, w)) :
    HasDerivAt (fun s => f (s, w)) (pd now f (t, w)) t := by
  rw [pd_inl _ d]
  exact (d.comp (f := fun s => (s, w)) t
    (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt

lemma exp_sym {f : ℋ (Z → F)} {a : ℝ} (ha : 0 < a)
    {s : ℋ ℝ} (p : Ev (s ≤ t + 1)) (b : Ev (∀ z, f (s, z) = 0))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (CAt 2 f (r, w)) ∧
        ordinary.Sym 1 (pd now f) (r, w) 1 (Real.exp (a * r))) :
    ordinary.Sym 1 f (t, w) 1 (Real.exp (a * t)) := by
  have ht := h t (.all right_mem_uIcc)
  refine (Drift.build1 ?_ ?_).sym ?_
  · exact fun _ hk => ht.1.mono fun i => i.lower (hk.trans (by decide))
  · intro j
    simp only [Pi.one_apply, mul_one]
    cases j with
    | inl _ => exact ht.2.val
    | inr j =>
      -- For key derivatives, commute differentiation with the evolution.
      let i : Index := .inr j
      apply exp_dom (f := fun r => pd i f (r, w)) (fun r => pd now (pd i f) (r, w)) ha p
      · evt [(h s (.all left_mem_uIcc)).1, b] with d z
        rw [pd_inr _ (d.diff (by decide)), show (fun y => f (s, y)) = fun _ => 0 from funext z]
        simp [pd]
      intro r hr
      obtain ⟨d, m⟩ := h r hr
      have v := m.drift.p1 le_rfl i
      simp only [Pi.one_apply, mul_one] at v
      refine ⟨d.mono fun u => now_slice (u.pd _ (by decide)).diff1, ?_⟩
      exact v.congr (d.mono (pd_comm _ _))
  · apply exp_dom (f := fun r => f (r, w)) (fun r => pd now f (r, w)) ha p (b.mono fun e => e _)
    intro r hr
    exact ⟨(h r hr).1.mono fun u => now_slice (u.diff (by decide)), (h r hr).2.val⟩

lemma rate_deriv (L : Ray.Phase 3 →L[ℝ] F) (M : Launch) {r z} (d : M.Deep r z) :
    pd now (fun y : Z => L (M.Z y.1 y.2 - y.2)) (r, z) = L (M.shell (r, M.Z r z)) := by
  have m := d.reg.diff (by decide)
  have q := now_slice (L.differentiableAt.comp _ (m.sub differentiableAt_snd))
  exact q.unique (L.hasFDerivAt.comp_hasDerivAt r (d.flows.hasDerivAt.sub_const z))

end

abbrev Act (D : Reed n) (A : ℋ Rail) : ℋ Launch := D.plot A D.p

namespace Early
variable (h : Early D A t) (hw : Fleck w A.key)
abbrev endpt (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (w : ℋ (Ray.Phase 3)) : ℋ (Ray.Phase 3) :=
  (Act D A).Z t w

include h hw

lemma low : DeepLow (Act D A) t w := (h.deep.recenter hw).low
lemma halo : Fleck (endpt D A t w) (A.zed t) := h.deep.halo hw

lemma win {a : ℝ} (ha : 0 < a) (L : Ray.Phase 3 →L[ℝ] F)
    (g : ∀ {r : ℋ ℝ}, Early D A r →
      ordinary.Sym 3 (fun y => L ((Act D A).shell y))
        (r, endpt D A r w) 1 (floorD r ^ a)) :
    ordinary.Sym 1 (fun y : Z => L ((Act D A).Z y.1 y.2 - y.2)) (t, w) 1
      (A.c.s.d t ^ a) := by
  evrw [← Track.depth h.pilot t]
  simp only [depth_rpow, sub_zero]
  have p : Ev ((Act D A).lo ≤ t + 1) := h.deep.time.mono fun i => i.1
  apply exp_sym (mul_pos ha Wheel.rg.pos) p
  · simp [Launch.Z]
  intro r hr
  have m := h.past hr
  have d := m.low hw
  refine ⟨d.deep.mono fun i => L.contDiff.contDiffAt.comp _ (i.reg.sub contDiffAt_snd), ?_⟩
  have z := pass ((Drift.id.clm (ContinuousLinearMap.fst ℝ ℝ (Ray.Phase 3))).prodMk
    d.z3.drift) (g m)
  simp only [floorD, depth_rpow, sub_zero] at z
  exact (z.lower (by decide)).congr (d.deep.mono fun i =>
    i.eventually.mono fun _ k => rate_deriv L _ k)

end Early

/-! ## Damping
We query the damping criterion near the source mark. Its applicability
eventually in the far tail must be uniform. First test at *internal*
times (actual rail interval), then pass to halos.
-/

def mark (A : ℋ Rail) : ℋ (ℝ → X 4) :=
  fun s => (basis A).chart (X.cons s focus)

namespace Track
variable (h : Pilot A)
include h

lemma mark_est (ht : At A t) (he : Ev (t ≤ A.mast + 2)) :
    ordinary.Dom (point A t - mark A t) (Real.exp (clockRate * t)) := by
  have p := dive h (reach_at ht) he
  have u := (dom_seg (y := root (Ray.event t (A.zed t)))
    (fun z _ => ((poise A).fw z).lower lev1)).trans p.keel_gap.val.norm
  have eq : Ev (point A t = A.nominal.C (Ray.event t (A.zed t))) :=
    p.isDeep.mono fun i => congrArg Prod.fst i.push
  evrw [eq]
  simpa only [boost, dep, depth_rpow, sub_zero] using! u

lemma mark_uniform {ε : ℝ} (e : 0 < ε) : ∃ t₀ : ℝ, ∀ t : ℋ ℝ,
    At A t → Ev (t ≤ t₀) → Ev (‖point A t - mark A t‖ ≤ ε) := by
  obtain ⟨C, c, u⟩ := Dom.uniform_ordinary
    (p := fun t => t ∈ Icc A.c.s.lo A.c.hi ∧ t ≤ A.mast + 2)
    (x := fun t => A.nominal.E t A.key - mark A t) (a := fun t => Real.exp (clockRate * t))
    (fun t p => mark_est h (p.mono And.left) (p.mono And.right))
  obtain ⟨m, hm⟩ := h.mast
  refine ⟨min (-m) (Real.log (ε / C) / clockRate), fun t a p => ?_⟩
  evt [a, p, u, hm]
  obtain ⟨y, r⟩ := le_min_iff.mp p
  apply (u _ ⟨a, by price only [hm, y]⟩).trans
  rw [abs_of_pos (Real.exp_pos _), mul_comm, ← le_div_iff₀ c,
    ← Real.le_log_iff_exp_le (by positivity), mul_comm]
  exact (le_div_iff₀ clockRate_pos).mp r
end Track

abbrev mooring (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) : ℋ (X 4) := ship D A D.p x
abbrev port (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) : ℋ (X 4) :=
  mooring D A x + A.c.offset

omit [Wheel] in
lemma mark_shift (A : ℋ Rail) :
    Ev (∀ t : ℝ, mark A t + A.c.offset = station.orbit.ray (t + A.c.center)) := by
  exact .all fun t => (baseLoom.chart_center ..).symm.trans
    (congrArg baseLoom.chart (X.cons_add_time ..).symm)

lemma clearance (p : D.Eligible A) {ε : ℝ} (e : 0 < ε) : ∃ t₀ : ℝ,
    ∀ {t : ℋ ℝ} {x : ℋ (X 4)}, Flight D A t x → Ev (t ≤ t₀) →
    Ev (dist (port D A x) (station.orbit.ray (port D A x 0)) ≤ ε) := by
  obtain ⟨u, m⟩ := Track.mark_uniform (Ticket.pilot p) (half_pos e)
  refine ⟨u - 1, fun {t x} h ht => ?_⟩
  obtain ⟨s, a, f⟩ := h.reach
  have j := m s a (by evt [ht, f.symm.ev one_pos]; price)
  have q : Fleck (mooring D A x) (point A s) :=
    h.halo.trans (Track.slip h.toPilot (reach_at a) f)
  have r : Fleck (mark A (x 0)) (mark A s) :=
    (poise A).halo (Fleck.cons (h.time.trans f) (.refl _))
  have v := ((q.sub r).norm).ev (half_pos e)
  evt [v, j, mark_shift A] with d k w
  change dist (mooring D A x + A.c.offset) (station.orbit.ray (x 0 + A.c.center)) ≤ ε
  rw [← w, dist_add_right, dist_eq_norm]
  rw [Real.norm_eq_abs] at d
  linarith only [(abs_lt.mp d).2, k]

namespace Flight.Packet
variable {h : Flight D A t x} (p : h.Packet)

lemma garb_fleck (w : List (Fin 4)) (hw : w.length ≤ 1) :
    Fleck (pds w (p.garb 2 D.p) (mooring D A x))
      (pds w (p.garb 0 D.p) (mooring D A x)) := by
  have f := p.garb_crew.master (l := 0) h.chart_flip h.inv_crew w (by omega)
  apply (f.net.halo h.reserve 2).trans
  apply Fleck.symm
  apply fleck_move (h.halo.trans h.map_halo.symm)
  intro z hz
  have v : Cove z := (rad_near h.r61 hz (by norm_num : (0.61 : ℝ) < 0.7)).mono
    (fun i => i.trans_lt (by norm_num))
  have u : ordinary.Sym level (basis A).G z 1 1 :=
    (StationBounds.g .inner _ (v.abs A).tube_mem).translate
  have k := u.pds w ((show 1 + (w.length : ℕ∞) ≤ 4 by exact_mod_cast (by omega :
    1 + w.length ≤ 4)).trans lev4)
  simp only [Pi.one_def, cost_const, one_pow, mul_one] at k
  exact k.drift

include p

lemma garb_cAt : Ev (CAt 1 (D.L D.p).G (port D A x)) := by
  have u := (h.chart_flip 2).undo (p.garb_crew.uc 2)
  evt [slices u 1] with s
  have d : CAt 1 (fun y => (D.L D.p).G (y + A.c.offset)) (mooring D A x) := s.self_of_nhds
  have d' : CAt 1 (fun y => (D.L D.p).G (y + A.c.offset))
      (mooring D A x + A.c.offset - A.c.offset) := by simpa using d
  simpa [comp_def] using! d'.comp (port D A x) (f := fun y => y - A.c.offset)
    (contDiffAt_id.sub contDiffAt_const)

lemma tape_cv : Cv (tape 1 ((D.L D.p).G - station.g .inner) (port D A x)) 0 := by
  apply tendsto_pi_nhds.mpr
  intro w
  have b := StationBounds.g .inner _ (h.cove.abs A).tube_mem
  apply (p.garb_fleck w.val w.property).cv.congr_ev
  evt [b.uc 1 lev1, p.garb_cAt] with u v
  have l : (w.val.length : ℕ∞) ≤ 1 := by exact_mod_cast w.property
  change pds _ (ER.shift A.c.center (D.L D.p).G) _ -
    pds _ (ER.shift A.c.center (station.g .inner)) _ = _
  rw [pds_shift, pds_shift]
  exact (pds_sub w.val (v.lower l) (u.lower l)).symm
end Flight.Packet

end Flying
end

-- end internal

/-! ## Flight API -/

public section

open Ribbon Wedge Cyl Ribbon.Launch ER
open Flying -- internal

attribute [local instance] Steering.wheel -- internal

section Trajectory

variable [Epoch] [Steering] {t : ℋ ℝ} {A : ℋ Rail}

namespace Rail

theorem Pilot.deepRef (h : Pilot A) (ht : Reach A t) (he : Ev (t ≤ A.mast + 2)) :
    DeepRef K A.nominal t A.key := /-impl-/
  Track.deepRef h ht he

theorem Pilot.arcRef (h : Pilot A) (ht : Reach A t) (he : Ev (A.mast ≤ t)) :
    ArcRef K A.nominal t A.key := /-impl-/
  Track.arcRef h ht he

/-- In the frozen zone the nominal comoving halo is over the starting key. -/
theorem Pilot.frozen (h : Pilot A) (ht : Reach A t) (hf : Frost A t) :
    Fleck (A.zed t) A.key := /-impl-/
  Track.frozen h ht hf

/-- In a time halo, the nominal master encounter is in the halo. -/
theorem Pilot.halo {s : ℋ ℝ} (h : Pilot A) (hs : At A s) (ht : Fleck t s) :
    Fleck (A.nominal.E t A.key + A.c.offset) (A.line s) := /-impl-/
  Track.halo h hs ht

theorem InnerPilot.time (h : InnerPilot A) (ht : At A t) :
    Ev (A.line t 0 = t + A.c.center) := /-impl-/
  Track.all_time h ht

end Rail

namespace Reed.Eligible

variable {n : ℕ} {D : Reed n} (h : D.Eligible A) (ht : Rail.Reach A t)
include h ht

theorem deep (he : Ev (t ≤ A.mast + 2)) :
    NearDeep K A.nominal t A.key (D.plot A D.p) mist := /-impl-/
  Early.deep ⟨h, ht, he⟩

theorem arc (he : Ev (A.mast ≤ t)) :
    NearArc K A.nominal t A.key (D.plot A D.p) mist := /-impl-/
  Ticket.near_arc h ht (Track.arcRef (Ticket.pilot h) ht he) (Ticket.early h).deep (Ticket.stitch h)

theorem deepJets (he : Ev (t ≤ A.mast + 2)) :
    DeepJets K A.nominal t A.key (D.plot A) D.p (D.high A t) ∧
    DeepJets K A.nominal t A.key (D.plot A) D.p (D.low A t) := /-impl-/
  Early.jets ⟨h, ht, he⟩ Pays.refl

theorem arcJets (he : Ev (A.mast ≤ t)) :
    ArcJets K A.nominal t A.key (D.plot A) D.p (D.high A t) ∧
    ArcJets K A.nominal t A.key (D.plot A) D.p (D.low A t) := /-impl-/
  Ticket.jets_arc h ht he ((Ticket.early h).jets
    (Pays.past (Ticket.valid h) (he.mono fun i => add_le_add_left i _))) (Ticket.stitch h)

/-- Ordinary estimates in deep coordinates. -/
theorem gain (he : Ev (t ≤ A.mast + 2))
    {w : ℋ (Ray.Phase 3)} (hw : Fleck w A.key) :
    let M : ℋ Launch := D.plot A D.p
    let d : ℋ ℝ := A.c.s.d t
    Ev ((M.Z t w).2 0 < 0) ∧
    ordinary.Dom (1 : ℋ ℝ) ((M.Z t w).2 0) ∧
    ordinary.Sym 1 (fun y => M.Z y.1 y.2 - y.2) (t, w) 1 (d ^ liftGain) ∧
    ordinary.Sym 1 (fun y => X.tail (M.Z y.1 y.2 - y.2).1) (t, w) 1 (d ^ (0.8 : ℝ)) := /-impl-/ by
  have h : Flying.Early D A t := ⟨h, ht, he⟩
  have m := h.mom (h.halo hw)
  refine ⟨m.neg, m.lower, h.win hw gains.1 (ContinuousLinearMap.id ℝ _) ?_,
    h.win hw (by norm_num)
      ((X.tailL 2).comp (ContinuousLinearMap.fst ℝ (X 3) (X 3))) ?_⟩
  all_goals
    intro r e
    have p := e.phase (e.halo hw)
    have k := p.packet.ordinary_wind (e.mom (e.halo hw))
    have i : Ev (0 < floorD r) := p.dpos
    have j : Ev (floorD r ≤ 1) := p.dle
  · apply k.1.mono
    change ordinary.Dom (floorD r ^ _) _
    dominance only [i, j, gains.2.1]
  · exact k.2.mono (by dominance only [i, j])

end Reed.Eligible
end Trajectory

namespace Reed

/-- Warm host inputs also pay exterior estimates. -/
theorem Warm.sail [Epoch] [Steering] {n : ℕ} {D : Reed n} {y : ℋ (X 4)}
    (h : D.Warm y) (hv : D.Valid) (hd : ∀ x : ℋ (X 4), Fleck x y → Rail.Dry x) :
    D.Sail y := /-impl-/
  harbor hv h hd

namespace Eligible

variable [Epoch] [Steering] {n : ℕ} {D : Reed n} {A : ℋ Rail} {t : ℋ ℝ} {y : ℋ (X 4)}

theorem gear (h : D.Eligible A) (ht : Rail.Reach A t) (hw : ¬ Frost A t)
    (hy : Fleck y (A.nominal.E t A.key)) :
    D.Gear A t y (fun _ => D.R) (fun _ => id) := /-impl-/
  (Ticket.warm_up h ht hw hy).gear

theorem tailGear (h : D.Eligible A) (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2))
    (hy : Fleck y (Ray.event t (A.zed t))) :
    D.TailGear A t y := /-impl-/ by
  have p : Flight D A t y := ⟨⟨Ticket.pilot h, ht, he, hy⟩, h⟩
  exact p.packet.tail

attribute [local instance] Wheel.ready' -- internal

/-- Damping norms on the centered base, sufficiently far in the tail. -/
theorem damp (h : D.Eligible A) :
    ∃ (t₀ : ℝ) (N : ℋ (X 4 → Norms)), ∀ (t : ℋ ℝ) (y : ℋ (X 4)),
      Rail.Reach A t → Ev (t ≤ A.mast + 2) → Fleck y (Ray.event t (A.zed t)) → Ev (t ≤ t₀) →
      let B : ℋ Ambient := D.base A D.p
      let x : ℋ (X 4) := A.map (D.L D.p) y
      Ev (CAt 1 N x ∧ (Frozen.mk B.a 0 0).Damped B.G N x) ∧
      ordinary.Dom (N x) 1 ∧
      (∀ v : ℋ (X 4), ordinary.Dom (‖v‖ ^ 2) (Raw.quad (N x).1 v) ∧
        ordinary.Dom (‖v‖ ^ 2) (Raw.quad (N x).2 v)) := /-impl-/ by
  obtain ⟨_, e, m⟩ := Wheel.damp
  obtain ⟨t₀, c⟩ := clearance h e
  refine ⟨t₀, ER.shift A.c.center (flatDamp .inner), fun t y reach early halo ht => ?_⟩
  have h : Flight D A t y := ⟨⟨Ticket.pilot h, reach, early, halo⟩, h⟩
  have u := (h.cove.abs A).tube_mem
  have a := Wheel.coercive .inner _ u
  refine ⟨?_, (a 0).1, fun v => (a v).2⟩
  have d := m _ (by evt [u, c h ht]; exact ⟨‹_›, ‹_›⟩) _
    h.packet.garb_cAt h.packet.tape_cv ⟨(D.L D.p).a, 0, 0⟩
    (h.fixed.base.mono fun i => i.self_of_nhds)
  evt [u, d]
  constructor
  · exact ((Wheel.fg.bg.cool.smooth .inner _ ‹_›).lower le_top).comp _
      (contDiffAt_id.add contDiffAt_const)
  · change Frozen.Damped _ (ER.shift _ _) _ _
    unfold Frozen.Damped Frozen.C
    rw [grad4_shift, grad4_shift]
    assumption

end Eligible
end Reed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
