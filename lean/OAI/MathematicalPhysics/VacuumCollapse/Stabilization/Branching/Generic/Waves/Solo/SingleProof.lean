module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Choice
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo

/-!
# Single probes: assembly

Cd3, Cf, Hj2, Xp2. See `Single`.

`Clip` reduced the probe tasks to optical tasks. For PBH (either side
of focus) we solved the task in `Choice`.

For genericity we have a pair of seed choices spanning the
polarization screen; solve pre-focus on the incoming window. We supply
carrier data agreeing with all constructed packet fields, including
the tag derivative. We verify their leading description through joint
first derivative, and through this order the null and polarization laws.

* Fusing tangents uses ordinary linearity.
* Slow argument: our phase function uses `σ`, before rescaling. Our
  carrier amplitude uses `s`, after rescaling (`σ = K⁻ʳs`). The
  limit of this rescaling map either freezes or is the identity; in
  **both** cases we need to retain the tag contribution.
* Label motion need not be computed explicitly in this description:
  the leading envelopes were chosen constant near the central label.

This completes the single-packet interface.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "δ" => Wedge.delta
local notation "Z" => V 4
open Chord EAlg.Reduced

variable {e : Cal.Env} {r : Rig e} {a : Route r} {c : Choir} {x : Z}

/-! ## Reading a carrier on the early window -/

structure Early (a : Route r) (x : Z) : Prop where
  gate : x ∈ r.gate a.gap
  before : x 0 < a.p.s

lemma Early.berth (h : Early a x) (g : a.Valid) : x ∈ r.berth := by
  obtain ⟨l, on⟩ := h.gate.1
  exact ⟨g.solid.core.back on, .inl (on.wing on.small)⟩

namespace Band

variable [Tracks] (p : Band a c)

abbrev seed (i : Fin 2) : Hy Wave := (p.bed i).m.amp 0

abbrev voices (i : Fin 2) (j : Fin c.n) : Hy (ℝ → Wave) := (p.row i j).m.amp

def price (c : Choir) : Hy ℝ := K ^ c.r

def amp (i : Fin 2) : Hy (Sample → Ten ℂ) :=
  Function.uncurry (fuse (price c)⁻¹ (p.seed i) (fun j => p.voices i j))

abbrev mark (r : Rig e) (c : Choir) := c.symbol r.center (grad r.ink r.center)

def carrier (T : M2) : Carrier where
  phase := Function.uncurry (phase r c)
  amp := p.amp
  L y := col r c y.1 y.2 * T⁻¹
  B := send T (mark r c)

lemma amp_zero [UIdx] (i x) : p.amp i (0,x) = p.seed i x :=
  by simp [amp, fuse]

omit [Tracks] in
lemma price_ne (c : Choir) [UIdx] : price c ≠ 0 := pow_ne_zero _ March.K_pos.ne'

lemma voices_zero [UIdx] (i j) : p.voices i j 0 = p.seed i :=
  ((p.row i j).same (p.bed i) rfl false false).1

variable [Cusp.Engine] [Gear.Climate]

namespace Plays
open SmoothBranching.Ultra.Extensions

variable {p} (g : p.Plays)
include g

lemma route : a.Valid := (g.bed 0).route

lemma chord : Valid r c a.gap :=
  ⟨g.route.gap.1, ((g.bed 0).sharp false).tune, fun i => ((g.row 0 i).sharp false).tune⟩

lemma gate : IsOpen (r.gate a.gap) :=
  g.chord.mute.gate_open g.chord.pos

variable [RetAPI]

lemma voices_jet (i j) {y : Hy Z} (hx : x ∈ r.gate a.gap) (n : Near (𝓝 x) y) :
    TJetAt .base (price c) 1 (p.voices i j) y :=
  ((g.row i j).sharp false).jet_amp hx n

lemma amp_jet (i) {s} {y : Hy Sample} (hx : x ∈ r.gate a.gap)
    (n : Near (𝓝 (s,x)) y) :
    AllJetAt .base 1 (p.amp i) y := by
  have d : AllJetAt .base (price c * 1) (fun z => ∑ j, δ (p.voices i j) z) y.2 :=
    AllJetAt.sum fun j _ => (g.voices_jet i j hx n.snd).tan
  have t := d.const_smul (.refl (price c)⁻¹)
  have e [UIdx] := inv_mul_cancel₀ (price_ne c)
  simp only [mul_one, e] at t

  have id : AllJetAt .base 1 (fun z => z) y := .of_near contDiffAt_id n
  have u := id.fst.smul (id.snd.comp_left t)
  simp only [mul_one] at u
  exact (id.snd.comp_left (((g.bed i).sharp false).jet_amp hx n.snd).base).add u

theorem active (T) (hx : x ∈ r.gate a.gap) :
    (p.carrier T).Active x where
  phase :=
    mem_of_superset ((g.gate.preimage continuous_snd).mem_nhds hx) fun _ hy => g.chord.phase_cd hy
  amp i := by
    have m : Prod.snd ⁻¹' r.gate a.gap ∈ 𝓝 ((0 : ℝ), x) :=
      (g.gate.preimage continuous_snd).mem_nhds hx
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
    refine ⟨_, Metric.closedBall_mem_nhds _ hr, fun y hy => ?_⟩
    obtain ⟨⟨s,x⟩, hx, n⟩ := (isCompact_closedBall ..).exists_near hy
    exact g.amp_jet i (h hx) n

omit g in
lemma off {d : Drum a} (h : d.OK) :
    Ev (∀ x, x ∉ r.f.tree a.width → d.m.Quiet x) := by
  obtain ⟨w, s, e⟩ := h.wide false
  filter_upwards [e.narrow e.narrowSeed] with _ t x hx
  refine (t x).resolve_left ?_
  rintro ⟨l, on, v⟩
  exact hx (r.f.skin_tree _ (.inl (on.wing ((v.trans_le s).trans h.route.waist))))

theorem muted (T) (hx : x ∈ r.gate a.gap) (hn : x ∉ r.f.tree a.belt) :
    (p.carrier T).Muted x := by
  have h := g.route.solid
  have m := h.gate_subset hx
  have n := g.route.off (h.core.subset (subset_closure m)) (h.not_red m) hn
  intro i
  refine ⟨_, continuousAt_snd.preimage_mem_nhds n, ?_⟩
  filter_upwards [off (g.bed i), eventually_all.mpr fun j => off (g.row i j)] with _ b w z hz
  change (p.bed i).m.amp 0 z.2 + z.1 • (_ • ∑ j, δ (p.row i j).m.amp z.2) = _
  have e j := (w j z.2 hz).damp
  simp [e, (b z.2 hz).amp]

/-! ### Carrier agrees -/

omit [RetAPI] in
lemma phase_mix [UIdx] (hx : x ∈ r.gate a.gap) :
    Mix (price c)⁻¹ (fun s => phase r c (s / price c) x)
      (fun j t => (D r c j).phase t x) := by
  have eq (s : ℝ) : phase r c (s / price c) x =
      fuse (price c)⁻¹ r.φ (fun i => (D r c i).phase) s x := by
    simp only [phase, fuse, one_smul, div_eq_mul_inv, mul_smul]
  simp only [eq]
  exact fuse_mix
    (fun i => ((g.chord.tuned i).point g.chord.pos hx).phase_cd.differentiableAt (by decide))
    (fun i => congrFun (g.chord.voice_phase i) x)

omit [RetAPI] in
lemma wave_zero [UIdx] (T i) :
    (p.carrier T).wave c.r i (0,x) = (p.bed i).m.light x := by
  change Focus.tone (phase r c (0 / price c) x) • p.amp i (0,x) =
    Focus.tone ((p.bed i).m.deck.phase 0 x) • _
  have e : (p.bed i).m.deck.phase 0 = r.φ := ((g.bed i).sharp false).works.phase_zero
  rw [amp_zero, zero_div, phase_zero, e]

omit [RetAPI] in
lemma wave_read [UIdx] (T i) (hx : x ∈ r.gate a.gap)
    (hm : DifferentiableAt ℝ (p.amp i) (0,x))
    (hd : ∀ j, DifferentiableAt ℝ (Function.uncurry (p.voices i j)) (0,x)) :
    DifferentiableAt ℝ ((p.carrier T).wave c.r i) (0,x) ∧
    ∑ j, (p.row i j).m.dlight x =
      K ^ c.r • fderiv ℝ ((p.carrier T).wave c.r i) (0,x) (1,0) := by
  have t := (Focus.tone_cd (n := 1)).differentiable (by decide)
  have u : DifferentiableAt ℝ ((p.carrier T).phase ∘ resize c.r) (0,x) :=
    ((g.chord.phase_cd hx).differentiableAt (by decide)).comp (f := resize c.r) (0,x)
      (by unfold resize; fun_prop)
  have d : DifferentiableAt ℝ ((p.carrier T).wave c.r i) (0,x) :=
    ((t _).comp _ u).smul hm
  have m : Mix (price c)⁻¹ (fun s => p.amp i (s,x)) (fun j s => p.voices i j s x) :=
    fuse_mix hd (fun i => congrFun (p.voices_zero _ i) _)
  have w : Mix (price c)⁻¹ (fun s => (p.carrier T).wave c.r i (s,x))
      (fun j s => (p.row i j).m.field s x) :=
    ((g.phase_mix hx).prodMk m).map (g := fun z => Focus.tone z.1 • z.2)
      (((t _).comp _ differentiableAt_fst).smul differentiableAt_snd)

  refine ⟨d, ?_⟩
  have e := (d.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,x)) _
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x))).unique w.slope
  change _ = price c • _
  rw [e, smul_inv_smul₀ (price_ne c)]
  rfl

lemma reads (T i) {U : Set Z} (hu : IsCompact (closure U)) (h : ∀ x ∈ closure U, Early a x) :
    Ev (∀ x ∈ U,
      DifferentiableAt ℝ ((p.carrier T).wave c.r i) (0,x) ∧
      p.wave i x = (p.carrier T).wave c.r i (0,x) ∧
      ∑ j, p.part i j 1 x = K ^ c.r • fderiv ℝ ((p.carrier T).wave c.r i) (0,x) (1,0)) := by
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  obtain ⟨z, m, n⟩ := hu.exists_near (x := x) (hx.mono fun q => subset_closure q)
  have b := ((g.bed i).ray false).ticket
  have v j := ((g.row i j).tagged.on_pole false).ticket
  have ht := (h z m).gate
  filter_upwards [hx, (g.amp_jet i ht ((Near.const 0).prodMk n) 1).cd,
    eventually_all.mpr fun j => (g.voices_jet i j ht n).diff,
    b, eventually_all.mpr v] with _ hx ca d b v
  have e := h x (subset_closure hx)
  obtain ⟨c, k⟩ := g.wave_read T i e.gate (ca.differentiableAt (by norm_num)) d
  rw [← k, g.wave_zero]
  exact ⟨c, b x (e.berth g.route) e.before.le,
    Finset.sum_congr rfl fun j _ => v j _ (e.berth g.route) e.before.le⟩

end Plays
end Band

/-! ## Leading description through joint first derivative -/

open ContinuousLinearMap in
lemma joint_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Sample → E)} {g : Sample → E}
    (hf : Ev (ContDiffAt ℝ 1 f (0,x))) (hg : ContDiffAt ℝ 1 g (0,x))
    (a : NearJet 1 (fun y => f (0,y)) (fun y => g (0,y)) x x)
    (b : Near (𝓝 (deriv (fun s => g (s,x)) 0)) (deriv (fun s => f (s,x)) 0)) :
    NearJet 1 f g (0,x) (0,x) := by
  have h : Near (𝓝 (fderiv ℝ g (0,x))) (fderiv ℝ f (0,x)) := by
    rw [joint (hg.differentiableAt (by decide))]
    have d := (b.map (smulRightL ℝ _ E (fst ℝ ℝ Z)).continuous.continuousAt).add
      ((a.near_fderiv le_rfl).map
        ((compL ℝ _ _ E).flip (snd ℝ ℝ Z)).continuous.continuousAt)
    exact d.congr (hf.mono fun k => (joint (k.differentiableAt (by decide))).symm)
  refine .succ a.near hf hg (.zero (.const _) h ?_ ?_)
  · filter_upwards [hf] with _ t using t.fderiv_right (by decide)
  · exact hg.fderiv_right (by decide)

namespace Band

variable [Tracks] (p : Band a c)

def S (r : Rig e) (c : Choir) (y : Sample) :=
  col r c (y.1 * (0 : ℝ) ^ c.r) y.2

lemma S_freeze (r : Rig e) (c : Choir) (y : Sample) :
    col r c (freeze c.r y).1 (freeze c.r y).2 = S r c y := by
  by_cases h : c.r = 0
  · simp [freeze, S, h]
  · simp [freeze, S, h, zero_pow h]

/-- Shadow amplitude before change of screen basis. -/
def shadow (i) (y : Sample) :=
  act (S r c y) (p.target i) +
  y.1 • (Complex.I ^ c.r • act (S r c y) (act (mark r c) (p.target i)))

lemma shadow_zero (i x) : p.shadow i (0,x) = act (r.L x) (p.target i) := by
  simp [shadow, S, col_zero]

def turn (r : Rig e) (c : Choir) (x : Z) : Mat 10 2 :=
  ∑ j, δ (D r c j).L x

lemma dS (r : Rig e) (c : Choir) (x) :
    HasDerivAt (fun s => S r c (s,x)) ((0 : ℝ) ^ c.r • turn r c x) 0 := by
  simp only [S, turn, col, fuse, one_smul, mul_smul]
  exact hasDerivAt_linearize ..

lemma dshadow (i x) :
    deriv (fun s => p.shadow i (s,x)) 0 =
      (0 : ℝ) ^ c.r • act (turn r c x) (p.target i) +
        Complex.I ^ c.r • act (r.L x) (act (mark r c) (p.target i)) := by
  have d (z) : HasDerivAt (fun s => act (S r c (s,x)) z)
      ((0 : ℝ) ^ c.r • act (turn r c x) z) 0 := by
    have e := (act.flip z).hasFDerivAt.comp_hasDerivAt _ (dS r c x)
    rw [map_smul] at e
    exact e
  have k := (d (p.target i)).add ((hasDerivAt_id' _).smul
    ((d (act (mark r c) (p.target i))).const_smul (Complex.I ^ c.r)))
  simp only [zero_smul, one_smul, zero_add, Pi.smul_apply, S, zero_mul, col_zero] at k
  exact k.deriv

lemma damp [UIdx] (i x) :
    deriv (fun s => p.amp i (s,x)) 0 = ∑ j, (price c)⁻¹ • δ (p.voices i j) x := by
  rw [← Finset.smul_sum]
  exact (hasDerivAt_linearize (p.seed i x) ((price c)⁻¹ • ∑ j, δ (p.voices i j) x)).deriv

def partSlope (i j x) :=
  (0 : ℝ) ^ c.r • act (δ (D r c j).L x) (p.target i) +
    Complex.I ^ c.r • act (r.L x) (act ((p.row i j).symbol false) (p.target i))

lemma dshadow_sum (i x) :
    deriv (fun s => p.shadow i (s,x)) 0 = ∑ j, p.partSlope i j x := by
  have e : mark r c = ∑ j, (p.row i j).symbol false := rfl
  simp only [dshadow, turn, e, map_sum, sum_apply,
    Finset.smul_sum, partSlope, Finset.sum_add_distrib]

variable [Cusp.Engine] [Gear.Climate] [RetAPI]

lemma Plays.lead {p : Band a c} (g : p.Plays) (h : Pin a x) (i) :
    NearJet 1 (p.amp i) (p.shadow i) (0,x) (0,x) := by
  have j := g.amp_jet i h.gate (.const (0,x)) 1
  refine joint_near j.cd ?_ ?_ ?_
  · have cd : ContDiffAt ℝ 1 (S r c) (0,x) :=
      ((g.chord.col_cd h.gate).of_le (by decide)).comp
        (f := fun y : Sample => (y.1 * (0 : ℝ) ^ c.r, y.2)) (0,x)
        ((contDiffAt_fst.mul contDiffAt_const).prodMk contDiffAt_snd)
    have d (z) : ContDiffAt ℝ 1 (fun y => act (S r c y) z) (0,x) :=
      ((act.flip z).contDiff.contDiffAt).comp _ cd
    exact (d _).add (contDiffAt_fst.smul ((contDiffAt_const (c := Complex.I ^ c.r)).smul (d _)))
  · simp only [amp_zero, shadow_zero]
    exact (g.bed i).amp_base h
  · simp only [damp, dshadow_sum]
    exact tendsto_finsetSum _ fun j _ => (g.row i j).amp_tag h

end Band

/-! ## Normalizing and choosing a band -/

def tune (r : Rig e) (fr) := face (encode (r.s.I r.pose.e)) fr * r.L r.pose.e

def request (T : M2) (i) := liftC (T⁻¹ *ᵥ Pi.single i 1)

namespace Band
open SmoothBranching.Extensions

variable [Tracks] {p : Band a c} {T : M2}

open _root_.Matrix in
lemma shadow_eq (s : Stretch T) (t : p.target = request T) (i) :
    p.shadow i = (p.carrier T).lead c.r i := by
  funext y
  rw [shadow, t, request, act_liftC, act_liftC, act_liftC]
  simp only [mulVec_mulVec]
  have e : S r c y * (mark r c * T⁻¹) = S r c y * T⁻¹ * send T (mark r c) := by
    rw [send, Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹, ← Matrix.mul_assoc T⁻¹,
      (stretch_inv s).2.1, Matrix.one_mul]
  rw [e]
  simp only [mulVec_single_one, Carrier.lead, carrier, S_freeze]
  funext k
  change _ + (y.1 : ℂ) * (Complex.I ^ c.r * _) = _
  rw [← mul_assoc]
  rfl

variable [Cusp.Engine] [Gear.Climate] [RetAPI]

open ContinuousLinearMap in
theorem Plays.score (g : p.Plays) (h : Pin a r.pose.e)
    {U : Set Z} (u : IsCompact (closure U)) (m : ∀ x ∈ closure U, Early a x)
    {fr} (e : T = tune r fr) (s : Stretch T) (t : p.target = request T) :
    p.Score (p.carrier T) U fr where
  active x hx := g.active _ (m x (subset_closure hx)).gate
  muted x hx := g.muted _ (m x (subset_closure hx)).gate
  phase x _ := congrFun (phase_zero r c) x
  send := ⟨T, s, rfl⟩
  reads i := g.reads _ _ u m
  flash := {
    cd := ((g.chord.col_cd h.gate).of_le (by decide)).matrix_mul contDiffAt_const
    normalize := by
      change _ * (col r c 0 r.pose.e * T⁻¹) = _
      unfold tune at e
      rw [col_zero, ← Matrix.mul_assoc, ← e]
      exact (stretch_inv s).1
    null := g.chord.first h.gate (stretch_inv s).2.2 (fst ..)
    lorenz := g.chord.first h.gate (stretch_inv s).2.2 ((fst ..).comp (snd ..))
    gram := g.chord.first h.gate (stretch_inv s).2.2 ((snd ..).comp (snd ..))
    lead i := by
      rw [← shadow_eq s t]
      exact near_zero_iff.mp (g.lead h i).jnorm_sub
  }

end Band

/-! ## Conclusion -/

variable {U X : Set Z} {b : ℝ}

structure Window (r : Rig e) (U : Set Z) : Prop where
  zone : U ⊆ r.zone
  seen : ∃ η, 0 < η ∧ ∀ x ∈ U, Deployment.Seen r.f 1 η x

lemma window (q : Packet.Cloud r.s r.M r.pose r.deploy U 1) :
    Window r (closure U) :=
  ⟨fun _ hx => lt_trans (q.inside hx) (by norm_num : (-1 : ℝ) < 1.9), q.seen⟩

lemma Window.union (h : Window r U) (k : Window r X) : Window r (U ∪ X) where
  zone := union_subset h.zone k.zone
  seen := by
    obtain ⟨v, hv, p⟩ := h.seen
    obtain ⟨w, hw, s⟩ := k.seen
    refine ⟨_, lt_min hv hw, ?_⟩
    rintro x (e|e)
    · obtain ⟨_, a, b, d, f⟩ := p x e
      exact ⟨_, a, b, min_le_of_left_le d, min_le_of_left_le f⟩
    · obtain ⟨_, a, b, d, f⟩ := s x e
      exact ⟨_, a, b, min_le_of_right_le d, min_le_of_right_le f⟩

variable [Stage] [Cusp.Engine] [Gear.Climate] [Tracks]
  [SiteCore] [SiteData] [StoryAPI] [HeaderFace] [Frame.ReadingAPI]
  [RegularityAPI] [Focus.FocusAPI]

lemma Window.choose (h : Window r U) (g : r.SetUp) (hb : 0 < b) :
    ∃ a : Route r, a.Valid ∧ View a b U := by
  obtain ⟨η, hp, seen⟩ := h.seen

  have s := StoryAPI.story (StoryAPI.rendered.mp g.rendered).1
  obtain ⟨a, v, rfl, belt⟩ := Route.choose (g.solid s.coord_zero_iff) hb hp
  exact ⟨a, v, belt.le, h.zone, seen⟩

variable [TailAdapterAPI] [Focus.FadesAPI] [RetAPI] [StateAPI] [LawAPI] [Cusp.EmitAPI]
  [ProbeAPI] [StationAPI] [MoldAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI]

theorem mode (g : r.SetUp) (m : Packet.Music r.s r.M c) (hb : 0 < b)
    (q : Packet.Cloud r.s r.M r.pose r.deploy U 1)
    (pre : ∀ x ∈ closure U, x 0 < r.pose.z 0) {fr}
    (s : IsScreen (body (encode (r.s.I r.pose.e))) (r.pose.q r.s.site.shell r.pose.e) fr) :
    ∃ G f df, ModeReady r.s r.M b r.pose r.deploy c U fr G f df := by
  obtain ⟨a, h, view⟩ := (window q).choose g hb
  have n := subset_closure q.event
  have p := h.pin (view.see _ n) (pre _ n)
  have k := h.pairing (h.tuned g) p
  rw [r.u_encode k.good, h.solid.grad_event] at k
  have u : Stretch (tune r fr) := k.stretch s
  obtain ⟨_, w, t⟩ := Band.launch g h m (request (tune r fr))
  have e (x) (hx : x ∈ closure U) : Early a x :=
    let ⟨t, m⟩ := h.back (view.see x hx) (pre x hx) h.gap.2
    ⟨m, t⟩
  exact ⟨_, _, _, w.mode view (w.score p q.compact e rfl u t)⟩

variable [PolarAPI]

theorem pbh (g : r.SetUp) {t : Target} (ht : t.Valid r.s.site.shell r.pose) (col : Bool)
    (hb : 0 < b) (q : Packet.Cloud r.s r.M r.pose r.deploy U 1) (x : Window r X) :
    ∃ G k f, PBHReady r.s r.M b r.pose r.deploy t col U X G k f := by
  obtain ⟨a, h, view⟩ := ((window q).union x).choose g hb
  have n : r.pose.e ∈ closure U ∪ X := .inl (subset_closure q.event)
  obtain ⟨_, d, _, hit, reads⟩ := h.choose_pbh g (view.see _ n) (view.zone n) ht
  exact ⟨_, _, _, d.played.pbh view q.compact reads hit col⟩

theorem single_provider : SingleAPI where
  pbh {e s M _ l d _} col _ _ g v z t hb q _ u x :=
    pbh (r := (⟨s,M,l,d,false⟩ : Rig e)) ⟨g, v, z⟩ t col hb q
      ⟨fun _ h => lt_trans (u h) (by norm_num : (1.65 : ℝ) < 1.9), x⟩
  mode {e s M _ _ l d _ _} g v z m hb q pre s' :=
    mode (r := (⟨s,M,l,d,true⟩ : Rig e)) ⟨g, v, z⟩ m hb q pre s'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Generic.Waves.Solo.single_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo
