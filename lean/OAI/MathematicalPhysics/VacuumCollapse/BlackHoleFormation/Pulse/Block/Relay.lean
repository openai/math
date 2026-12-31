module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Join
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Short
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchShift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Clearance
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Margin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.BoxDensity
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriScaling

/-!
# Passing data along AP blocks

Common preparations for crossing and joining:

* cues and traces on overlaps;
* widening domains (strict outflow);
* data and corner compatibility at entry/exit;
* comparing fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Trace restart, translation, and agreement on windows

These are thin wrappers over the scri API, convenient when checking both
the field on scri and the next set of charges from the same program.
-/

section

variable {e : ℝ} {L L' : Tilt} {S S' : Beam} {a : ℝ} {b b' : Q → Bill}

lemma sky_germ {I : Set ℝ} (ho : IsOpen I)
    (hS : ∀ v ∈ I, ∀ u, u ≠ 0 → S (v, u) = S' (v, u))
    {v : ℝ} (hv : v ∈ I) {u : Q} (hu : u ≠ 0) :
    S =ᶠ[𝓝 (v, u)] S' := by
  filter_upwards [continuousAt_fst (ho.mem_nhds hv),
    continuousAt_snd.eventually_ne hu] with z hv hu
  exact hS _ hv _ hu

lemma lapse_germ {I : Set ℝ} (ho : IsOpen I) (hL : EqOn L L' I)
    {p : Pt} (hp : p.v ∈ I) :
    lapse L =ᶠ[𝓝 p] lapse L' := by
  filter_upwards [continuousAt_fst.fst (ho.mem_nhds hp)] with z hz
  change aim (L z.v) _ = aim (L' z.v) _
  rw [hL (show z.v ∈ I from hz)]

lemma trace_agree (e : ℝ) {I : Set ℝ} (ho : IsOpen I)
    (hc : I.OrdConnected) (ha : a ∈ I)
    (hL : EqOn L L' I)
    (hS : ∀ v ∈ I, ∀ u, u ≠ 0 → S (v, u) = S' (v, u))
    (hb : ∀ u, u ≠ 0 → b u = b' u)
    {v : ℝ} (hv : v ∈ I) {u : Q} (hu : u ≠ 0) :
    pay e L S a b (v, u) = pay e L' S' a b' (v, u) ∧
    broadcast e L S a b (v, u) = broadcast e L' S' a b' (v, u) := by
  have hl (v : ℝ) (hv : v ∈ I) : L =ᶠ[𝓝 v] L' :=
    Eventually.mono (ho.mem_nhds hv) (fun _ hw => hL hw)
  have hp : pay e L S a b (v, u) = pay e L' S' a b' (v, u) :=
    Trace.pay_congr e hu (fun q hq hqu =>
      let hq' := hc.uIcc_subset ha hv hq
      ⟨hl q.1 hq', sky_germ ho hS hq' hqu⟩) hb
  refine ⟨hp, ?_⟩
  rw [broadcast, broadcast, hp,
      Trace.emit_congr e (p := (v, u)) (hl v hv) (sky_germ ho hS hv hu)]

lemma trace_restart
    (hl : Live L S univ) (hb : Cash b) {t : ℝ}
    (hj : ∀ u, u ≠ 0 → b' u = pay e L S a b (t, u))
    (v : ℝ) {u : Q} (hu : u ≠ 0) :
    pay e L S t b' (v, u) = pay e L S a b (v, u) ∧
    broadcast e L S t b' (v, u) = broadcast e L S a b (v, u) := by
  have hp : pay e L S a b (v, u) = pay e L S t b' (v, u) :=
    Trace.recover_pay hu (fun q _ hq =>
      let H := Trace.sound e (a := a) (p := q) (hl.mono (subset_univ _)) hb hq
      ⟨H.cdPay.of_le (by simp), H.laws⟩) hj
  exact ⟨hp.symm, congrArg (emit e L S (v, u)) hp.symm⟩

lemma trace_stretch (r t e : ℝ) (L : Tilt) (S : Beam)
    (a : ℝ) (b : Q → Bill) (p : Sky) :
    let L' := fun v => L (t + r ^ 2 * v)
    let S' := fun q => S (Sky.stretch r t q)
    let b' := fun u => (b u).stretch r
    pay (r * e) L' S' a b' p =
      (pay e L S (t + r ^ 2 * a) b (p.stretch r t)).stretch r ∧
    broadcast (r * e) L' S' a b' p =
      (broadcast e L S (t + r ^ 2 * a) b (p.stretch r t)).stretch r := by
  dsimp only
  refine ⟨Trace.stretch_pay .., ?_⟩
  rw [broadcast, Trace.stretch_pay, broadcast]
  exact Trace.stretch_emit _ _ _ _ (.refl _ _) (.refl _ _)

lemma bill_stretch_one (b : Bill) : b.stretch 1 = b := by
  simp only [Bill.stretch, Complex.ofReal_one, one_pow, one_mul]

lemma trace_shift (t e : ℝ) (L : Tilt) (S : Beam)
    (a : ℝ) (b : Q → Bill) (v : ℝ) (u : Q) :
    let L' := fun v => L (v + t)
    let S' := fun q : Sky => S (q.1 + t, q.2)
    pay e L' S' a b (v, u) = pay e L S (a + t) b (v + t, u) ∧
    broadcast e L' S' a b (v, u) = broadcast e L S (a + t) b (v + t, u) := by
  simpa only [Sky.stretch, one_pow, one_mul, State.stretch_one, bill_stretch_one,
    show ∀ x, t + x = x + t from add_comm t] using trace_stretch 1 t e L S a b (v, u)

/-- Read the old trace starting from a later quiet face. -/
lemma trace_later
    (hl : Live L S univ) (hb : Cash b) {t : ℝ}
    (hj : ∀ u, u ≠ 0 → b' u = pay e L S 0 b (t, u))
    {I : Set ℝ} (ho : IsOpen I) (hc : I.OrdConnected) (ha : 0 ∈ I)
    (hL : EqOn L' (fun v => L (v + t)) I)
    (hS : ∀ v ∈ I, ∀ u, u ≠ 0 → S' (v, u) = S (v + t, u))
    {v : ℝ} (hv : v ∈ I) {u : Q} (hu : u ≠ 0) :
    pay e L' S' 0 b' (v, u) = pay e L S 0 b (v + t, u) ∧
    broadcast e L' S' 0 b' (v, u) = broadcast e L S 0 b (v + t, u) := by
  obtain ⟨p1, s1⟩ := trace_agree e ho hc ha hL (S' := fun q => S (q.1 + t, q.2))
    hS (b := b') (b' := b') (fun _ _ => rfl) hv hu
  obtain ⟨p2, s2⟩ := trace_shift t e L S 0 b' v u
  rw [zero_add] at p2 s2
  obtain ⟨p3, s3⟩ := trace_restart hl hb hj (v + t) hu
  exact ⟨p1.trans (p2.trans p3), s1.trans (s2.trans s3)⟩

namespace Face

variable {x : Face}

lemma stretch_one (x : Face) : x.stretch 1 = x := by
  simp only [stretch, one_pow, Complex.ofReal_one, one_mul]

lemma stretch_mul (x : Face) (r t : ℝ) : x.stretch (r * t) = (x.stretch t).stretch r := by
  simp only [stretch, mul_pow, Complex.ofReal_mul, mul_assoc]

lemma Proper.stretch (h : x.Proper) (r : ℝ) : (x.stretch r).Proper :=
  ⟨h.cash.stretch _, h.spin⟩

/-- Compatibility away from the corner is provided by the prescription. -/
lemma works {k : ℕ∞ω} {B : Box} (hb : B.bot = 0) (hx : x.Proper)
    (hl : Live L S univ)
    (hc : (x.problem e L S).Corner k B) (δ : ℝ) :
    (x.problem e L S).Works k B δ := by
  refine ⟨isInv_lapse _, fun p _ => fderiv_lapse_dw _ p,
    fun _ w => hx.spin w,
    Trace.equiv_broadcast e L _ hl.spin hx.cash,
    ?_, fun _ => hc, fun hn => False.elim (hn hb)⟩
  rintro _ ⟨⟨v, w⟩, u⟩ hp
  have he : w = 0 := hp.2.trans (congrFun hb _)
  subst w
  exact (Trace.sound e (a := 0) (p := (v, u)) (hl.mono (subset_univ _)) hx.cash hp.1.2.2).eqs

end Face

end

/-!
## Outflow collars

The roof is strictly spacelike. By radial invariance of solutions
we get strict spacelikeness uniformly on compact parameter sets,
so may widen and even slightly steepen the roof.
-/

section

namespace Cell
open SmoothBranching.Extensions

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {c : Cell P} {d : Cue P} {k : ℕ} {K : Set P} {e : P → ℝ} {x y : P → Face}

/-! ### The shape alone -/

structure Height (c : Cell P) (d : Cue P) (δ : ℝ) : Prop where
  cd (v) : v ∈ Icc 0 (d.T + δ) → ∀ᶠ t in 𝓝 v, ContDiffAt ℝ ∞ c.top t
  pos (v) : v ∈ Icc 0 (d.T + δ) → δ < c.top v
  tiny : c.Small d → ∀ v ∈ Icc 0 (d.T + δ), c.top v + δ < 2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma height (h : (c.box d).Good) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), c.Height d δ := by
  suffices ha : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ v ∈ Icc 0 (d.T + δ),
      (∀ᶠ t in 𝓝 v, ContDiffAt ℝ ∞ c.top t) ∧
      δ < c.top v ∧ (c.Small d → c.top v + δ < 2) from
    (ha.filter_mono nhdsWithin_le_nhds).mono fun _ ha =>
      ⟨fun v hv => (ha v hv).1, fun v hv => (ha v hv).2.1, fun h v hv => (ha v hv).2.2 h⟩
  have hm : Tendsto (fun δ => d.T + δ) (𝓝 0) (𝓝 d.T) := by
    simpa only [add_zero] using (continuous_id'.tendsto 0).const_add d.T
  refine eventually_ball_Icc tendsto_const_nhds hm fun v hv => ?_
  have hs : Tendsto (fun z : ℝ × ℝ => c.top z.2) (𝓝 0 ×ˢ 𝓝 v) (𝓝 (c.top v)) :=
    (h.tidy.cont_top hv).tendsto.comp tendsto_snd
  refine Eventually.and
    (tendsto_snd.eventually (eventually_eventually_nhds.mpr (h.cd_top v hv)))
    (Eventually.and (tendsto_fst.eventually_lt hs (h.depth v hv)) ?_)
  by_cases hb : c.Small d
  · exact ((hs.add tendsto_fst).eventually_lt tendsto_const_nhds (by rw [add_zero]; exact hb _ hv)).mono
      fun _ hz _ => hz
  · exact Eventually.of_forall fun _ hk => (hb hk).elim

/-! ### Outflow collars -/

lemma small_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin

lemma small_le {a : ℝ} (h : 0 < a) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ a :=
  (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds

abbrev speedAt (c : Cell P) (d : Cue P) (p : P) (z : Pt) : ℝ :=
  (c.u p z).speed z.w (lapse d.L z)

structure Collar (c : Cell P) (k : ℕ) (d : Cue P) (p : P) (δ : ℝ) : Prop where
  cd : ∀ z ∈ ((c.box d).grow δ).set, ContDiffAt ℝ k (Function.uncurry c.u) (p, z)
  slope : Clearance (lapse d.L) (c.u p) (c.box d) δ

lemma Collar.shrink {p : P} {δ ε : ℝ} (h : c.Collar k d p δ) (he : ε ≤ δ) :
    c.Collar k d p ε :=
  ⟨fun z hz => h.cd z ((c.box d).grow_mono he hz), h.slope.shrink he⟩

lemma plays_of_collar (hd : d.Good K) (hb : (c.box d).Good)
    {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ p ∈ K, c.Collar k d p δ)
    (hr : ∀ᶠ p in 𝓝ˢ K, c.Run k d p (e p) (x p) (y p) δ) :
    c.Plays k K e d x y :=
  ⟨hd, hb, fun p hp v hv u hu =>
    (hc p hp).slope.clear hδ.le ((v, c.top v), u)
      ⟨hv, ⟨(hb.depth _ hv).le, le_rfl⟩, hu⟩ rfl,
    fun _ hz => (hc _ hz.1).cd _ ((c.box d).subset_grow hδ.le hz.2), δ, hδ, hr⟩

lemma Plays.fenced (h : c.Plays k K e d x y) {p : P} (hp : p ∈ K) :
    (d.problem p (e p) (x p)).Fenced (c.box d) (c.u p) := by
  refine ⟨?_, fun hn => (hn rfl).elim⟩
  rintro ⟨⟨v, w⟩, u⟩ hz hw
  obtain rfl : w = c.top v := hw
  exact h.out p hp v hz.1 u hz.2.2

lemma Plays.collar_perturb (h : c.Plays k K e d x y) (hK : IsCompact K)
    {ι : Type} {l : Filter ι} {U : ι → P → Pt → State}
    (hc : Strong k K d l (fun i => ⟨c.top, U i⟩) c)
    (he : ∀ᶠ z in l ×ˢ 𝓝ˢ K, IsEquiv (U z.1 z.2)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ z in l ×ˢ 𝓝ˢ K, Collar ⟨c.top, U z.1⟩ k d z.2 δ := by
  have slope := clear_margin hK h.box (isInv_lapse d.L) he
    (s := c.u) (fun _ hp => (h.fenced hp).top)
    (fun z hz =>
      let a := h.solves.self_of_nhdsSet _ hz.1
      ⟨(contDiffAt_lapse h.good.cdL.contDiffAt hz.2.1.2.2).continuousAt,
        (a.onSet _ hz.2.1).full.good, (hc z ⟨hz.1, hz.2.1⟩).self_of_nhds.tendsto⟩)
  have cd := StrongNear.fatten_cd hc hK h.box.tidy (he.mono fun _ h => h.radialSpin)
  filter_upwards [small_pos, slope, cd] with δ pos slope cd
  filter_upwards [slope, cd] with _ hs hc
  exact ⟨fun z hz => hc z ((c.box d).grow_subset_fatten pos.le hz), hs⟩

lemma Plays.strong {ι : Type} {l : Filter ι} (h : c.Plays k K e d x y) : Strong k K d l (fun _ => c) c :=
  fun z hz => ((h.cd _ hz).eventually (by simp)).mono fun _ hc => hc.tendsCAt

lemma Plays.collar (h : c.Plays k K e d x y) (hK : IsCompact K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ p in 𝓝ˢ K, c.Collar k d p δ :=
  (h.collar_perturb hK (l := pure ()) (U := fun _ => c.u) h.strong
    (tendsto_snd.eventually h.equiv)).mono fun _ hc => hc.curry

lemma Plays.grown (h : c.Plays k K e d x y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ p in 𝓝ˢ K, c.Run k d p (e p) (x p) (y p) δ := by
  obtain ⟨ε, hε, he⟩ := h.margin
  exact (small_le hε).mono fun _ hle => he.mono fun _ hp => hp.shrink hle

/-! ### Support -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue.Good.nearby (h : d.Good K) :
    ∀ᶠ p in 𝓝ˢ K, d.Good {p} := by
  obtain ⟨δ, hδ, h1, h2, h3⟩ := h.ends
  filter_upwards [h3.eventually_nhdsSet, h.cdS.eventually_nhdsSet, h.weight.eventually_nhdsSet]
    with p h3 hc hw
  rw [← nhdsSet_singleton] at h3 hc hw
  exact ⟨h.pos, h.cdL, h.tilt_pos, ⟨δ, hδ, h1, h2, h3⟩, hc, hw⟩

lemma Plays.nearby (h : c.Plays k K e d x y) :
    ∀ᶠ p in 𝓝ˢ K, c.Plays k {p} e d x y := by
  refine eventually_nhdsSet_iff_forall.mpr fun p hp => ?_
  have hp' := h.shrink (singleton_subset_iff.mpr hp)
  obtain ⟨δ, pos, col, run⟩ := (small_pos.and
    ((hp'.collar isCompact_singleton).and hp'.grown)).exists
  have good := hp'.good.nearby
  rw [nhdsSet_singleton] at col run good
  filter_upwards [good, col, run.eventually_nhds] with q good col run
  exact plays_of_collar good h.box pos (by rintro _ rfl; exact col) (by rwa [nhdsSet_singleton])

lemma Plays.widen (h : c.Plays k K e d x y) (hK : IsCompact K) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (c.wider t).Plays k K e d x y := by
  obtain ⟨δ, hδ, hH, hc, hg⟩ :=
    (small_pos.and ((height h.box).and ((h.collar hK).and h.grown))).exists
  filter_upwards [eventually_ge_nhds (neg_lt_zero.mpr hδ), eventually_le_nhds (half_pos hδ)] with t ht ht'
  have tδ := ht'.trans (half_le_self hδ.le)
  have sub : Icc 0 d.T ⊆ Icc 0 (d.T + δ) := Icc_subset_Icc le_rfl (le_add_of_nonneg_right hδ.le)
  refine ⟨h.good, ?_, ?_, ?_, ?_⟩
  · exact ⟨h.good.pos,
      fun v hv => by
        change 0 < c.top v + t
        linarith only [ht, hH.pos v (sub hv)],
      h.box.cd_bot,
      fun v hv => (h.box.cd_top v hv).mono fun _ h => h.add contDiffAt_const⟩
  · intro p hp v hv u hu
    have hs := (hc.self_of_nhdsSet p hp).slope ((v, c.top v + t), u) (sub hv)
      ⟨add_le_add le_rfl ht, add_le_add le_rfl tδ⟩ hu
    change deriv (fun v => c.top v + t) v < c.speedAt d p ((v, c.top v + t), u)
    rw [deriv_add_const]
    exact lt_of_le_of_lt (le_add_of_nonneg_right hδ.le) hs
  · rintro ⟨p, z⟩ ⟨hp, hv, hw, hu⟩
    exact (hc.self_of_nhdsSet p hp).cd z ⟨sub hv, ⟨hw.1, hw.2.trans (add_le_add le_rfl tδ)⟩, hu⟩
  · have le (v) : c.top v + t + δ / 2 ≤ c.top v + δ := by linarith only [ht']
    refine ⟨δ / 2, half_pos hδ, hg.mono fun p hp =>
      { hp with
        solves := hp.solves.mono rfl rfl ?_
        psi w hw := hp.psi w ⟨hw.1, hw.2.trans (le _)⟩ }⟩
    rintro z ⟨hv, hw, hu⟩
    exact ⟨⟨hv.1, hv.2.trans (add_le_add le_rfl (half_le_self hδ.le))⟩,
      ⟨hw.1, hw.2.trans (le _)⟩, hu⟩

end Cell

end

/-!
## Passing data at cell endpoints

Compatibility at entry uses the data on the quiet part of the cue.
At exit we recover it anew from the solution itself: even if the
scale of the next cell will be completely different we need keep
only a germ-dependence at the corner.
-/

section

variable {P : Type} {d : Cue P} {p : P}

namespace Cue

/-- Pointwise version of cue assumptions. -/
structure Tone (d : Cue P) (p : P) : Prop where
  live : Live d.L (d.S p) univ
  first : ∃ a : ℝ, 0 < a ∧ ∀ v < a, d.L v = d.start ∧ ∀ u, u ≠ 0 → d.S p (v, u) = 0
  last : ∃ a : ℝ, a < d.T ∧ ∀ v > a, d.L v = d.finish ∧ ∀ u, u ≠ 0 → d.S p (v, u) = 0

lemma Good.tone [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} (h : d.Good K) :
    ∀ᶠ p in 𝓝ˢ K, d.Tone p := by
  obtain ⟨δ, hδ, h1, h2, h3⟩ := h.ends
  filter_upwards [h.live, h3] with p hl hs
  exact ⟨hl, ⟨δ, hδ, fun v hv => ⟨h1 v hv.le, hs v (.inl hv.le)⟩⟩,
    ⟨d.T - δ, sub_lt_self _ hδ, fun v hv => ⟨h2 v hv.le, hs v (.inr hv.le)⟩⟩⟩

end Cue

variable {x y : Face} {e : ℝ} {k : ℕ}

/-! ### Entry -/

variable {L L' : Tilt} {S S' : Beam} {a : ℝ}
variable {T T' : ℝ} {g g' : ℝ → ℝ} {n : ℕ∞ω}

lemma Face.corner_change (ha : 0 < a)
    (hL : ∀ v < a, L v = L' v)
    (hS : ∀ v < a, ∀ u, u ≠ 0 → S (v, u) = S' (v, u))
    (ht : 0 ≤ T) (hg : 0 ≤ g 0)
    (hc : (x.problem e L S).Corner n ⟨0, T, 0, g⟩) :
    (x.problem e L' S').Corner n ⟨0, T', 0, g'⟩ := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  rintro ⟨⟨v, w⟩, u⟩ hz
  obtain rfl : v = 0 := hz.1.2
  obtain rfl : w = 0 := hz.2.2
  let z : Pt := ((0, 0), u)
  have hm : z ∈ (⟨0, T, 0, g⟩ : Box).set := ⟨⟨le_rfl, ht⟩, ⟨le_rfl, hg⟩, hz.1.1.2.2⟩
  have hv : ∀ᶠ q in 𝓝 z, q.v < a := continuousAt_fst.fst.eventually (eventually_lt_nhds ha)
  filter_upwards [hs z ⟨⟨hm, rfl⟩, ⟨hm, rfl⟩⟩, hv] with q hq hv
  refine ⟨hq.1, fun h => ?_⟩
  have hh := hq.2 h
  have he : EqOn L L' (Iio a) := fun v => hL v
  exact ⟨hh.full.congr (.refl _ _) (lapse_germ isOpen_Iio he hv), hh.left, fun hw =>
    (hh.bot hw).trans (trace_agree e isOpen_Iio ordConnected_Iio ha he hS
      (b := x.bill) (b' := x.bill) (fun _ _ => rfl) hv h.2.2).2⟩

lemma Cue.Tone.works_of_corner (h : d.Tone p) (hx : x.Proper)
    (hc : (x.problem e (fun _ => d.start) 0).Corner n ⟨0, 1, 0, 1⟩) (δ : ℝ) :
    (d.problem p e x).Works n ⟨0, T, 0, g⟩ δ := by
  obtain ⟨a, ha, hd⟩ := h.first
  exact Face.works rfl hx h.live (Face.corner_change ha (fun v hv => (hd v hv).1.symm)
    (fun v hv u hu => ((hd v hv).2 u hu).symm) zero_le_one zero_le_one hc) δ

lemma Cue.Tone.works (h : d.Tone p) (hx : x.Ready k e d.start) (δ : ℝ) :
    (d.problem p e x).Works k ⟨0, T, 0, g⟩ δ :=
  h.works_of_corner hx.toProper hx.corner δ

variable {δ : ℝ}

lemma corner_of_solves {P : Problem} {B : Box} {s : Pt → State}
    (hb : B.Good) (hδ : 0 < δ)
    (h : P.Solves k (B.grow δ) s) : P.Corner k B := by
  refine ⟨s, fun z hz => ?_⟩
  filter_upwards [hb.tidy.nhds_grow hz.1.1 hδ,
    ((h.ungrow hδ.le).cd z hz.1.1).eventually (by simp)] with q he cd
  exact ⟨cd, fun hq => (h.onSet q (he hq)).move rfl rfl⟩

namespace Cell

variable {c : Cell P}

lemma Run.enter (h : c.Run k d p e x y δ)
    (hd : d.Tone p) (hb : (c.box d).Good) (hδ : 0 < δ) :
    x.Ready k e d.start := by
  obtain ⟨a, ha, he⟩ := hd.first
  exact ⟨h.left, Face.corner_change ha (fun v hv => (he v hv).1)
    (fun v hv => (he v hv).2) hb.time.le (hb.depth 0 ⟨le_rfl, hb.time.le⟩).le
      (corner_of_solves hb hδ h.solves)⟩

/-! ### Exit -/

lemma cd_shift (n : ℕ∞ω) (t : ℝ) : ContDiff ℝ n (Pt.shift t) :=
  ((contDiff_fst.fst.add contDiff_const).prodMk contDiff_fst.snd).prodMk contDiff_snd

lemma Run.resumes (h : c.Run k d p e x y δ) (hl : Live d.L (d.S p) univ)
    {I : Set ℝ} (ho : IsOpen I) (hc : I.OrdConnected) (ha : 0 ∈ I)
    (hL : EqOn L (fun v => d.L (v + d.T)) I)
    (hS : ∀ v ∈ I, ∀ u, u ≠ 0 → S (v, u) = d.S p (v + d.T, u))
    {z : Pt} (hv : z.v ∈ I) (hz : z.shift d.T ∈ ((c.box d).grow δ).set) :
    (y.problem e L S).SolvesAt ⟨0, T, 0, g⟩ (fun z => c.u p (z.shift d.T)) z := by
  have hq := h.solves.onSet _ hz
  refine ⟨hq.full.shift.congr (.refl _ _) (lapse_germ ho hL hv).symm, ?_, fun hw =>
    (hq.bot hw).trans (trace_later hl h.left.cash
      (fun u hu => (h.paid u hu).symm) ho hc ha hL hS hv hz.2.2).2.symm⟩
  intro hv
  have he : z.shift d.T = ((d.T, z.w), z.u) := by rw [Pt.shift, show z.v = 0 from hv, zero_add]
  rw [he] at hz ⊢
  exact h.psi _ hz.2.1 _ hz.2.2

lemma Run.exit (h : c.Run k d p e x y δ)
    (hd : d.Tone p) (hb : (c.box d).Good) (hδ : 0 < δ) :
    y.Ready k e d.finish := by
  refine ⟨h.right, fun z => c.u p (z.shift d.T), ?_⟩
  rintro ⟨⟨v, w⟩, u⟩ hu
  obtain rfl : v = 0 := hu.1.2
  obtain rfl : w = 0 := hu.2.2
  obtain ⟨a, ha, he⟩ := hd.last
  let z : Pt := ((0, 0), u)
  have ht : d.T ∈ Icc 0 d.T := ⟨hb.time.le, le_rfl⟩
  have hz : z.shift d.T ∈ (c.box d).set := by
    rw [Pt.shift, show z.v = 0 from rfl, zero_add]
    exact ⟨ht, ⟨le_rfl, (hb.depth _ ht).le⟩, hu.1.1.2.2⟩
  have hv : ∀ᶠ q in 𝓝 z, q.v ∈ Ioi (a - d.T) :=
    continuousAt_fst.fst.eventually (eventually_gt_nhds (sub_neg.mpr ha))
  have cd := ((h.solves.ungrow hδ.le).cd _ hz).comp z (cd_shift _ _).contDiffAt
  filter_upwards [hv, cd.eventually (by simp),
    (cd_shift k _).continuous.continuousAt.eventually (hb.tidy.nhds_grow hz hδ)] with q hv cd hm
  exact ⟨cd, fun hq => h.resumes hd.live isOpen_Ioi ordConnected_Ioi (sub_neg.mpr ha)
    (fun v hv => (he (v + d.T) (sub_lt_iff_lt_add.mp hv)).1.symm)
    (fun v hv u hu => ((he (v + d.T) (sub_lt_iff_lt_add.mp hv)).2 u hu).symm) hv
    (hm ⟨add_nonneg hq.1 hb.time.le, hq.2⟩)⟩

/-! ### Reading an output face -/

/-- Recover a face in quiet times. This also fixes an extension for ψ₄. -/
def read (c : Cell P) (v : ℝ) (p : P) : Face where
  mass u := ((c.u p ((v, 0), u)).ψ 2).re
  third u := (c.u p ((v, 0), u)).ψ 3
  psi z := (c.u p ((v, z.1), z.2)).ψ 4

lemma read_spin (v : ℝ) (he : IsEquiv (c.u p)) : Weight 2 (c.read v p).psi :=
  fun w d u hd hu =>
    (congrArg (fun s => s.ψ 4) (he ((v, w), u) hu d hd)).trans (State.turn_ψ ..)

lemma run_read (hd : d.Tone p) (hx : x.Proper) (hb : (c.box d).Good) (hδ : 0 ≤ δ)
    (hs : (d.problem p e x).Solves k ((c.box d).grow δ) (c.u p)) :
    c.Run k d p e x (c.read d.T p) δ := by
  obtain ⟨a, ha, he⟩ := hd.last
  have ht : d.T ∈ Icc 0 d.T := ⟨hb.time.le, le_rfl⟩
  have bot (u) (hu : u ≠ 0) : c.u p ((d.T, 0), u) =
      emit e d.L 0 (d.T, u) (d.payEnd p e x u) := by
    rw [← Trace.emit_congr e (.refl _ d.L)
      (sky_germ isOpen_Ioi (fun v hv => (he v hv).2) ha hu)]
    exact ((hs.ungrow hδ).onSet ((d.T, 0), u) ⟨ht, ⟨le_rfl, (hb.depth _ ht).le⟩, hu⟩).bot rfl
  have paid (u) (hu : u ≠ 0) : d.payEnd p e x u = (c.read d.T p).bill u := by
    simp only [Face.bill, read, bot u hu, emit_ψ2, weyl2_zero, Complex.ofReal_re]
    rfl
  exact ⟨hs, hx, ⟨(Trace.cash_pay e (hd.live.mono (subset_univ _)) hx.cash).congr paid,
    read_spin _ hs.equiv⟩, paid, fun _ _ _ _ => rfl⟩

/-! ### Use with cell families -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {r : P → ℝ} {X Y : P → Face}

namespace Plays

lemma enter (h : c.Plays k K r d X Y) :
    ∀ᶠ p in 𝓝ˢ K, (X p).Ready k (r p) d.start := by
  obtain ⟨δ, hδ, hd⟩ := h.margin
  exact (hd.and h.good.tone).mono fun _ hp => hp.1.enter hp.2 h.box hδ

lemma exit (h : c.Plays k K r d X Y) :
    ∀ᶠ p in 𝓝ˢ K, (Y p).Ready k (r p) d.finish := by
  obtain ⟨δ, hδ, hd⟩ := h.margin
  exact (hd.and h.good.tone).mono fun _ hp => hp.1.exit hp.2 h.box hδ

lemma read (h : c.Plays k K r d X Y) : c.Plays k K r d X (c.read d.T) := by
  obtain ⟨δ, hδ, hd⟩ := h.margin
  exact { h with margin := ⟨δ, hδ, (hd.and h.good.tone).mono fun _ hp =>
    run_read hp.2 hp.1.left h.box hδ.le hp.1.solves⟩ }

lemma reference (h : c.Plays k K r d X Y) :
    Problem.Reference k K (c.box d) (fun p => d.problem p (r p) (X p)) c.u := by
  obtain ⟨δ, hδ, hd⟩ := h.margin
  refine ⟨h.cd, fun _ hp => h.fenced hp, δ, hδ, ?_⟩
  filter_upwards [hd, h.good.tone, h.enter] with p hd ht hx
  exact ⟨ht.works hx δ, hd.solves, fun hn => (hn rfl).elim⟩

end Plays

end Cell

end

/-! ## Field comparison on a box -/

section
variable {s t : Pt → State} {B : Box} {k : ℕ}

/-- We only have equality up to a closed boundary. Use C¹ to transfer
the equations from the interior. -/
lemma full_transfer (hk : 1 ≤ k) (hb : B.Good) {z : Pt} (hz : z ∈ B.set)
    {L : Tilt} (hL : ContDiff ℝ ∞ L)
    (hs : ContDiffAt ℝ k s z) (ht : ContDiffAt ℝ k t z)
    (he : EqOn s t B.set)
    {e : ℝ} (h : FullAt e (lapse L) s z) :
    FullAt e (lapse L) t z := by
  have hk : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  exact hb.full_box hz
    ((contDiffAt_lapse hL.contDiffAt hz.2.2).differentiableAt (by simp))
    (hs.of_le hk) (ht.of_le hk) h (.of_forall fun _ hz => he hz)

lemma unique [GoursatAPI] (hk : 2 ≤ k) (hb : B.Good) {L : Tilt} (hL : ContDiff ℝ ∞ L)
    {P : Problem} (he : P.l = lapse L) (hf : P.Out B s)
    (hs : P.Solves k B s) (ht : P.Solves k B t) :
    EqOn s t B.set :=
  have hk : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  GoursatAPI.unique hb
    (he ▸ fun z hz => (contDiffAt_lapse hL.contDiffAt hz.2.2).of_le
      (WithTop.coe_le_coe.mpr le_top))
    hf (hs.of_le hk) (ht.of_le hk)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
