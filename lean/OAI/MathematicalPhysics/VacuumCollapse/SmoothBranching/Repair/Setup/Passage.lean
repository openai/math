module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart

/-!
# Passage to the other regular generators

The finite-past propagation argument of Ai2.3 and Aj2.3, and its reprise in
Al2.3. Inputs include the finite-past and ruling properties, and success in
a gate region (including a rim buffer); here we deal with field propagation,
not horizon regularity. As elsewhere in Repair, the result also works with
a cosmological constant; we use `FΛ = C = 0` for vacuum with the given Λ.

Main results, all giving *germs*:

* `Guided.aux`: auxiliary field smooth with vanishing gauge constraint
  throughout pre and on the regular rulings.
* `Guided.protect`: hence `Protected`, as required to run the repair.
* `Guided.repairedSmooth`: for the repaired metric (already through-face vacuum
  at finite regularity), again smoothness throughout pre and on the
  regular rulings.

As in Al, use the **same finite past sweep** after repair. Indeed the
compact sets swept out by auxiliary cones have the required local dependence
property for both metrics: that property only uses metric values on the set,
and these agree.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Setup

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open World Graph PDE

/-- Basic configuration with a horizon profile, finite past on the open pre
side, ruling properties, and smooth and gauge seeds inside the gate. -/
public structure Guided (s : Setup) (h : Horizon) : Prop extends s.Basic where
  agrees : s.H = h.toRadGraph
  basic : h.Basic s.k (Iio s.o)
  null : h.Null s.g (Iio s.o)
  finitePast : h.FinitePast s.g (Iio s.o)
  turn : h.Turn s.G (Iio s.o)
  gateSmooth {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → s.G.gap p < 0 →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s.g q
  gateGauge {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → s.G.gap p < 0 →
    ∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0

/-- Version allowing a smaller set of seeds in the gate (and making
no assumption that the rulings enter there). This suffices in
particular if one is only after pre-side conclusions. -/
public structure Guidance (s : Setup) (h : Horizon) (Seed : V 4 → Prop) :
    Prop extends s.Basic where
  agrees : s.H = h.toRadGraph
  basic : h.Basic s.k (Iio s.o)
  null : h.Null s.g (Iio s.o)
  finitePast : h.FinitePast s.g (Iio s.o)
  rim_seed {p : V 4} : p 0 < s.o → rim = rad (sp p) → Seed p
  seed_neg {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → Seed p → s.G.gap p < 0
  gateSmooth {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → Seed p →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s.g q
  gateGauge {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → Seed p →
    ∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0

/-! ## Compact past sweeps -/

private lemma compactPast [Lor.LimitAPI] {M : Mfd 4} {g : Lor M} {U : Set M} {t : M → ℝ}
    (hc : IsCompact U) (hg : g.GoodOn U) (ht : g.TemporalOn t U) (p : M) :
    IsCompact {q | g.Causal U q p} :=
  hc.of_isClosed_subset
    (((ht.stronglyCausal hg).isClosed_causal hg hc).preimage
      (continuous_id.prodMk (continuous_const (y := p))))
    (fun _ h => Lor.Causal.left_mem h)

private lemma stepPast [Lor.PathCalc] {a : V 4 → Mat 4 4} {U : Set (V 4)} {p q : V 4}
    (hg : (Lor.ofSlice a).GoodOn U) (hc : ContinuousAt a q)
    (hu : U ∈ 𝓝 q) (hp : (Lor.ofSlice a).Causal U q p) :
    PastStep a {y : V 4 | (Lor.ofSlice a).Causal U y p} q := by
  intro v ht hv
  let c (s : ℝ) := q + s • v
  have smooth : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have der (s) : deriv c s = v := by
    have hd : HasDerivAt (fun t : ℝ => t • v) v s :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
    exact HasDerivAt.deriv (hd.const_add q)
  have init : c 0 = q := by simp [c]
  have lim := smooth.continuous.tendsto 0
  rw [init] at lim
  have neg : ∀ᶠ x in 𝓝 q, bil (a x) v v < 0 :=
    (hc.bil continuousAt_const continuousAt_const).eventually (gt_mem_nhds hv)
  have near : ∀ᶠ s in 𝓝 0, c s ∈ U ∧ bil (a (c s)) v v < 0 :=
    lim.eventually ((eventually_mem_set.mpr hu).and neg)
  obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hl)] with h hh
  have neglt : l < -h := by simpa using neg_lt_neg hh.2
  have good (s) (hs : s ∈ Icc (-h) 0) :=
    sub (show s ∈ Ioo l r from ⟨neglt.trans_le hs.1, hs.2.trans_lt hr⟩)
  have seg : (Lor.ofSlice a).Chron U (c (-h)) (c 0) :=
    .of_deriv (neg_neg_of_pos hh.1) (fun _ _ => smooth.contDiffAt)
      (fun _ hs => (good _ hs).1)
      (fun s hs => by rw [der]; exact ⟨(good _ hs).2, ht⟩)
  rw [init, show c (-h) = q - h • v by simp [c, sub_eq_add_neg]] at seg
  exact (seg.causal hg).trans hp

private lemma compactChamber {T u : ℝ} : IsCompact (chamber (Icc T u)) :=
  (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := T) (b := u)).prod isCompact_annulus)

private lemma radiusContinuous : Continuous (fun p : V 4 => rad (sp p)) :=
  continuous_rad.comp (txCLE 3).symm.continuous.snd

private lemma chamberNhds {T u : ℝ} {p : V 4}
    (lt : T < p 0) (gt : p 0 < u) (lo : rim < rad (sp p)) (hi : rad (sp p) < stop) :
    chamber (Icc T u) ∈ 𝓝 p :=
  inter_mem ((continuous_apply 0).continuousAt (Icc_mem_nhds lt gt))
    (radiusContinuous.continuousAt (Icc_mem_nhds lo hi))

/-- Interface between the past sweeps and the local PDE propagation results. -/
private structure Propagates (s : Setup) (t : ℝ) (Seed P : V 4 → Prop) : Prop where
  le : t ≤ s.o
  gate {p : V 4} : p 0 < t → rim ≤ rad (sp p) → Seed p → P p
  onCompact (K B : Set (V 4)) :
    IsCompact K → IsClosed B →
    (∀ p ∈ K, p 0 < t ∧ rim ≤ rad (sp p) ∧ s.depth p ≤ 0) →
    (∀ p ∈ K, p ∉ B → PastStep s.g K p) →
    (∀ p ∈ K, p ∈ B → P p) →
    ∀ p ∈ K, P p

namespace Guidance

variable {s : Setup} {h : Horizon} {Seed : V 4 → Prop} (D : s.Guidance h Seed)

private lemma eventually_lt {p : V 4} {t} (hp : p 0 < t) :
    ∀ᶠ q in 𝓝 p, q 0 < t :=
  (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hp)

include D

private lemma basic₂ : h.Basic 2 (Iio s.o) :=
  D.basic.of_le (by exact_mod_cast (show 2 ≤ 100 by decide).trans D.k_bound)

private lemma near : h.RegularNear s.g (Iio s.o) := by
  intro p hp _
  have lo : (1 : ℕ) ≤ s.k + 20 + 20 := by omega
  exact ⟨(D.cd hp).of_le (by exact_mod_cast lo), (eventually_lt hp).mono fun _ => D.temporal⟩

private lemma inside {p : V 4} (hp : p 0 < s.o) (hz : h.gap p ≤ 0) : rad (sp p) < stop :=
  (sub_nonpos.mp hz).trans_lt (D.basic.upper hp (rad_angle _))

variable [Lor.PathCalc] [Lor.LimitAPI] [Graph.BarrierAPI]
variable {t : ℝ} {P : V 4 → Prop} {p : V 4}

/-- A compact past sweep. Only need to check `P` at bottom feet. -/
private lemma fromBottom (A : Propagates s t Seed P)
    (hp : p 0 < t) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    {T : ℝ} (hT : T ≤ p 0)
    (bottom : ∀ q : V 4, (Lor.ofSlice s.g).Causal (chamber (Iio s.o)) q p →
      q 0 = T → rim ≤ rad (sp q) → h.gap q ≤ 0 → P q) :
    P p := by
  obtain ⟨u, hpu, hut⟩ := exists_between hp
  let U := chamber (Icc T u)
  let K := {q : V 4 | (Lor.ofSlice s.g).Causal U q p}
  let B := {q : V 4 | q 0 = T} ∪ {q | rim = rad (sp q)}

  have hU : ∀ q ∈ U, q 0 < s.o := fun _ hq => hq.1.2.trans_lt (hut.trans_le A.le)
  have sub : U ⊆ chamber (Iio s.o) := fun _ hq => ⟨hU _ hq, hq.2⟩
  have hs : ∀ q ∈ U, Sliced (s.g q) := fun _ hq => D.temporal (hU _ hq)
  have hc : ∀ q ∈ U, ContinuousAt s.g q := fun _ hq => (D.cd (hU _ hq)).continuousAt
  have hg : (Lor.ofSlice s.g).GoodOn U :=
    Lor.goodOn_ofSlice hs (fun _ hq => (hc _ hq).continuousWithinAt)
  have ht := Lor.temporalOn_ofSlice hs

  have hK : IsCompact K := compactPast compactChamber hg ht p
  have phere : p ∈ K := Lor.Causal.refl
    ⟨⟨hT, hpu.le⟩, hr, (D.inside (hp.trans_le A.le) hz).le⟩
  have hB : IsClosed B := (isClosed_eq (continuous_apply 0) continuous_const).union
    (isClosed_eq continuous_const radiusContinuous)

  -- Closed pre is a past set.
  have gap (q) (hq : q ∈ K) : h.gap q ≤ 0 :=
    D.null.outflow.causal_nonpos D.basic₂.reg D.near hU hq hz

  refine A.onCompact K B hK hB ?_ ?_ ?_ p phere
  · intro q hq
    have hqU : q ∈ U := Lor.Causal.left_mem hq
    rw [s.depth_eq, D.agrees]
    exact ⟨hqU.1.2.trans_lt hut, hqU.2.1, min_le_of_left_le (gap _ hq)⟩
  · intro q hq hn
    change (Lor.ofSlice s.g).Causal U q p at hq
    have hqU := hq.left_mem
    have lt := lt_of_le_of_ne hqU.1.1 fun e => hn (.inl e.symm)
    have lo := lt_of_le_of_ne hqU.2.1 fun e => hn (.inr e)
    have hi := D.inside (hU _ hqU) (gap _ hq)
    exact stepPast hg (hc _ hqU)
      (chamberNhds lt ((hq.temporal_le ht).trans_lt hpu) lo hi) hq
  · intro q hq hqb
    change (Lor.ofSlice s.g).Causal U q p at hq
    have hqU := hq.left_mem
    rcases hqb with he | he
    · exact bottom q (hq.mono sub) he hqU.2.1 (gap _ hq)
    · exact A.gate (hqU.1.2.trans_lt hut) hqU.2.1 (D.rim_seed (hU _ hqU) he)

/-- Ai2.3 and Aj2.3: choose the bottom. -/
private lemma sweep (A : Propagates s t Seed P)
    (hp : p 0 < t) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    (reg : h.gap p = 0 → ∃ T < p 0, Seed (h.cyl (T, h.mark p))) :
    P p := by
  -- Strict pre. By finite past there need be no bottom feet.
  have strict {x : V 4} (xt : x 0 < t) (xr : rim ≤ rad (sp x)) (xz : h.gap x < 0) : P x := by
    have xo := xt.trans_le A.le
    obtain ⟨t', early⟩ := D.finitePast x ⟨xo, xr, (D.inside xo xz.le).le⟩ xz
    obtain ⟨T, hT⟩ := exists_lt (min (x 0) t')
    obtain ⟨before, far⟩ := lt_min_iff.mp hT
    refine D.fromBottom A xt xr xz.le before.le (fun q hc he _ _ => ?_)
    exact (far.not_ge ((early q hc).trans he.le)).elim
  rcases hz.lt_or_eq with openPre | face
  · exact strict hp hr openPre

  -- On a regular ruling: choose a bottom where the ruling is strictly inside the
  -- gate. Every bottom foot is strict pre or, by rigidity, on this same ruling.
  obtain ⟨T, hT, seed⟩ := reg face
  apply D.fromBottom A hp hr hz hT.le
  intro q hc he qr qz
  have qt : q 0 < t := he.le.trans_lt (hT.trans hp)
  rcases qz.lt_or_eq with neg | zero
  · exact strict qt qr neg
  · apply A.gate qt qr
    have label := D.null.mark_eq D.basic₂ D.near (fun _ hq => hq.1) hc zero face
    rwa [← he, ← label, D.basic.cyl_mark (qt.trans_le A.le) zero] at seed

/-! ## Apply to the reduced Einstein system -/

variable [Ein.Evolution] {g' : V 4 → Mat 4 4}

private lemma via (ht : t ≤ s.o)
    (eq : ∀ {x : V 4}, x 0 < t → s.depth x ≤ 0 → g' x = s.g x)
    (wave : ∀ {x : V 4}, x 0 < t → rim ≤ rad (sp x) → s.depth x ≤ 0 →
      ContDiffAt ℝ 22 g' x ∧ (∀ᶠ y in 𝓝 x, Sliced (g' y)) ∧ Ein.FΛ s.lam s.S g' =ᶠ[𝓝 x] 0)
    (hp : p 0 < t) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    (reg : h.gap p = 0 → ∃ T < p 0, Seed (h.cyl (T, h.mark p))) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g' q := by
  refine D.sweep (P := fun x => ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g' y)
    ⟨ht, ?_, ?_⟩ hp hr hz reg
  · -- Inherit the seed by agreement inside the gate.
    intro x xt xr seed
    have xo := xt.trans_le ht
    have agree : g' =ᶠ[𝓝 x] s.g := by
      filter_upwards [eventually_lt xt, D.G.reg.eventually_neg xo (D.seed_neg xo xr seed)] with y yt yn
      apply eq yt
      rw [s.depth_eq]
      exact min_le_of_right_le yn.le
    filter_upwards [D.gateSmooth xo xr seed, agree.eventuallyEq_nhds] with y hy ey
    exact hy.congr_of_eventuallyEq ey
  · intro K B hK hB loc step data
    have sol (x) (hx : x ∈ K) := wave (loc x hx).1 (loc x hx).2.1 (loc x hx).2.2
    exact Ein.Evolution.smooth_upgrade s.lam hK hB
      (fun x hx => (eventually_lt ((loc x hx).1.trans_le ht)).mono fun _ => D.smooth)
      (fun x hx => (sol x hx).1)
      (fun x hx => (sol x hx).2.1)
      (fun x hx => (sol x hx).2.2)
      (fun x hx hn => (step x hx hn).congr (eq (loc x hx).1 (loc x hx).2.2).symm)
      (fun x hx => data x hx.1 hx.2)

/-- Ai2.3 / Aj2.3: smooth auxiliary passage, including vanishing gauge. -/
public theorem aux
    (hp : p 0 < s.o) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    (reg : h.gap p = 0 → ∃ T < p 0, Seed (h.cyl (T, h.mark p))) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s.g q) ∧
    (∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0) := by
  have k : (22 : ℕ∞ω) ≤ ↑(s.k + 20 + 20 : ℕ) := by
    exact_mod_cast (show 22 ≤ s.k + 20 + 20 by omega)
  have sliced {x : V 4} (hx : x 0 < s.o) : ∀ᶠ y in 𝓝 x, Sliced (s.g y) :=
    (eventually_lt hx).mono fun _ => D.temporal
  constructor
  · exact D.via le_rfl (fun _ _ => rfl)
      (fun xt xr d => ⟨(D.cd xt).of_le k, sliced xt, D.wave xt xr d⟩)
      hp hr hz reg
  · refine D.sweep (P := fun x => Ein.C s.S s.g =ᶠ[𝓝 x] 0)
      ⟨le_rfl, D.gateGauge, ?_⟩ hp hr hz reg
    intro K B hK hB loc step data x hx
    have germ := Ein.Evolution.vanish_nhds s.lam hK hB
      (fun y hy => (D.smooth (loc y hy).1).of_le (by decide))
      (fun y hy => (D.cd (loc y hy).1).of_le ((show 3 ≤ (22 : ℕ∞ω) by decide).trans k))
      (fun y hy => sliced (loc y hy).1)
      (fun y hy => D.wave (loc y hy).1 (loc y hy).2.1 (loc y hy).2.2)
      step (fun y hy => data y hy.1 hy.2) x hx
    exact germ.mono fun _ => And.left

/-- Al2.3: smooth passage again after repair. -/
public theorem repairedSmooth (r : s.Result g') {p : V 4}
    (hp : p 0 < s.topTime) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    (reg : h.gap p = 0 → ∃ T < p 0, Seed (h.cyl (T, h.mark p))) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g' q := by
  have top : s.topTime ≤ s.o := (half_lt_self D.o_pos).le
  have k : (22 : ℕ∞ω) ≤ s.k := by exact_mod_cast (show 22 ≤ 100 by decide).trans D.k_bound
  refine D.via top r.eq ?_ hp hr hz reg
  intro x xt xr d
  have vac := r.vacuum xt xr d
  exact ⟨vac.self_of_nhds.2.1.of_le k, vac.mono fun _ h => h.1, vac.mono fun _ h => h.2.2.1⟩

end Guidance

namespace Guided

variable {s : Setup} {h : Horizon} (D : s.Guided h)
include D

private lemma guidance : s.Guidance h (fun p => s.G.gap p < 0) where
  toBasic := D.toBasic
  agrees := D.agrees
  basic := D.basic
  null := D.null
  finitePast := D.finitePast
  rim_seed hp he := by
    have front := D.G.front hp
    exact sub_neg.mpr <| he.ge.trans_lt <| front.rim_lt.trans_le (front.lower (rad_angle _))
  seed_neg _ _ := id
  gateSmooth := D.gateSmooth
  gateGauge := D.gateGauge

private lemma enters {p : V 4} (hp : p 0 < s.o) (reg : h.gap p = 0 → h.mark p ≠ h.star)
    (face : h.gap p = 0) :
    ∃ T < p 0, s.G.gap (h.cyl (T, h.mark p)) < 0 := by
  obtain ⟨T, _, hT, seed⟩ := D.turn _ (D.basic.rad_mark hp) (reg face) (p 0)
  exact ⟨T, hT, seed⟩

variable [Lor.PathCalc] [Lor.LimitAPI] [Graph.BarrierAPI] {p : V 4}
variable [Ein.Evolution] {g' : V 4 → Mat 4 4}

/-- Ai2.3 / Aj2.3: smooth auxiliary passage, including vanishing gauge. -/
public theorem aux
    (hp : p 0 < s.o) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    (reg : h.gap p = 0 → h.mark p ≠ h.star) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s.g q) ∧
    (∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0) := by
  exact D.guidance.aux hp hr hz (D.enters hp reg)

/-- Vanishing gauge as needed for repair. -/
public theorem protect : s.Protected where
  toBasic := D.toBasic
  gauge hp hr depth := by
    rw [s.depth_eq, D.agrees] at depth
    rcases min_lt_iff.mp depth with pre | gate
    · exact (D.aux hp hr pre.le (fun e => (pre.ne e).elim)).2
    · exact D.gateGauge hp hr gate

/-- Al2.3: smooth passage again after repair. -/
public theorem repairedSmooth (r : s.Result g') {p : V 4}
    (hp : p 0 < s.topTime) (hr : rim ≤ rad (sp p)) (hz : h.gap p ≤ 0)
    (reg : h.gap p = 0 → h.mark p ≠ h.star) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g' q := by
  have top : s.topTime ≤ s.o := (half_lt_self D.o_pos).le
  exact D.guidance.repairedSmooth r hp hr hz (D.enters (hp.trans_le top) reg)

end Guided

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Setup
