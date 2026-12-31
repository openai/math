module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Width.Barrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.RepairWidthAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Setup.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Enlarging the region protected by a repair

See Al2.

We use the variable-width strict barrier. It suffices to show
that the *auxiliary* is gauge vacuum and smooth in the added
(strict) strip. Then this becomes a legitimate region to protect
when solving the repair problem by the existing theory.

We also lift through the stable version of the repair. This asks
for lower hemicontinuity of choices; it works because we can expand
the protected region as little as desired.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Width

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter World Graph PDE
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- Inputs for the upgraded protection. Buffer `δ` for the
coverage of the reduced Einstein equation. -/
structure Room (s : Setup) (h : Horizon) (δ : ℝ) : Prop extends s.Guided h where
  positive : 0 < δ
  buffer {q} : q ∈ Domain s.o → h.r q + δ ≤ stop
  equation {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → s.depth p ≤ δ →
    ∀ᶠ q in 𝓝 p, Ein.FΛ s.lam s.S s.g q = 0
  gate {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → s.G.gap p ≤ 0 →
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s.g q) ∧
    (∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0)
  regular : Regular s.g s.G s.L
  controls : Controls s.o h.label h.star (s.G.r - h.r)

/-- Setup with new barrier B in place of H, and Lipschitz
constant incremented to accommodate it. -/
def expand (s : Setup) (B : RadGraph) : Setup := { s with H := B, L := s.L + 1 }

structure Expansion (s : Setup) (h : Horizon) (B : RadGraph) : Prop where
  lower {t x} : t < s.o → rad x = 1 → s.b t x ≤ (expand s B).b t x
  protected_part : (expand s B).Protected
  width {g} : (expand s B).Result g → RadWidth h g

def Small (s : Setup) (B : RadGraph) (a : ℝ) : Prop :=
  ∀ t x, t < s.o → rad x = 1 → (expand s B).b t x ≤ s.b t x + a

variable {s : Setup} {h : Horizon} {B : RadGraph} {p : V 4} {δ : ℝ}

namespace Room

structure Ready (s : Setup) (h : Horizon) (δ ε : ℝ) (B : RadGraph) : Prop
    extends Room s h δ where
  strip : Strip s.o s.lo s.L s.g h s.G ε B
  range : ε ∈ Ioc 0 (min 1 δ)

variable {ε : ℝ} (d : Ready s h δ ε B)

/-! ### Insert the barrier -/

private lemma base (hp : p 0 < s.o) : RadGraph.base p ∈ Domain s.o := ⟨hp, rad_angle _⟩

include d

private lemma lower {t x} (ht : t < s.o) (hx : rad x = 1) :
    s.b t x ≤ (expand s B).b t x := by
  rw [Setup.b, d.agrees]
  exact max_le_max (d.strip.lower ⟨ht, hx⟩) le_rfl

private lemma small : Small s B ε := by
  intro t x ht hx
  change max (B.r (t, x)) _ ≤ _
  rw [Setup.b, d.agrees, ← max_add_add_right]
  exact max_le ((d.strip.upper (q := (t,x)) ⟨ht, hx⟩).trans (max_le_max le_rfl
    (le_add_of_nonneg_right d.range.1.le))) (le_max_of_le_right
      (le_add_of_nonneg_right d.range.1.le))

private lemma build : (expand s B).Basic where
  toBackdrop := d.toBackdrop
  k_bound := d.k_bound
  o_pos := d.o_pos
  H := d.strip.barrier
  G := by
    refine ⟨fun {t} ht => ?_, d.G.reg, d.G.out⟩
    have f := d.G.front ht
    exact ⟨f.rim_lt, f.lower, f.upper, f.lip.weaken (le_add_of_nonneg_right zero_le_one)⟩
  wave ht hr hz := d.equation ht hr (by
    have hu := (sub_nonpos.mp hz).trans (small d _ _ ht (rad_angle _))
    exact (sub_le_iff_le_add'.mpr hu).trans (le_min_iff.mp d.range.2).2)

private lemma depth_cont (hp : p 0 < s.o) (hr : rim ≤ rad (sp p)) :
    ContinuousAt s.depth p := by
  have hn := rad_pos_iff.mp (rim_pos.trans_le hr)
  rw [show s.depth = fun p => min (s.H.gap p) (s.G.gap p) from funext s.depth_eq]
  exact (d.H.reg.cd_gap hp hn).continuousAt.min (d.G.reg.cd_gap hp hn).continuousAt

/-! ### Past sweep in the added strip

Use F = exp(t) * (distance below B). Restrict to points of
nonnegative original depth: i.e., above or on both original fronts.
Then at positive F, we have strict decrease along future time.
The sets F ≥ const > 0 in this region, through a prescribed time,
are compact; there is no leakage of data from the ancient end.
-/

private def F (B : RadGraph) (p : V 4) : ℝ :=
  Real.exp (p 0) * (-B.gap p)

omit d in
private lemma F_pos : 0 < F B p ↔ B.gap p < 0 :=
  (mul_pos_iff_of_pos_left (Real.exp_pos _)).trans neg_pos

private lemma f_cont (hp : p 0 < s.o) (hr : rim ≤ rad (sp p)) :
    ContinuousAt (F B) p :=
  ((continuous_apply 0 : Continuous (fun p : V 4 => p 0)).rexp).continuousAt.mul (d.strip.barrier.reg.cd_gap hp
    (rad_pos_iff.mp (rim_pos.trans_le hr))).continuousAt.neg

private lemma max_le_rad (hz : 0 ≤ s.depth p) :
    max (h.r (RadGraph.base p)) (s.G.r (RadGraph.base p)) ≤ rad (sp p) := by
  rw [← d.agrees]
  exact sub_nonneg.mp hz

private lemma rim_le (hp : p 0 < s.o) (hz : 0 ≤ s.depth p) :
    rim ≤ rad (sp p) :=
  (radius d.G (base hp)).1.trans
    ((le_max_right ..).trans (max_le_rad d hz))

private lemma ancient (hp : p 0 < s.o) (hz : 0 ≤ s.depth p) :
    F B p ≤ Real.exp (p 0) := by
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  rw [RadGraph.gap, neg_sub]
  have hmax := max_le_iff.mp (max_le_rad d hz)
  have hε := (le_min_iff.mp d.range.2).1
  exact sub_le_iff_le_add'.mpr ((d.strip.upper (base hp)).trans (max_le
    (add_le_add hmax.1 hε) (hmax.2.trans (le_add_of_nonneg_right zero_le_one))))

private def sweep (s : Setup) (B : RadGraph) (T a : ℝ) : Set (V 4) :=
  {p | p 0 ≤ T} ∩ {p | 0 ≤ s.depth p ∧ a ≤ F B p}

private lemma compact {T a : ℝ} (ht : T < s.o) (ha : 0 < a) :
    IsCompact (sweep s B T a) := by
  let U := chamber (Icc (Real.log a) T)
  have ck : IsCompact U := (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := Real.log a) (b := T)).prod isCompact_annulus)
  let f p := (s.depth p, F B p)
  have cf : ContinuousOn f U := fun p hp =>
    ((depth_cont d (hp.1.2.trans_lt ht) hp.2.1).prodMk
      (f_cont d (hp.1.2.trans_lt ht) hp.2.1)).continuousWithinAt
  have e : sweep s B T a = U ∩ f ⁻¹' (Ici 0 ×ˢ Ici a) := by
    refine Subset.antisymm ?_ (fun _ hp => ⟨hp.1.1.2, hp.2⟩)
    rintro p ⟨hpT, hz, hv⟩
    have hp : p 0 < s.o := lt_of_le_of_lt hpT ht
    have stop := (radius d.strip.barrier (base hp)).2
    have gap := sub_neg.mp (F_pos.mp (ha.trans_le hv))
    exact ⟨⟨⟨(Real.log_le_iff_le_exp ha).mpr (hv.trans (ancient d hp hz)), hpT⟩,
      rim_le d hp hz, gap.le.trans stop⟩, hz, hv⟩
  rw [e]
  exact ck.of_isClosed_subset (cf.preimage_isClosed_of_isClosed ck.isClosed
    (isClosed_Ici.prod isClosed_Ici)) inter_subset_left

private lemma past [SpeedAPI] {T a : ℝ} (ht : T < s.o) (ha : 0 < a)
    (hp' : p ∈ sweep s B T a) (hz : 0 < s.depth p) :
    PastStep s.g (sweep s B T a) p := by
  have hp : p 0 < s.o := lt_of_le_of_lt hp'.1 ht
  have gap := F_pos.mp (ha.trans_le hp'.2.2)
  have hr := rim_le d hp hz.le
  have pos := rim_pos.trans_le hr
  have speed := (d.strip.inward (base hp) (max_le_rad d hz.le) (sub_neg.mp gap)).2
  have dr := (d.strip.barrier.reg.cd hp (rad_angle (sp p))).differentiableAt (by decide)
  intro v ht hv
  have slice := d.temporal hp
  have hc := slice.causal_iff.mpr ⟨hv.le, ht.le⟩
  rw [← place_base p] at slice hc
  have bound := (optimal pos slice (fderiv ℝ B.r (RadGraph.base p))).le hc
  rw [normal_gap (q := RadGraph.base p) (rad_angle (sp p)) pos dr v, place_base] at bound
  have gt : (-B.gap p) * v 0 < fderiv ℝ B.gap p v := by
    rw [RadGraph.gap, neg_sub]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ ht) bound
    linarith only [speed, sub_neg.mp gap]

  let c (t : ℝ) := p - t • v
  have dc : HasDerivAt c (-v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub p
  have c0 : c 0 = p := by simp [c]
  have dt : HasDerivAt (fun t => c t 0) (-v 0) 0 :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ dc
  have dg := (d.strip.barrier.reg.cd_gap hp (rad_pos_iff.mp pos)).differentiableAt (by decide)
    |>.hasFDerivAt.comp_hasDerivAt_of_eq _ dc c0.symm
  have deriv := dt.exp.mul dg.neg
  have lim : Tendsto c (𝓝[>] 0) (𝓝 p) :=
    (c0 ▸ dc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have inc : ∀ᶠ t in 𝓝[>] 0, 0 < slope (F B ∘ c) 0 t :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp deriv).2.eventually (lt_mem_nhds (by
      rw [Pi.neg_apply, Function.comp_apply, c0, map_neg, neg_neg, mul_assoc, ← mul_add]
      exact mul_pos (Real.exp_pos _) (by linarith only [gt])))
  filter_upwards [self_mem_nhdsWithin, inc,
    ((depth_cont d hp hr).tendsto.comp lim).eventually (lt_mem_nhds hz)] with t hpos hi hz
  rw [slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply, c0] at hi
  exact ⟨(sub_le_self _ (mul_pos hpos ht).le).trans hp'.1, le_of_lt hz,
    hp'.2.2.trans (sub_pos.mp ((div_pos_iff_of_pos_right hpos).mp hi)).le⟩

private def Done (s : Setup) (p : V 4) : Prop :=
  (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s.g q) ∧ (∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0)

omit d in
private lemma near {T} (hp : p 0 < T) : ∀ᶠ q in 𝓝 p, q 0 < T :=
  (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hp)

variable [SpeedAPI] [Lor.PathCalc] [Lor.LimitAPI] [Graph.BarrierAPI] [Ein.Evolution]

private lemma added (hp : p 0 < s.o) (hz : 0 ≤ s.depth p) (gap : B.gap p < 0) :
    Done s p := by
  have pos := F_pos.mpr gap
  let K := sweep s B (p 0) (F B p)
  have hk : IsCompact K := compact d hp pos
  have here : p ∈ K := ⟨le_refl (p 0), hz, le_rfl⟩
  have ht (x : V 4) (hx : x ∈ K) : x 0 < s.o := lt_of_le_of_lt hx.1 hp
  have hr (x) (hx : x ∈ K) := rim_le d (ht x hx) hx.2.1
  have hg (x) (hx : x ∈ K) := F_pos.mp (pos.trans_le hx.2.2)
  let Seed := K ∩ s.depth ⁻¹' Iic 0
  have cont : ContinuousOn s.depth K := fun x hx =>
    (depth_cont d (ht x hx) (hr x hx)).continuousWithinAt
  have closed : IsClosed Seed := cont.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic
  have data (x) (hx : x ∈ Seed) : Done s x := by
    have z : s.depth x ≤ 0 := hx.2
    rw [s.depth_eq, d.agrees] at z
    rcases min_le_iff.mp z with pre | gate
    · have mark := (d.strip.inward (base (ht x hx.1))
        (max_le_rad d hx.1.2.1) (sub_neg.mp (hg x hx.1))).1
      exact d.toGuided.aux (ht x hx.1) (hr x hx.1) pre (fun _ => mark)
    · exact d.gate (ht x hx.1) (hr x hx.1) gate
  have step (x) (hx : x ∈ K) (hn : x ∉ Seed) :=
    past d hp pos hx (lt_of_not_ge (fun h => hn ⟨hx, h⟩))
  have sliced (x) (hx : x ∈ K) := (near (ht x hx)).mono fun _ => d.temporal
  have wave (x) (hx : x ∈ K) : Ein.FΛ s.lam s.S s.g =ᶠ[𝓝 x] 0 := by
    apply (build d).wave (ht x hx) (hr x hx)
    rw [Setup.depth_eq]
    exact min_le_of_left_le (hg x hx).le
  have cd (x) (hx : x ∈ K) : ContDiffAt ℝ 22 s.g x :=
    (d.cd (ht x hx)).of_le (by exact_mod_cast (show 22 ≤ s.k+20+20 by omega))
  have sm := Ein.Evolution.smooth_upgrade s.lam hk closed
    (fun x hx => (near (ht x hx)).mono fun _ => d.smooth)
    cd sliced wave step (fun x hx => (data x hx.2).1) p here
  have vac := Ein.Evolution.vanish_nhds s.lam hk closed
    (fun x hx => (d.smooth (ht x hx)).of_le (by decide))
    (fun x hx => (cd x hx).of_le (by decide))
    sliced wave step (fun x hx => (data x hx.2).2) p here
  exact ⟨sm, vac.mono fun _ => And.left⟩

/-- Smoothness and gauge throughout the strict expanded region. -/
private lemma strict (hp : p 0 < s.o) (hr : rim ≤ rad (sp p))
    (he : (expand s B).depth p < 0) : Done s p := by
  rcases lt_or_ge (s.depth p) 0 with hz | hz
  · rw [Setup.depth_eq, d.agrees] at hz
    rcases min_lt_iff.mp hz with pre | gate
    · exact d.toGuided.aux hp hr pre.le (fun e => (pre.ne e).elim)
    · exact d.gate hp hr gate.le
  · rw [Setup.depth_eq] at he
    rcases min_lt_iff.mp he with gap | gate
    · exact added d hp hz gap
    · exact d.gate hp hr gate.le

/-! ### Power width -/

private lemma width {rp} (r : (expand s B).Result rp) : RadWidth h rp := by
  obtain ⟨n, c, hc, power⟩ := d.strip.power
  refine ⟨n, c, hc, fun p hp hg hw => ?_⟩
  have ht : p 0 < s.o := hp.trans_lt d.o_pos
  have hr : rim ≤ rad (sp p) :=
    (d.basic.lower ht (rad_angle _)).le.trans (sub_nonneg.mp hg)
  have he : (expand s B).depth p < 0 := by
    have f := power (p 0, angle (sp p)) hp (rad_angle _)
    exact sub_neg.mpr ((sub_lt_iff_lt_add'.mp hw).trans_le f)
  have eq : rp =ᶠ[𝓝 p] s.g := by
    have pos := rad_pos_iff.mp (rim_pos.trans_le hr)
    have cont : ContinuousAt (expand s B).depth p := by
      rw [funext (expand s B).depth_eq]
      exact (d.strip.barrier.reg.cd_gap ht pos).continuousAt.min
        (d.G.reg.cd_gap ht pos).continuousAt
    have top : p 0 < s.o/2 := hp.trans_lt (half_pos d.o_pos)
    filter_upwards [near top, cont.eventually (gt_mem_nhds he)] with x hx hz
    exact r.eq hx (le_of_lt hz)
  filter_upwards [(strict d ht hr he).1, eq.eventuallyEq_nhds] with x hx hx'
  exact hx.congr_of_eventuallyEq hx'

omit d in
theorem enlargement (hroom : Room s h δ) {a} (ha : 0 < a) :
    ∃ B, Expansion s h B ∧ Small s B a := by
  have b := hroom.basic.of_le (j := 2)
    (by exact_mod_cast (show 2 ≤ 100 by decide).trans hroom.k_bound)
  let ε := min a (min 1 δ)
  have pos := lt_min ha (lt_min zero_lt_one hroom.positive)
  have le : ε ≤ min 1 δ := min_le_right ..
  obtain ⟨B, t⟩ := strip hroom.o_pos b hroom.null (hroom.agrees ▸ hroom.H) hroom.G
    (fun _ => hroom.temporal) hroom.regular hroom.controls
    ⟨pos, le.trans (min_le_left ..)⟩ (fun _ hq =>
      (add_le_add le_rfl (le.trans (min_le_right ..))).trans (hroom.buffer hq))
  have d : Ready s h δ ε B := ⟨hroom, t, pos, le⟩
  exact ⟨B, ⟨lower d, ⟨build d, fun hp hr he => (strict d hp hr he).2⟩, width d⟩,
    fun t x ht hx => (small d t x ht hx).trans (add_le_add le_rfl (min_le_left ..))⟩

end Room

/-! ### Stable lift -/

namespace Expansion

variable (e : Expansion s h B)

include e

lemma o_pos : 0 < s.o := e.protected_part.o_pos

lemma depth (hp : p 0 < s.o) : (expand s B).depth p ≤ s.depth p :=
  sub_le_sub le_rfl (e.lower hp (rad_angle _))

lemma solved {rp} (y : (expand s B).Solved rp) : s.Solved rp := by
  have le (p : V 4) (ht : p 0 < s.topTime) (hz : s.depth p ≤ 0) :=
    (e.depth (ht.trans (half_lt_self e.o_pos))).trans hz
  exact ⟨⟨fun ht hz => y.eq ht (le _ ht hz),
    fun ht hr hz => y.vacuum ht hr (le _ ht hz)⟩, fun ht hr hz => y.ricci ht hr (le _ ht hz)⟩

lemma inclusion {a} : Repair.zone (s.b 0) a ⊆ Repair.zone ((expand s B).b 0) a :=
  fun _ hx => lt_of_le_of_lt (sub_le_sub le_rfl (e.lower e.o_pos (rad_angle _))) hx

lemma short {rp D z} (y : (expand s B).ShortMatch rp D z) : s.ShortMatch rp D z := by
  obtain ⟨w, hw, m⟩ := y.match_through
  exact ⟨y.symm, y.temporal, fun _ hx => y.valid _ (e.inclusion hx),
    _, hw, fun _ hx => m _ (e.inclusion hx)⟩

end Expansion

/-!
Given a Bench and a Deck with incremented Lipschitz constant,
use expansions to upgrade the admissible fold choices.

* Good requests have arbitrarily small expansions working on the
  original Bench. Allow outputs from **any** such working expansion.
* Readiness lifts: since eventually there are fitted expansions, and
  deck convergence persists for arbitrary fitted expansions, eventually
  all fitted expansions must work (Bench-goodness).
* Lower hemicontinuity lifts: when perturbing one good request, keep
  its working expansion; on the approaching requests take expansions
  shrinking with the sequence index. Thus we preserve the upper bound
  condition of `Bench.Valid.lower` on protected radii at the fold.
-/

structure Usable (d : Deck) (b : Bench) (s : Setup) (h : Horizon) (B : RadGraph) : Prop
    extends Expansion s h B where
  fits : d.Fits (expand s B)
  good : b.good (expand s B)

def Good (d : Deck) (b : Bench) (s : Setup) (h : Horizon) : Prop :=
  ∀ a > 0, ∃ B, Usable d b s h B ∧ Small s B a

def Allows (d : Deck) (b : Bench) (s : Setup) (h : Horizon) (n : ℕ) (f : FoldValue) : Prop :=
  ∃ B, Usable d b s h B ∧ b.allows n (expand s B) f

structure Tends (d : Deck) (s : ℕ → Setup) (h : ℕ → Horizon) : Prop where
  fits : ∀ᶠ n in atTop, ∀ a > 0, ∃ B, Expansion (s n) (h n) B ∧
    d.Fits (expand (s n) B) ∧ Small (s n) B a
  lam : Tendsto (fun n => (s n).lam) atTop (𝓝 0)
  trace (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, DataBall d.m (traceData (s n).g 0 - d.y) ε

variable {d : Deck} {b : Bench}

theorem Good.nonempty (v : b.Valid d) (hw : Good d b s h) (n : ℕ) :
    ∃ f, Allows d b s h n f := by
  obtain ⟨B, he, _⟩ := hw 1 zero_lt_one
  obtain ⟨f, hf⟩ := v.nonempty he.good n
  exact ⟨f, B, he, hf⟩

theorem Allows.lower (v : b.Valid d) {s : ℕ → Setup} {h : ℕ → Horizon} {s₀ h₀}
    (good : ∀ j, Good d b (s j) (h j))
    (lam : Tendsto (fun j => (s j).lam) atTop (𝓝 s₀.lam))
    (upper : ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, rad x = 1 → (s j).b 0 x ≤ s₀.b 0 x + ε)
    (trace : ∀ ε > 0, ∀ᶠ j in atTop, DataBall d.m (traceData (s j).g 0 - traceData s₀.g 0) ε)
    {n f} (hf : Allows d b s₀ h₀ n f) :
    ∃ p : ℕ → FoldValue, (∀ j, Allows d b (s j) (h j) n (p j)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, DataBall d.m ((p j).fold - f.fold) ε := by
  obtain ⟨B₀, he₀, hf⟩ := hf
  choose B he small using fun j => good j (1 / ((j:ℝ)+1)) (by positivity)
  refine (v.lower he₀.good (fun j => (he j).good) lam ?_ trace hf).imp
    (fun p ⟨hp, a⟩ => ⟨fun j => ⟨_, he j, hp j⟩, a⟩)
  intro ε hε
  filter_upwards [upper _ (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))]
    with j hj ha x hx
  refine (small j 0 x (he j).toExpansion.o_pos hx).trans
    ((add_le_add (hj x hx) (le_of_lt ha)).trans ?_)
  rw [add_assoc, add_halves]
  exact add_le_add (he₀.lower he₀.toExpansion.o_pos hx) le_rfl

namespace Tends

variable {s : ℕ → Setup} {h : ℕ → Horizon}

private lemma expanded (y : Tends d s h) {B : ℕ → RadGraph}
    (hB : ∀ᶠ n in atTop, d.Fits (expand (s n) (B n))) :
    d.Tends (fun n => expand (s n) (B n)) := ⟨hB, y.lam, y.trace⟩

theorem ready (v : b.Valid d) (y : Tends d s h) :
    ∀ᶠ n in atTop, Good d b (s n) (h n) := by
  let P n B := d.Fits (expand (s n) B)
  let Q n B := b.good (expand (s n) B)
  have choose_bad (n) : ∃ B, ((∃ B, P n B) → P n B) ∧ (Q n B → ∀ C, P n C → Q n C) := by
    by_cases hh : ∀ B, P n B → Q n B
    · by_cases z : ∃ B, P n B
      · obtain ⟨B, hz⟩ := z; exact ⟨B, fun _ => hz, fun _ => hh⟩
      · exact ⟨⟨0⟩, fun hn => (z hn).elim, fun _ => hh⟩
    push Not at hh
    obtain ⟨B, hp, hq⟩ := hh
    exact ⟨B, fun _ => hp, fun h => (hq h).elim⟩
  choose B exists_fit good using choose_bad
  have hB : ∀ᶠ n in atTop, P n (B n) := by
    filter_upwards [y.fits] with n hn
    obtain ⟨C, _, hc, _⟩ := hn 1 zero_lt_one
    exact exists_fit n ⟨C, hc⟩
  filter_upwards [y.fits, v.ready (y.expanded hB)] with n hn hgood a ha
  obtain ⟨C, e, hc, hs⟩ := hn a ha
  exact ⟨C, ⟨e, hc, good n hgood C hc⟩, hs⟩

theorem works (v : b.Valid d) (y : Tends d s h) {f : ℕ → FoldValue}
    (hf : ∀ᶠ n in atTop, Allows d b (s n) (h n) n (f n)) :
    Repair.Output d.m d.D d.y s (fun n => (f n).repaired) (fun n => (f n).fold) ∧
      (∀ᶠ n in atTop, RadWidth (h n) (f n).repaired) := by
  have : Nonempty RadGraph := ⟨⟨0⟩⟩
  unfold Allows at hf
  obtain ⟨S, hS, hw⟩ := eventually_iff_exists_mem.mp hf
  choose! B h1 h2 using hw
  have hB := (eventually_mem_set.mpr hS).mono fun n hn => And.intro (h1 n hn) (h2 n hn)
  have o := v.works (y.expanded (hB.mono fun _ h => h.1.fits)) (hB.mono fun _ h => h.2)
  exact ⟨⟨o.regular, o.temporal,
    (hB.and o.vac).mono fun _ hn => hn.1.1.toExpansion.solved hn.2,
    o.pos, (hB.and o.fold.1).mono (fun _ hn => hn.1.1.toExpansion.short hn.2), o.fold.2⟩,
    (hB.and o.vac).mono fun _ hn => hn.1.1.width hn.2.toResult⟩

end Tends

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Width
