module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRelease
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGateResults
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Interior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochUsually
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.SecondFoundryInstallable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Interior geometry and flat clusters; sampling the release

Derive properties for downstream use, given an installation
(`Depot`).
Part of the Foundry implementation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry

open scoped Accelerate FastAdditive

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

section

variable [c.Ready] {S : Station c} {d : Passage.Design} (hs : S.Good)
include hs

lemma vac_tape (hr : S.Roomy d) (k : ℕ) :
    tape k (ric (Gate.physical (S.G .inner) d.site)) d.site = 0 := by
  have e : Gate.physical (S.G .inner) d.site =
      Real.exp (2 * d.site 0) • phys ell S.G .inner := by
    funext y
    simp only [Gate.physical, sub_eq_add_neg, mul_add, Real.exp_add,
      Pi.smul_apply, phys, ell, smul_smul]
  rw [e, ric_smul (Real.exp_ne_zero _)]
  have he : ric (phys ell S.G .inner) =ᶠ[𝓝 d.site] 0 :=
    (site_inside hr).mono fun _ hy =>
      hs.bg.vacuum .inner (hs.inside_tube hy.le) (by simp)
  exact (tape_congr he).trans tape_zero

end

section Flat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X 4} {f : X 4 → E}

/-- Vanishing to infinite order pays any power. -/
lemma all_orders (hf : CAt ⊤ f x) (hz : ∀ w, pds w f x = 0) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ dist y x ^ n := by
  have h (k : ℕ) : CAt k f x := hf.lower le_top
  have e (k : ℕ) : iteratedFDeriv ℝ k f x = 0 := by
    ext v
    rw [iter_expansion (h k)]
    simp only [hz, smul_zero, Finset.sum_const_zero, zero_apply]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (show ∀ᶠ y in 𝓝 x,
      CAt n f y ∧ ‖iteratedFDeriv ℝ n f y‖ < 1/2 from by
    refine ((h n).eventually ?_).and
      ((hf.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).norm
        |>.eventually (gt_mem_nhds ?_))
    · simp
    · dsimp only; rw [e]; norm_num)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (x + t • (y - x)) x < δ := by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
      (by rwa [← dist_eq_norm])
  obtain ⟨t, ht, hty⟩ := taylor_norm fun t ht => (hsmall (hseg t ht)).1
  have h0 : radPoly n f x (y-x) = 0 := by
    simp only [radPoly, e, zero_apply, smul_zero, Finset.sum_const_zero]
  rw [add_sub_cancel, h0, sub_zero] at hty
  refine hty.trans ((mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.le_opNorm _ _) (by norm_num)).trans ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, dist_eq_norm]
  refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) ?_
  linarith only [(hsmall (hseg t ht)).2]

end Flat

namespace Anchor.Good

variable [c.Ready] {κ : ℝ} {a : Anchor c} (h : a.Good κ)
include h

lemma to_all_orders : ToAllOrders a := by
  intro j n
  have e := h.site_regular
  refine Foundry.all_orders ?_
    (Gate.read_flat e h.flat (vac_tape h.good h.roomy) j) n
  refine CAt.chain (g := Gate.readTape j) ?_ (e.smooth.tape j le_top)
  exact Gate.cAt_readTape e.eventually_temporal.self_of_nhds

lemma suitable : Suitable a (radius a) :=
  (radius_spec a).2 h.to_all_orders

end Anchor.Good

/-! ## Constructing the periodic safe patch -/

section Patch

lemma periodic_buffer {A B : Set (X 4)} {L : ℝ} (hA : IsCompact A)
    (hab : A ⊆ interior B) (hp : Periodic (fun x => x ∈ B) L) :
    ∃ P : Set (X 4), IsClosed P ∧ Periodic (fun x => x ∈ P) L ∧
      A ⊆ interior P ∧ ∃ r > 0, ∀ x ∈ P, ∀ y, dist x y < r → y ∈ B := by
  have hd : Disjoint A (closure (Bᶜ)) := by
    rw [closure_compl]
    exact hab.disjoint_compl_right
  obtain ⟨r, hr, h⟩ := hd.exists_thickenings hA isClosed_closure
  rw [Metric.thickening_closure] at h
  refine ⟨(Metric.thickening r Bᶜ)ᶜ, Metric.isOpen_thickening.isClosed_compl,
    fun x => ?_, ?_, _, hr, fun x hx y hxy =>
      by_contra fun hy => hx (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩)⟩
  · simp only [mem_compl_iff, Metric.mem_thickening_iff]
    apply propext
    apply not_congr
    refine (Equiv.addRight (X.cons L 0)).symm.exists_congr_left.trans (exists_congr fun y => ?_)
    change (y + X.cons L 0 ∉ B ∧ dist _ (y + X.cons L 0) < _) ↔ _
    have he : (y + X.cons L 0 ∈ B) = (y ∈ B) := hp y
    rw [dist_add_right, he]
  · exact (Metric.self_subset_thickening hr _).trans
      (interior_maximal h.subset_compl_right Metric.isOpen_thickening)

variable {S : Station c} {d : Passage.Design} (hs : S.Good)
include hs

variable [c.Ready]

lemma patch (hm : S.Roomy d) {f : ER.TenF} (hc : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (hf : Clear S d f r) :
    ∃ P, S.SafePatch d f P := by
  let A := tsupport f ∪ (S.par .inner).patch
  let g (x : X 4) := dist x (S.orbit.ray (x 0))
  let B := {x | 0 < rad x ∧ gap (S.H .inner) x < 0 ∧
    ¬ (S.Shallow d x ∧ g x < d.near)}
  have hp : Periodic (fun x => x ∈ B) S.L := by
    intro x
    have sh : S.Shallow d (x + X.cons S.L 0) = S.Shallow d x := by
      unfold Station.Shallow
      have he : S.orbit.psi (x + X.cons S.L 0) = _ := hs.solves.charts.psi_shift_one x
      rw [he, X.tail_add, X.tail_cons, add_zero]
    have hg : Periodic g S.L := periodic_dist_ray hs
    simp only [B, mem_ofPred_eq, periodic_rad_add (L := S.L) x,
      gap_periodic (hs.geo.horPeriodic .inner) x, sh, hg x]
  obtain ⟨_, ht, hi⟩ := hs.bg.setup.inner.channels
  have hA : IsCompact A := hc.union hi.patch_compact
  have hab : A ⊆ interior B := by
    intro x hx
    have loc : 0 < rad x ∧ gap (S.H .inner) x < 0 := by
      rcases hx with hx | hx
      · obtain ⟨_, hxr, _, hxg⟩ := hf.support _ hx
        exact ⟨(by norm_num : (0 : ℝ) < 0.1).trans hxr, hxg⟩
      · exact (hi.patch_subset hx).2.symm
    have raw : ∀ᶠ y in 𝓝 x, ¬(S.Shallow d y ∧ g y < d.near) := by
      rcases hx with hx | hx
      · refine Metric.eventually_nhds_iff.mpr ⟨_, hr, fun y hy hn => ?_⟩
        rw [dist_comm] at hy
        exact hy.not_ge (hf.away x hx y hn.1)
      obtain ⟨_, _, hch⟩ := hm.channels
      have hxg : d.near < g x :=
        (lt_two_mul_self hm.tube.positive).trans (hch.patch_subset hx)
      have cr := (hs.solves.charts.ray_reg (x 0)).continuousAt
      have cg : ContinuousAt g x := continuousAt_id.dist
        (cr.comp (f := fun y : X 4 => y 0) (continuous_apply _).continuousAt)
      exact (cg.eventually (lt_mem_nhds hxg)).mono fun y hy hn => hy.not_gt hn.2
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_rad.continuousAt.eventually (lt_mem_nhds loc.1)).and
        (((hs.geo.horizon .inner).open_gap_neg.eventually_mem loc.2).and raw))
  obtain ⟨P, hcl, hper, hsub, ε, hε, hbuff⟩ := periodic_buffer hA hab hp
  refine ⟨P, hcl, hper, fun x hx => ?_, ⟨_, hε,
    fun x hx y hy hn => le_of_not_gt fun h => (hbuff _ hx y h).2.2 ⟨hy, hn⟩⟩,
    (union_subset_iff.mp hsub).1, ⟨_, ht, hi.of_patch (union_subset_iff.mp hsub).2⟩⟩
  obtain ⟨hx₁, hx₂, _⟩ := hbuff x hx x (by rwa [dist_self])
  exact ⟨hx₁, hx₂, fun e =>
    hx₂.ne ((congrArg (gap (S.H .inner)) e).trans (hs.gap_ray _))⟩

end Patch

lemma wide_eq {S : Station c} (h : S.Good) :
    EqOn (S.wide .inner) (S.G .inner) (tube 1) :=
  CoreModel.wide_eq (m := S.toCoreModel) (k := 4*c.M)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.geo.good)
    h.pos h.geo.periodic _

/-! ## Transfer through release -/

namespace Released

variable {a : Anchor c} {n : ℕ} {ε : ℝ} {S : Station c} (h : Released a n ε S)
include h

lemma insideG (x : X 4) (hx : gap (a.s.H .inner) x ≤ 0) :
    S.G .inner x = a.s.G .inner x :=
  congrArg ER.unpack (h.inside x hx)

lemma ray : S.orbit.ray = a.s.orbit.ray :=
  congrArg (fun (s : ℝ → Source.Slots c) t => Source.chart (fun u => (s u).pose) (X.cons t focus)) h.slots

lemma shallow : S.Shallow a.d = a.s.Shallow a.d := by
  have he : S.orbit.psi = a.s.orbit.psi :=
    congrArg (fun (s : ℝ → Source.Slots c) => Source.unchart (fun u => (s u).pose)) h.slots
  funext x
  unfold Station.Shallow
  rw [he, h.rates]

variable (ha : a.s.Good)
include ha

lemma wide (x : X 4) (hx : gap (a.s.H .inner) x ≤ 0) :
    S.wide .inner x = a.s.wide .inner x := by
  have hv := ha.inside_tube hx
  rw [wide_eq h.good hv, wide_eq ha hv, h.insideG x hx]

variable [c.Ready]

/-- The interior agreement implies exact horizon agreement by uniqueness. -/
lemma horizon : S.H .inner = a.s.H .inner := by
  have h₂ : 2 ≤ c.M := le_trans (by decide) Source.Config.Ready.large
  have hM : (2 : ℕ∞) ≤ c.M := by exact_mod_cast h₂
  have hM' : (2 : ℕ∞) ≤ 4*c.M := by exact_mod_cast (show 2 ≤ 4*c.M by omega)
  have hg := h.good.geo
  refine Eq.symm ((hg.attracts .inner).unique ((hg.horizon .inner).of_le hM)
    ((hg.good.side _).of_le hM') ?_)
  have hH := (ha.geo.horizon .inner).of_le hM
  refine { hH with null := fun x hx e => ?_ }
  rw [h.insideG x e.le]
  exact hH.null x hx e

lemma patch {P} (hp : a.s.SafePatch a.d a.sensor P) :
    S.SafePatch a.d a.sensor P := by
  refine { hp with
    periodic := h.period ▸ hp.periodic
    inside := by rw [h.horizon ha, h.ray]; exact hp.inside
    away := ?_
    channels := h.settings ▸ hp.channels }
  have hn : Passage.Near S.zoom a.d = Passage.Near a.s.zoom a.d :=
    congrArg (fun r x => dist x (r (x 0)) < a.d.near) h.ray
  rw [h.shallow, hn]
  exact hp.away

end Released

section Near

variable {S T : Station c} {r t : ℝ}

lemma near_mono (h : Station.Near r S T) (hle : r ≤ t) : Station.Near t S T :=
  ⟨h.period, h.par, h.rates.trans hle, fun s => (h.slots s).trans hle,
    fun x hx => (h.inner x hx).trans hle, fun x hx => (h.outer x hx).trans hle⟩

end Near

open Ep (K slow)

/-- Remote-corrected station after sampling at `slow 0`. -/
abbrev sender (a : Anchor c) : ℋ (Station c) := release a (slow 0)

namespace Depot

variable {κ : ℝ} {a : Anchor c} (h : Depot κ a)
include h

lemma sent [Cur] :
    Released a (slow 0) (1 / (slow 0 + 1 : ℝ)) (sender a) :=
  h.released _

variable [c.Ready]

lemma cvg : Station.Cvg (sender a) a.s := by
  have hl : Large (slow 0) := fun n => Ep.le_slow 0 (fun _ => n)
  exact (Station.cvg_iff h.good (.all h.sent.good)).mpr
    (fun ε hε => (hl.slack_le hε).mono fun he => near_mono h.sent.near he)

lemma soft_ev {r : ℝ} (hr : 0 < r) : Ev (Station.soft r a.s (sender a)) :=
  h.cvg.soft h.good (.all h.sent.good) (.all h.sent.rates) r hr

lemma roomy_ev : Ev ((sender a).Roomy a.d) := by
  obtain ⟨_, hr, hm⟩ := h.room
  exact (h.soft_ev hr).mono fun hn => hm _ h.sent.good h.sent.period h.sent.settings hn

lemma margin_ev : ∃ r > 0, Clear a.s a.d a.sensor r ∧ Ev (Clear (sender a) a.d a.sensor r) := by
  obtain ⟨r, hr, hm⟩ := h.margin
  exact ⟨r, hr, hm _ h.good rfl ((Station.soft.refl _).mono hr.le),
    (h.soft_ev hr).mono fun hn => hm _ h.sent.good h.sent.period hn⟩

open MeasureTheory

lemma paired_send [Cur] (y)
    (hy : (sender a).orbit.LinOrbit (.ofProfile (sender a).profile) y) :
    ∫ x, ∑ i, a.sensor x i * y.g x i = (1 : ℝ) := by
  obtain ⟨_, _, hc, _⟩ := h.margin_ev
  obtain ⟨z, hz⟩ := h.good.stable_cycle h.stable h.good.profile
  rewrite [← h.paired z hz]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∑ i, _ = ∑ i, _
  by_cases hx : x ∈ tsupport a.sensor
  · rw [h.sent.scaling _ _ hz hy x (hc.support x hx).2.2.2.le]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp only [Pi.zero_apply, zero_mul]

lemma patch :
    a.s.SafePatch a.d a.sensor (Classical.epsilon (a.s.SafePatch a.d a.sensor)) := by
  obtain ⟨_, hr, hc, _⟩ := h.margin_ev
  exact Classical.epsilon_spec (Foundry.patch h.good h.toGood.roomy h.compact hr hc)

omit [c.Ready] in
lemma wide_germ : a.s.wide .inner =ᶠ[𝓝 a.d.site] a.s.G .inner :=
  (site_inside h.toGood.roomy).mono fun _ hx =>
    wide_eq h.good (h.good.inside_tube hx.le)

omit [c.Ready] in
lemma flat_wide (j : ℕ) : Gate.read j (a.s.wide .inner) a.d.site = 0 := by
  unfold Gate.read
  rw [tape_congr h.wide_germ]
  exact h.flat j

omit [c.Ready] in
lemma gate_germ (x : ℋ (X 4)) (hx : Cv x a.d.site) :
    Ev ((sender a).wide .inner =ᶠ[𝓝 x] a.s.G .inner) := by
  have hin : Ev (∀ᶠ y in 𝓝 x, gap (a.s.H .inner) y < 0) :=
    hx.eventually (eventually_eventually_nhds.mpr (site_inside h.toGood.roomy))
  exact hin.mono fun hin => hin.mono fun y hy =>
    (h.sent.wide h.good y hy.le).trans (wide_eq h.good (h.good.inside_tube hy.le))

lemma gate_cv (x : ℋ (X 4)) (hx : Cv x a.d.site) :
    CvJet ⊤ ((sender a).wide .inner) x (a.s.wide .inner) a.d.site :=
  (CvJet.fixed h.toGood.site_regular.smooth hx).congr (h.gate_germ x hx) h.wide_germ

/-- All readings remain negligible at the gating scale, by exact agreement. -/
lemma gate_negl (j : ℕ) (x : ℋ (X 4)) (b : ℝ) (hb : 0 < b)
    (hx : Ev (dist x a.d.site ≤ radius a ^ b)) :
    K.Negl (Gate.read j ((sender a).wide .inner) x) := by
  have hx' : Cv x a.d.site := by
    have hs := (radius_spec a).1.2.2.rpow_const (Or.inr hb.le)
    rw [Real.zero_rpow hb.ne'] at hs
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (.of_forall (fun _ => dist_nonneg)) hx hs)
  intro b' c' hc'
  evt [h.gate_germ x hx', h.toGood.suitable j x b hb hx b' c' hc'] with hg hh
  rw [Gate.read, tape_congr hg]
  exact hh

end Depot

/-! ## Sampled mail -/

lemma parse_box {K : Set (X 3)} (hc : IsCompact K)
    (hn : ∀ x ∈ K, X.tail x ≠ 0) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ x ∈ K, ‖x‖ ≤ r ∧ r⁻¹ ≤ ‖X.tail x‖ := by
  obtain ⟨r, hr⟩ := hc.bddAbove_image (continuous_norm.continuousOn.sup
    (X.continuous_tail.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr (hn x hx)))
  refine ⟨max r 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp (hr (mem_image_of_mem _ hx))
  exact ⟨hx₁.trans (le_max_left _ _),
    (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (hn x hx))).mpr
      (hx₂.trans (le_max_left _ _))⟩

lemma valid_pds (w) {φ : Source.Profile} (h : Source.Valid φ) :
    Source.Valid (pds w φ) :=
  ⟨fun x hx => (h.smooth x hx).pds w le_top,
    h.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_pds_subset w φ),
    fun x hx => h.offAxis x (tsupport_pds_subset w φ hx)⟩

lemma pds_bound (w) {φ : Source.Profile} (h : Source.Valid φ) :
    ∃ C, ∀ x, ‖pds w φ x‖ ≤ C :=
  (valid_pds w h).compact.exists_bound_of_continuous (continuous_iff_continuousAt.mpr
    (fun x => ((valid_pds w h).smooth x trivial).continuousAt))

private lemma slow_sym {φ : ℕ → Source.Profile} (h : ∀ n, Source.Valid (φ n))
    (x : ℋ (X 3)) : K.g.Sym ⊤ (φ (slow 0)) x 1 1 := by
  refine .of_one_cost (.of_ev (.all ((h _).smooth _ trivial))) fun w _ _ => ?_
  choose C hc using fun n => pds_bound w (h n)
  exact Scale.Bd.zero_iff.mp ((Ep.slow_bd 1 (fun s => C (s 0))).mono_left
    (.all ((hc _ x).trans (le_abs_self _))))

/-- Sampled mail has arbitrary primitives with subpower bounds,
by the slow convention applied to a sequence of ordinary profiles. -/
lemma Depot.mail {κ : ℝ} {a : Anchor c} (h : Depot κ a) :
    Packet.LeanMail (sender a).profile := by
  choose φ hv he using fun n => (h.released n).moments
  intro j
  let g (n : ℕ) := pds (List.replicate (n-j) 0) (φ n)
  have hg (n : ℕ) : Source.Valid (g n) := valid_pds _ (hv _)
  choose r hr hb using fun n => parse_box (hg n).compact (hg n).offAxis
  refine ⟨g (slow 0), r (slow 0), ?_, slow_sym hg, Ep.slow_bd 1 (fun s => r (s 0)), .all ?_⟩
  · evt [Ep.le_slow 0 (fun _ => j)] with h
    unfold g
    rw [← pds_append, ← List.replicate_add, Nat.add_sub_of_le h]
    exact he _
  · intro
    exact ⟨hr _, fun x hx => hb _ _ (subset_closure hx)⟩

/-! ## Epoch interface -/

/-- Scoped use of the installation in proofs at the generic epoch.
Readiness comes from scheduling; installation is in the definition
of `Usually`. (See `Discharge` for existence.) -/
theorem withDepot {P : [Epoch] → Prop}
    (step : ∀ [Epoch] [Ep.cfg.Ready], Depot Ep.κ anchor → P) : Usually P := by
  unfold Usually Epoch.usual
  apply eventually_inf_principal.mpr
  change BySchedule (Epoch.Installable → P)
  exact Ep.ready_by_schedule.mono fun _hr ha => step ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry
