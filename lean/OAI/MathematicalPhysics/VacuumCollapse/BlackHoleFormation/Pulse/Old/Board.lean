module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Boat
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.ScreenProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Corner
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.SlabMono
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# From the geometry through the cut to an AP ribbon

Getting this ribbon from one solution
uses the compactness of the cut, extraction and calibration of
the scri gauge. Stability additionally uses convergence up to
the cut and a prescription for continuing a datum beyond the
edge. Even where everything locally converges with ordinary
derivatives, a radial integration from infinity may be needed
for the AP fields; power substitution handles that too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Board

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Boarding the collar

From geometric readiness through a ribbon obtain boarding, once
we provide the incoming datum. This includes determining
the scri gauge and reading off the bill.
-/

section

open AP AP.Scri Embark

def strip (a r : ℝ) (edge : V 3 → ℝ) : Set Pt :=
  {p | p.v ∈ band a r ∧ p.w ∈ Icc 0 (edge (n p.u) + r) ∧ p.u ≠ 0}

/-- Geometry available on a fixed ribbon, with outer boundary defined using
a fixed edge even when perturbing to a new solution. -/
structure Ready (k : ℕ) (a r : ℝ) (edge : V 3 → ℝ) (s : Sol) : Prop where
  pos : 0 < r
  inner {x} : rad x = 1 → 0 < edge x
  valid {x v w} : rad x = 1 → v ∈ band a r → w ∈ Icc 0 (edge x + r) →
    w < 2 ∧ ∀ᶠ z in 𝓝[Collar.side] (ap v w x), Collar.Center ↑(k+10 : ℕ) s.cap z

variable {k : ℕ} {ε a r d : ℝ} {edge : V 3 → ℝ} {s : Sol}

lemma finite_le (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma ten_le (k : ℕ) : (10 : ℕ∞ω) ≤ ↑(k+10 : ℕ) := by
  exact_mod_cast Nat.le_add_left 10 k

lemma strip_depth {p} (hp : p ∈ strip a r edge) {w} (hw : w ∈ Icc 0 p.w) :
    BondiChart.atDepth p w ∈ strip a r edge :=
  ⟨hp.1, ⟨hw.1, hw.2.trans hp.2.1.2⟩, hp.2.2⟩

namespace Ready
variable (h : Ready k a r edge s) {p : Pt} {q : Sky}
include h

lemma base (hv : q.1 ∈ band a r) (hq : q.2 ≠ 0) : here q ∈ strip a r edge :=
  ⟨hv, ⟨le_rfl, (add_pos (h.inner (rad_n hq)) h.pos).le⟩, hq⟩

lemma lt (hp : p ∈ strip a r edge) : p.w < 2 :=
  (h.valid (rad_n hp.2.2) hp.1 hp.2.1).1

lemma hood (hp : p ∈ strip a r edge) :
    ∀ᶠ z in 𝓝[Collar.side] (event p), Collar.Center ↑(k+10 : ℕ) s.cap z :=
  (h.valid (rad_n hp.2.2) hp.1 hp.2.1).2

lemma center (hp : p ∈ strip a r edge) :
    Collar.Center ↑(k+10 : ℕ) s.cap (event p) := by
  apply (h.hood hp).self_of_nhdsWithin
  change 0 ≤ W (ap p.v p.w (n p.u))
  rw [W_ap _ (h.lt hp) (rad_n hp.2.2)]
  exact hp.2.1.1

lemma good [PhysicalAPI] [CurvatureAPI] (hp : p ∈ strip a r edge) :
    (Collar.chart s.cap).Good p :=
  Collar.good hp.2.2 ⟨hp.2.1.1, h.lt hp⟩ fun _ hw =>
    (h.hood (strip_depth hp hw)).mono fun _ ht => ht.mono (ten_le k)

lemma shore : Shore s.cap (band a r) :=
  fun {_} hv hq => ⟨hq, (h.hood (h.base hv hq)).mono fun _ ht => ht.mono (ten_le k)⟩

variable [ExtractAPI]

lemma cd (hp : p ∈ strip a r edge) : ContDiffAt ℝ k (u s.cap) p := by
  refine cd_extract (finite_le k) hp.2.2 (h.lt hp) ?_ ?_ ?_
  all_goals
    rw [uIcc_of_le hp.2.1.1]
    intro w hw
    have hc := h.center (strip_depth hp hw)
  · exact hc.metric.det_ne
  · exact hc.metric.contDiffAt.of_le (by
      exact_mod_cast show k + 3 ≤ k + 10 from Nat.add_le_add_left (by decide) k)
  · exact hc.cd.of_le (by exact_mod_cast Nat.le_add_right k 10)

variable [PhysicalAPI] [CurvatureAPI]

lemma rep (hp : p ∈ strip a r edge) :
    (Collar.chart s.cap).Represents (u s.cap) p :=
  represents_extract (h.good hp)

lemma full (hp : p ∈ strip a r edge) : FullAt 1 (lapse level) (u s.cap) p := by
  rw [funext lapse_level]
  exact (h.rep hp).full

variable [ReadAPI]

lemma embark {row rig f} (hs : s.Good k row ε rig f)
    (ha : s.b.v = a) (he : 0 < ε)
    (hd : 0 < d) (hlt : d < r)
    (hedge : ∀ x, rad x = 1 → s.b.edge x + d ≤ edge x + r)
    {i : Inlet} (hi : i.Good k)
    (left : ∀ p ∈ strip a d s.b.edge, p.v = a → i.left (p.w, p.u) = (u s.cap p).ψ 4)
    (hb : ∀ y, y ≠ 0 → i.bill y = bill s.cap a y) :
    Boarded k ε a d s i := by
  have hv : band a d ⊆ band a r := band_mono hlt.le
  have hsub : strip a d s.b.edge ⊆ strip a r edge := by
    rintro p ⟨pv, ⟨hw, hw'⟩, hu⟩
    exact ⟨hv pv, ⟨hw, hw'.trans (hedge _ (rad_n hu))⟩, hu⟩
  refine ⟨?_, ha, fun {_} hp => h.shore (hv hp), ?_⟩
  · refine ⟨hd, ⟨he, hi, ?_, hs.shape.cut.edge_cd⟩, h.shore.live.mono hv, equiv s.cap,
      fun hp => h.cd (hsub hp), fun hp => h.full (hsub hp),
      fun hp pv => (left _ hp pv).symm, ?_,
      fun {y} hy => (h.shore (q := (a, y)) (band_mem h.pos.le) hy).smooth⟩
    · intro n hn
      obtain ⟨hs₀, hs₁, hs₂⟩ := hs.shape.cut.bounds hn
      exact ⟨hs₀.trans hs₁, hs₂⟩
    · intro v y vv hy
      have hr : uIcc a v ⊆ band a d := uIcc_subset_Icc (band_mem hd.le) vv
      exact h.shore.trace (q := (v, y)) (hr.trans hv) hy hb
  · intro p hp
    have hz := hsub hp
    exact (h.rep hz).metric.symm.trans (cg_event hz.2.2 (h.lt hz)
      (fun _ _ => rfl) (equiv s.cap p hz.2.2))

end Ready

end

/-!
## A uniform ribbon

Choose fixed positive margins around the reference face. In
a perturbation step these do not depend on the sequence index.
No uniformity is needed for smoothness through scri.
-/

section

open AP AP.Scri Embark

variable {c : Cut} {l : ℕ∞ω} {r : ℝ}

/-- A ribbon fitting in the prescribed open region. -/
def Wide (c : Cut) (r : ℝ) (U : Set (V 4)) : Prop :=
  ∀ {x v w}, rad x = 1 → v ∈ band c.v r → w ∈ Icc 0 (c.edge x + r) →
    w < 2 ∧ U ∈ 𝓝 (ap v w x)

lemma edge_pos (hc : c.Regular l) {x} (hx : rad x = 1) : 0 < c.edge x :=
  (hc.bounds hx).1.trans (hc.bounds hx).2.1

open Metric in
lemma eventually_wide (hc : c.Regular l) {U} (hU : U ∈ 𝓝ˢ c.cut) :
    ∀ᶠ r in 𝓝[>] 0, Wide c r U := by
  have ht : ∀ᶠ z in 𝓝 (c.v, (0:ℝ)), ∀ p ∈ c.cut,
      W p + z.2 < 2 ∧ U ∈ 𝓝 (ap z.1 (W p + z.2) (N p)) := by
    refine hc.compact.eventually_all fun p hp => ?_
    rw [← nhds_prod_eq]
    have hb : ContinuousAt (fun z => W z.2 + z.1.2) ((c.v, (0:ℝ)), p) :=
      ((continuous_W.comp continuous_snd).add continuous_fst.snd).continuousAt
    have ha := continuous_ap.continuousAt.comp (continuous_fst.fst.continuousAt.prodMk
      (hb.prodMk ((cd_N (k := 0) hp.2.1).continuousAt.comp continuous_snd.continuousAt)))
    refine Eventually.and (hb.eventually (gt_mem_nhds (by simpa using hp.2.1)))
      (ha.eventually (p := fun x => U ∈ 𝓝 x) ?_)
    simp only [Function.comp_apply, ← hp.1, add_zero, ap_WN]
    exact eventually_eventually_nhds.mpr (nhds_le_nhdsSet hp hU)
  obtain ⟨d, hd, hsub⟩ := nhds_basis_closedBall.mem_iff.mp ht
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc] at hsub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with r hr
  intro x v w hx hv hw
  let t := min w (c.edge x)
  have hd' : w - t ∈ band 0 d :=
    ⟨(sub_nonpos.mpr hd.le).trans (sub_nonneg.mpr (min_le_left ..)),
      sub_le_iff_le_add'.mpr (by
        dsimp [t]
        rw [zero_add, ← min_add_add_right]
        exact le_min (le_add_of_nonneg_right hd.le) (hw.2.trans (add_le_add le_rfl hr)))⟩
  have hl : t < 2 := (min_le_right ..).trans_lt (hc.bounds hx).2.2
  simpa only [W_ap _ hl hx, N_ap _ hl hx, add_sub_cancel] using
    @hsub (v, w-t) ⟨band_mono hr hv, hd'⟩ _ (hc.ap_cut hx (w := t)
      ⟨le_min hw.1 (edge_pos hc hx).le, min_le_right ..⟩)

variable {k m : ℕ} {ε : ℝ} {s : Sol} {row : ADS.Star.Row} {rig : NP.Rig} {f : Filling}

def Props (k : ℕ) (s : Sol) (q : V 4) : Prop :=
  0 ≤ W q → Collar.Center ↑(k+10 : ℕ) s.cap q

lemma Wide.ready (hc : c.Regular l) {U} (h : Wide c r U) (hr : 0 < r)
    (hU : ∀ q ∈ U, Props k s q) :
    Ready k c.v r c.edge s := by
  refine ⟨hr, fun hx => edge_pos hc hx, ?_⟩
  intro x v w hx hv hw
  obtain ⟨hl, hm⟩ := h hx hv hw
  refine ⟨hl, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hm] with q hq using hU q hq

lemma eventually_ready (hs : s.Good (k+10) row ε rig f) :
    ∀ᶠ r in 𝓝[>] 0, Ready k s.b.v r s.b.edge s := by
  have hc := hs.shape.cut
  have hU : ∀ᶠ q in 𝓝ˢ s.b.cut, Props k s q :=
    eventually_nhdsSet_iff_forall.mpr fun p hp =>
      eventually_nhdsWithin_iff.mp (hs.center p hp)
  filter_upwards [eventually_wide hc hU, self_mem_nhdsWithin] with r hw hr
    using hw.ready hc hr (fun _ hz => hz)

structure Fleet (k m : ℕ) (r : ℝ) (s : Sol) (t : ℕ → Sol) : Prop where
  old : Ready k s.b.v r s.b.edge s
  new : ∀ᶠ i in atTop, Ready k s.b.v r s.b.edge (t i)
  cap {p} : p ∈ strip s.b.v r s.b.edge →
    (∀ᶠ z in atTop ×ˢ 𝓝 (event p), Props k (t z.1) z.2) ∧
    Collar.Ram m ↑(k+10 : ℕ) atTop (fun i => Collar.pack (t i).cap)
      (Collar.pack s.cap) (event p)

variable {t : ℕ → Sol} {g : ℕ → Filling}

lemma eventually_fleet (hs : s.Good (k+10) row ε rig f)
    (h : Sol.Step (k+10) row ε rig g t s) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ ∀ᶠ r in 𝓝[>] 0, Fleet k m r s t := by
  obtain ⟨m, pos, even, tends⟩ := h.cap.tends
  refine ⟨m, pos, even, ?_⟩
  have hc := hs.shape.cut
  have hU : ∀ᶠ z in atTop ×ˢ 𝓝ˢ s.b.cut, Props k (t z.1) z.2 := by
    refine hc.compact.mem_prod_nhdsSet_of_forall fun p hp => ?_
    obtain ⟨u, hu, v, hv, H⟩ := eventually_prod_iff.mp (h.cap.valid hp)
    exact eventually_prod_iff.mpr ⟨u, hu, _, eventually_nhdsWithin_iff.mp hv,
      fun {_} hi {_} hq hw => H hi (hq hw)⟩
  obtain ⟨u, hu, U, hU, H⟩ := eventually_prod_iff.mp hU
  have hV := eventually_nhdsSet_iff_forall.mpr
    fun _ hp => eventually_nhdsWithin_iff.mp (tends _ hp)
  filter_upwards [eventually_ready hs, eventually_wide hc hU, eventually_wide hc hV]
    with r hr hw hv
  refine ⟨hr, hu.mono (fun _ hi => hw.ready hc hr.pos fun _ hq => H hi hq), ?_⟩
  intro p hp
  have hx := rad_n hp.2.2
  refine ⟨eventually_prod_iff.mpr ⟨u, hu, U, (hw hx hp.1 hp.2.1).2, @H⟩,
    mem_of_mem_nhds (hv hx hp.1 hp.2.1).2 ?_⟩
  change 0 ≤ W _
  rw [W_ap _ (hr.lt hp) hx]
  exact hp.2.1.1

lemma below (hc : c.Regular l) {F : V 3 → ℝ}
    (hF : ∀ x, rad x = 1 → ContinuousAt F x ∧ c.edge x < F x) :
    ∀ᶠ r in 𝓝[>] 0, ∀ x, rad x = 1 → c.edge x + r < F x := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  refine (isCompact_rad_eq 1).eventually_all fun x hx => ?_
  rw [← nhds_prod_eq]
  exact (((hc.edge_cd hx).continuousAt.comp continuous_snd.continuousAt).add
    continuous_fst.continuousAt).eventually_lt
    ((hF x hx).1.comp continuous_snd.continuousAt) (by simpa using (hF x hx).2)

lemma edge_near (h : Sol.Step k row ε rig g t s) (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ x, rad x = 1 → (t i).b.edge x < s.b.edge x + r := by
  refine (isCompact_rad_eq 1).eventually_all fun x hx => ?_
  have he := h.edge hx
  exact he.tendsto.eventually_lt (((he.contDiffAt.continuousAt.tendsto.comp
    tendsto_snd).add_const r)) (by simpa using hr)

/-- Matching at scri through a fixed margin, with exact retention
of the bridge. -/
public theorem track {j : ℕ} {M : ℝ} {B : Bridge} {a : V 4 → V 4} {U : Set ℝ}
    (hs : s.Good j row ε rig f) (h : Sol.Step k row ε rig g t s)
    (ht : s.Rigged B M ε a f U) (hv : s.b.v ∈ U) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ i in atTop, (t i).Rigged B M ε a (g i) (band s.b.v r) := by
  let P (i : ℕ) (p : V 4) := W p = 0 →
    Aligned ε (t i).b.past.χ (t i).R (g i) (t i).cap.g p ∧
    (t i).b.past.χ p = a (News.Insignia.old M (B.send (p 0) (N p)))
  have hc := hs.shape.cut
  have ev : ∀ᶠ z in atTop ×ˢ 𝓝ˢ s.b.cut, P z.1 z.2 := by
    refine hc.compact.mem_prod_nhdsSet_of_forall fun p hp => ?_
    by_cases hw : W p = 0
    · have m := (ht.seam (p := p) (hp.1.symm ▸ hv) hw).2
      have l := (hc.bounds (rad_N hp.2.1)).1
      filter_upwards [tendsto_snd.eventually m, h.scri ⟨hp, hw.trans_le l.le⟩ hw]
        with _ e s w using ⟨(s w).2, (s w).1.trans (e w)⟩
    · filter_upwards [tendsto_snd.eventually (continuous_W.continuousAt.eventually_ne hw)]
        with _ h e using (h e).elim
  obtain ⟨_, hu, V, hV, ho⟩ := eventually_prod_iff.mp ev
  filter_upwards [eventually_wide hc hV, self_mem_nhdsWithin] with r wide hr
  filter_upwards [hu] with i hi
  refine ⟨ht.good, ht.scale, ?_⟩
  intro p hp hw
  have hn := rad_N (hw.trans_lt zero_lt_two)
  have v := (wide hn hp ⟨le_rfl, (add_pos (edge_pos hc hn) hr).le⟩).2
  rw [show ap (p 0) 0 (N p) = p from hw ▸ ap_WN p] at v
  exact ⟨(ho hi (mem_of_mem_nhds v) hw).1,
    mem_of_superset v fun _ h w => (ho hi h w).2⟩

end

/-!
## Convergence of the extracted AP fields

This is on the whole thickened ribbon after power substitution;
there is ordinary convergence off scri as a consequence.
-/

section

open AP AP.Scri Embark

variable {k m : ℕ} {r : ℝ} {s : Sol} {t : ℕ → Sol} {p : Pt}

lemma cd_power {m} {l : ℕ∞ω} : ContDiffAt ℝ l (Pt.power m) p :=
  (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.pow _)).prodMk contDiffAt_snd

namespace Fleet
variable (h : Fleet k m r s t) (hm : 0 < m) (he : Even m)
variable [PhysicalAPI]
include h

lemma pack (hp : p.power m ∈ strip s.b.v r s.b.edge) :
    TendsCAt (k+1) atTop (fun i => Collar.pack (t i).cap ∘ event ∘ Pt.power m)
      (Collar.pack s.cap ∘ event ∘ Pt.power m) p := by
  let base (p : Pt) := here (p.v, p.u)
  let f (p : Pt) := (event (base p), p.w)
  have hu : p.u ≠ 0 := hp.2.2
  have cd : ContDiffAt ℝ (k+1) f p :=
    ((cd_event (p := base p) hu).comp p
      ((contDiffAt_fst.fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)).prodMk
        contDiffAt_fst.snd
  have heq {q : Pt} (hq : q.u ≠ 0) : Collar.power m (f q) = event (q.power m) := by
    rw [Collar.power, ang_event (p := base q) hq zero_lt_two]
    rfl
  have hl : Kerr.x (f p).1 < 2 :=
    (x_event (p := base p) hu zero_lt_two).trans_lt zero_lt_two
  have ht := (h.cap hp).2 (f p) hl (h.old.lt hp) (heq hu)
  have hle : (k+1 : ℕ∞ω) ≤ ↑(k+10 : ℕ) := by
    exact_mod_cast Nat.add_le_add_left (by decide : 1 ≤ 10) k
  refine (cd.tendsCAt.andThen (ht.of_le hle)).congr ?_ ?_
  · exact (tendsto_snd.eventually (continuous_snd.continuousAt.eventually_ne hu)).mono
      fun _ hq => congrArg _ (heq hq)
  · exact (continuous_snd.continuousAt.eventually_ne hu).mono fun _ hq => congrArg _ (heq hq)

include he

lemma eventually_cd (hp : p.power m ∈ strip s.b.v r s.b.edge) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, ContDiffAt ℝ 3 (t z.1).cap.g (event (z.2.power m)) := by
  have hc := (cd_power (m := m) (p := p) (l := 0)).continuousAt
  have ht := ((cd_event (k := 0) hp.2.2).continuousAt.comp hc).tendsto
  have hevt : ∀ᶠ q in 𝓝 p, 0 ≤ W (event (q.power m)) := by
    filter_upwards [hc.snd.eventually_ne hp.2.2, hc.fst.snd.eventually
      (gt_mem_nhds (h.old.lt hp))] with q hu hw
    exact (he.pow_nonneg q.w).trans_eq (x_event (p := q.power m) hu hw).symm
  filter_upwards [(tendsto_fst.prodMk (ht.comp tendsto_snd)).eventually (h.cap hp).1,
    tendsto_snd.eventually hevt] with z hz he
  exact (hz he).metric.contDiffAt.of_le (le_trans (by decide) (ten_le k))

include hm
variable [CurvatureAPI] [ExtractAPI]

lemma ram (hp : p.power m ∈ strip s.b.v r s.b.edge) :
    TendsCAt k atTop (fun i => u (t i).cap ∘ Pt.power m) (u s.cap ∘ Pt.power m) p := by
  have hs (w : ℝ) (hw : w ∈ uIcc 0 p.w) :
      (BondiChart.atDepth p w).power m ∈ strip s.b.v r s.b.edge := by
    apply strip_depth hp (w := w^m)
    refine ⟨he.pow_nonneg _, ?_⟩
    rw [Pt.power_w, ← he.pow_abs w, ← he.pow_abs p.w]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rcases mem_uIcc.mp hw with ⟨h0, hl⟩ | ⟨hl, h0⟩
    · exact abs_le_abs_of_nonneg h0 hl
    · rw [abs_of_nonpos h0, abs_of_nonpos (hl.trans h0)]
      exact neg_le_neg hl
  exact tends_extract_ram (finite_le k) hm (h.old.good hp)
    (fun w hw => h.eventually_cd he (hs w hw))
    (fun w hw => (h.pack (hs w hw)).fst)
    (fun w hw => (h.pack (hs w hw)).snd.fst.apply)
    (fun w hw a => ((h.pack (hs w hw)).snd.snd.fst.apply a).apply)
    (fun w hw => (h.pack (hs w hw)).snd.snd.snd.of_le (by simp))

lemma tends_inside (hp : p ∈ strip s.b.v r s.b.edge) (hw : 0 < p.w) :
    TendsCAt k atTop (fun i => u (t i).cap) (u s.cap) p := by
  let f (q : Pt) : Pt := ((q.v, q.w ^ (m:ℝ)⁻¹), q.u)
  have cd : ContDiffAt ℝ k f p :=
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.rpow_const_of_ne hw.ne')).prodMk
      contDiffAt_snd
  have hf : ∀ᶠ q in 𝓝 p, (f q).power m = q := by
    filter_upwards [continuous_fst.snd.continuousAt.eventually (le_mem_nhds hw)] with q hq
    exact Prod.ext (Prod.ext rfl (Real.rpow_inv_natCast_pow hq hm.ne')) rfl
  have hp' : (f p).power m ∈ strip s.b.v r s.b.edge := by rwa [hf.self_of_nhds]
  refine (cd.tendsCAt.andThen (h.ram hm he hp')).congr ?_ ?_
  · exact (tendsto_snd.eventually hf).mono fun _ hz => congrArg _ hz
  · exact hf.mono fun _ hz => congrArg _ hz

lemma corner :
    StrongNear k atTop (fun i => u (t i).cap ∘ Pt.power m) (u s.cap ∘ Pt.power m)
      {p | p.v = s.b.v ∧ p.w = 0 ∧ p.u ≠ 0} := by
  rintro p ⟨hv, hw, hu⟩
  have hb : band s.b.v r ∈ 𝓝 p.v := hv.symm ▸ band_mem_nhds h.old.pos
  have hl : p.w ^ m < r := by rw [hw, zero_pow hm.ne']; exact h.old.pos
  filter_upwards [continuous_fst.fst.continuousAt.tendsto hb,
    (continuous_fst.snd.continuousAt.pow m).eventually (ge_mem_nhds hl),
    continuous_snd.continuousAt.eventually_ne hu] with q hv hw hu
  apply h.ram hm he
  exact ⟨hv, ⟨he.pow_nonneg _, hw.trans
    (le_add_of_nonneg_left (h.old.inner (rad_n hu)).le)⟩, hu⟩

end Fleet

end

/-!
## Carrying the extension beyond the edge

We are free to issue an incoming datum extended arbitrarily past
the edge. Here we translate such extensions by localized
differences of geometric data.
-/

section
open scoped AP.Reg
open AP AP.Scri Embark

variable {k m : ℕ} {r : ℝ} {s : Sol} {c : Cut} {q : Sky}

def height (c : Cut) (q : Sky) := c.edge (n q.2)

def taper (c : Cut) (r : ℝ) (q : Sky) :=
  Real.smoothTransition ((height c q + r - q.1) / (r/2))

def lift (c : Cut) (q : Sky) : Pt := ((c.v, q.1), q.2)

lemma lift_cd : ContDiffAt ℝ k (lift c) q :=
  (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd

lemma lift_mem (hr : 0 < r) (hq : q.2 ≠ 0) (hw : q.1 ∈ Icc 0 (height c q + r)) :
    lift c q ∈ strip c.v r c.edge :=
  ⟨band_mem hr.le, hw, hq⟩

lemma psi_cd {x : State} : ContDiffAt ℝ k (fun y : State => y.ψ 4) x := by
  ap_reg

lemma height_cd (hc : c.Regular k) (hq : q.2 ≠ 0) :
    ContDiffAt ℝ k (height c) q :=
  (hc.edge_cd (rad_n hq)).comp q ((contDiffAt_n hq).comp q contDiffAt_snd)

lemma taper_cd (hc : c.Regular k) (hq : q.2 ≠ 0) :
    ContDiffAt ℝ k (taper c r) q :=
  (Real.smoothTransition.contDiff (n := k)).contDiffAt.comp q
    ((((height_cd hc hq).add contDiffAt_const).sub contDiffAt_fst).div_const _)

variable [ExtractAPI]

def mask (c : Cut) (r : ℝ) (s : Sol) : Beam :=
  fun q => taper c r q • (u s.cap (lift c q)).ψ 4

lemma mask_one (hr : 0 < r) (hw : q.1 ≤ height c q + r/2) :
    mask c r s q = (u s.cap (lift c q)).ψ 4 := by
  rw [mask, taper, Real.smoothTransition.one_of_one_le, one_smul]
  exact (le_div_iff₀ (half_pos hr)).mpr (by linarith)

lemma mask_off (hc : c.Regular k) (hr : 0 < r) (hq : q.2 ≠ 0) (hw : height c q + r < q.1) :
    ∀ᶠ y in 𝓝 q, ∀ s, mask c r s y = 0 := by
  filter_upwards [((height_cd hc hq).continuousAt.add continuousAt_const).eventually_lt
    continuous_fst.continuousAt hw] with y hy s
  rw [mask, taper, Real.smoothTransition.zero_of_nonpos, zero_smul]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (half_pos hr).le

lemma mask_spin : Weight 2 (mask c r s) := by
  intro w d y hd hy
  have ht : taper c r (w, d • y) = taper c r (w, y) := by
    simp only [taper, height, n_smul hd]
  have hu : u s.cap (lift c (w, d • y)) = (u s.cap (lift c (w, y))).turn d :=
    equiv s.cap (lift c (w, y)) hy _ hd
  change mask c r s (w, d • y) = _ * mask c r s (w, y)
  rw [mask, mask, ht, hu, State.turn_ψ, mul_smul_comm]
  rfl

lemma mask_cd (hc : c.Regular k) (h : Ready k c.v r c.edge s)
    (hq : q.2 ≠ 0) (hw : 0 ≤ q.1) :
    ContDiffAt ℝ k (mask c r s) q := by
  rcases le_or_gt q.1 (height c q + r) with hy | hy
  · exact (taper_cd hc hq).smul ((psi_cd.comp _
      (h.cd (lift_mem h.pos hq ⟨hw, hy⟩))).comp q lift_cd)
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((mask_off hc h.pos hq hy).mono fun _ hz => hz s)

variable {t : ℕ → Sol}

lemma mask_tends [PhysicalAPI] [CurvatureAPI] (hm : 0 < m) (he : Even m)
    (hc : s.b.toCut.Regular k) (h : Fleet k m r s t)
    (hq : q.2 ≠ 0) (hw : 0 < q.1) :
    TendsCAt k atTop (fun i => mask s.b.toCut r (t i)) (mask s.b.toCut r s) q := by
  rcases le_or_gt q.1 (height s.b.toCut q + r) with hy | hy
  · have ht := h.tends_inside hm he (lift_mem h.old.pos hq ⟨hw.le, hy⟩) hw
    exact (taper_cd hc hq).tendsCAt.smul (lift_cd.tendsCAt.andThen (ht.post psi_cd))
  · have hz := mask_off hc h.old.pos hq hy
    exact (tendsCAt_fixed (c := (0:ℂ))).congr
      ((tendsto_snd.eventually hz).mono fun _ hz => (hz _).symm)
      (hz.mono fun _ hz => (hz _).symm)

def transfer (s : Sol) (i : Inlet) (r : ℝ) (s' : Sol) : Inlet where
  bill := bill s'.cap s.b.v
  left q := i.left q + (mask s.b.toCut r s' q - mask s.b.toCut r s q)

variable {i : Inlet} {s' : Sol}

lemma transfer_good [PhysicalAPI]
    (hc : s.b.toCut.Regular k) (h : Ready k s.b.v r s.b.edge s)
    (h' : Ready k s.b.v r s.b.edge s') (hi : i.Good k) :
    (transfer s i r s').Good k where
  cash := h'.shore.cash (band_mem h'.pos.le)
  spin w := (hi.spin w).add ((mask_spin w).sub (mask_spin w))
  cd hw hq := (hi.cd hw hq).add ((mask_cd hc h' hq hw.1).sub (mask_cd hc h hq hw.1))

lemma transfer_tends [PhysicalAPI] [CurvatureAPI] (hm : 0 < m) (he : Even m)
    (hc : s.b.toCut.Regular k) (h : Fleet k m r s t) (hi : i.Good k) :
    StrongNear k atTop (fun j => (transfer s i r (t j)).left)
      i.left (Ioc 0 2 ×ˢ {y | y ≠ 0}) := by
  rintro p ⟨⟨hw, hw'⟩, hp⟩
  filter_upwards [continuous_snd.continuousAt.eventually_ne hp,
    continuous_fst.continuousAt.eventually (lt_mem_nhds hw),
    (hi.cd ⟨hw.le, hw'⟩ hp).eventually (by simp)] with q hq hw hcd
  have ht := mask_tends hm he hc h hq hw
  simpa only [sub_self, add_zero] using!
    hcd.tendsCAt.add (ht.sub ht.contDiffAt.tendsCAt)

lemma transfer_left (hr : 0 < r) {p : Pt} (hv : p.v = s.b.v)
    (hw : p.w ≤ s.b.edge (n p.u) + r/2)
    (hi : i.left (p.w, p.u) = (u s.cap p).ψ 4) :
    (transfer s i r s').left (p.w, p.u) = (u s'.cap p).ψ 4 := by
  have hw' : (p.w, p.u).1 ≤ height s.b.toCut (p.w, p.u) + r/2 := hw
  have hl : lift s.b.toCut (p.w, p.u) = p :=
    Prod.ext (Prod.ext hv.symm rfl) rfl
  simp only [transfer, hi, mask_one hr hw', hl, add_sub_cancel]

end

/-!
## Boarding theorem
-/

section

open AP AP.Scri Embark

variable [ExtractAPI] [PhysicalAPI] [CurvatureAPI]

lemma static_bill
    {k : ℕ} {row rig f} {s : Sol} {ε r : ℝ} (hs : s.Good (k+10) row ε rig f)
    (h : Ready k s.b.v r s.b.edge s)
    (static : ∀ p ∈ s.b.cut, W p = 0 → ∀ᶠ q in 𝓝 p, Ideal.SchwarzAt ε s.cap.g q)
    {y} (hy : y ≠ 0) : bill s.cap s.b.v y = (ε, 0, 0) := by
  have hr {y} (hy : y ≠ 0) : u s.cap (here (s.b.v, y)) = Sch.rest ε 0 := by
    let p := here (s.b.v, y)
    have hn := rad_n hy
    have hc := hs.shape.cut.ap_cut hn (w := 0) ⟨le_rfl, (h.inner hn).le⟩
    refine Ideal.CutData.extract_sch (h.good (p := p)
      (h.base (band_mem h.pos.le) hy)) ?_
    rintro w ⟨hw₀, hw⟩
    obtain rfl : w = 0 := le_antisymm hw hw₀
    have hz : W (event p) = 0 := x_event hy zero_lt_two
    exact ((cd_event (p := p) (k := 0) hy).continuousAt.eventually
      (static _ hc hz)).mono fun _ hz _ => hz
  have hv {z} (hz : z ≠ 0) : signal s.cap (s.b.v, z) = 0 := by
    rw [signal, hr hz]
    rfl
  have hd {z} (hz : z ≠ 0) : dz (signal s.cap) (s.b.v, z) = 0 := by
    exact (eth_congr ((eventually_ne_nhds hz).mono fun _ h => hv h)).trans (eth_const _ _)
  have hd' : dz (dz (signal s.cap)) (s.b.v, y) = 0 := by
    exact (eth_congr ((eventually_ne_nhds hy).mono fun _ h => hd h)).trans (eth_const _ _)
  rw [bill, hr hy, unemit, weyl2, hd', hv hy]
  simp only [map_zero, zero_mul, mul_zero, Complex.ofReal_zero, sub_zero, add_zero]
  rfl

variable [ReadAPI]

/-- Given a perturbation of the solution through the old cut, carry the
boat with it. We use the same extension rule on the whole sequence;
the width is chosen just once. -/
public theorem carry {k : ℕ} {row rig f} {g : ℕ → Filling}
    {x : Sol} {ε a r : ℝ} (hs : x.Good (k+10) row ε rig f)
    {i : Inlet} (hx : Boarded k ε a r x i)
    {t : ℕ → Sol} (hc : Sol.Step (k+10) row ε rig g t x) :
    ∀ᶠ d in 𝓝[>] 0, ∃ y : ℕ → Inlet,
      (∀ᶠ j in atTop, Boarded k ε a d (t j) (y j)) ∧
      Embark.Conv k a (fun j => (t j).embark ε (y j)) (x.embark ε i) := by
  obtain rfl := hx.v
  have h0 := (hs.mono (Nat.le_add_right ..)).shape.cut
  obtain ⟨m, hm, he, ev⟩ := eventually_fleet hs hc
  obtain ⟨r', h, hr⟩ := (ev.and
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hx.embark.width))).exists
  have hpos := h.old.pos
  have hi := hx.embark.cargo.inlet
  filter_upwards [Ioc_mem_nhdsGT (show 0 < r'/4 by positivity)] with d ⟨hd, hl⟩
  refine ⟨fun j => transfer x i r' (t j), ?_, ?_⟩
  · filter_upwards [hc.good, h.new, edge_near hc hd] with j ht hj hw
    refine hj.embark (ht.mono (Nat.le_add_right ..)) (hc.same_v j)
      (show 0 < ε from hx.embark.cargo.pos) hd (by linarith) ?_
      (transfer_good h0 h.old hj hi) ?_ (fun _ _ => rfl)
    · intro y hy
      linarith [hw y hy]
    · rintro p ⟨-, ⟨hw₀, hp⟩, hu⟩ hv
      have hl : p.w ≤ x.b.edge (n p.u) + r'/2 := by
        linarith [hw _ (rad_n hu)]
      apply transfer_left hpos hv hl
      have hp : p ∈ strip x.b.v r x.b.edge :=
        ⟨by rw [hv]; exact band_mem hx.embark.width.le, ⟨hw₀, by linarith⟩, hu⟩
      exact (hx.embark.left hp hv).symm
  · exact ⟨fun hy => (hc.edge hy).of_le (by norm_cast; omega), transfer_tends hm he h0 h hi,
      m, hm, he, h.corner hm he⟩

public theorem center {k : ℕ} {row rig f} {s : Sol} {ε : ℝ}
    (he : 0 < ε) (hs : s.Good (k+10) row ε rig f)
    (static : ∀ p ∈ s.b.cut, W p = 0 → ∀ᶠ q in 𝓝 p, Ideal.SchwarzAt ε s.cap.g q)
    {i : Inlet} (hi : i.Good k) (hb : ∀ q, i.bill q = (ε, 0, 0))
    {F : V 3 → ℝ} (hF : ∀ x, rad x = 1 → ContinuousAt F x ∧ s.b.edge x < F x)
    (hleft : ∀ p : Pt, p.u ≠ 0 → p.v = s.b.v → p.w ∈ Icc 0 (F (n p.u)) →
      (Collar.chart s.cap).Good p →
      i.left (p.w, p.u) = (u s.cap p).ψ 4) :
    ∀ᶠ d in 𝓝[>] 0, Boarded k ε s.b.v d s i := by
  obtain ⟨r, hr⟩ := (eventually_ready hs).exists
  filter_upwards [Ioo_mem_nhdsGT hr.pos, below hs.shape.cut hF] with d ⟨hd, hl⟩ hsub
  refine hr.embark (hs.mono (Nat.le_add_right ..)) rfl he hd hl
    (fun _ _ => by gcongr) hi ?_ ?_
  · rintro p ⟨hv, ⟨hw₀, hw⟩, hu⟩ he
    exact hleft p hu he ⟨hw₀, hw.trans (hsub _ (rad_n hu)).le⟩
      (hr.good ⟨band_mono hl.le hv, ⟨hw₀, hw.trans (by gcongr)⟩, hu⟩)
  · exact fun y hy => (hb y).trans (static_bill hs hr static hy).symm

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Board
