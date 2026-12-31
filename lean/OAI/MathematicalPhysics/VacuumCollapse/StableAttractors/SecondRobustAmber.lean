module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.SecondRobustCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap

/-!
# Amber: tracking the possible large potentials

We reduce the routing hypotheses for stabilization ([V] L3) to
packet tests based on an amber warning flag. Internal to the robust
propagation proof (Bridge).

* Background checks, independent of packets.
* Track the flag via the second jet of the aligned metric.
  Away from nodes, any trigger requires presence of the fast wave;
  it can't be as deep in the cusp as a prospective packet launch
  (`amber_depth`; exponents in `Pace`).
  We also show: in Carve, triggers are confined to thin tubes near
  nodes (`carve_thin`, for Thread).
* In stabilization: clip off packets to meet the requirements of
  `Packing` in each parcel. It suffices that packets cover any triggers
  on the actual support of interest; we also need coverage *with room*
  (interior), even for triggers in the packets themselves. See `Load`
  for the precise criterion.
* `route`: reduces everything to doing two kinds of tests
  (`PatchTest` for short estimates and `LongTest` for long)
  where `Load` is required. We use saturation so it will suffice
  to do the tests at infinitesimal widths.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance

open scoped Accelerate
open Filter Topology Set Aug ER Wave

namespace Robust

/-- `amber` warns of possible large potential discrepancy. A strict
test; clipping at this level will be convenient. -/
def amber (k : ℝ) (a b : Coeff IdS) : Prop :=
  k ^ (-0.02 : ℝ) < ‖a - b‖

/-! ## Background estimates -/

variable {K : Scale}

theorem tiny_ball {E : Type} [PseudoMetricSpace E] {z : E} {x : ℋ E} {d : ℋ ℝ}
    (hd : Cv d 0) (hx : Ev (x ∈ Metric.closedBall z d)) : Cv x z :=
  tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero' (Ev.all dist_nonneg) hx hd

/-- Stable temporal condition. -/
def Fleet (g : ℋ (Ten ℝ)) := ∃ v, Cv g v ∧ Temporal (unpack v)

private theorem Fleet.adm {g : ℋ (Ten ℝ)} (hf : Fleet g) : K.g.Adm (unpack g) :=
  let ⟨_, hc, ht⟩ := hf
  let ⟨ha, hb⟩ := temp_cv hc ht
  ⟨ha, hb.of_ordinary⟩

theorem Fleet.safe {g : ℋ (Ten ℝ)} (hf : Fleet g) {τ : ℝ} (ht : 0 < τ) :
    Ev (Train.Safe g (K.val ^ τ)) := by
  obtain ⟨v, hc, hv⟩ := hf
  have hd := hv.lorentz.det
  have hz : unpack (invTen v) 0 0 ≠ 0 := by rw [invTen_unpack]; exact hv.inv_zero_neg.ne
  have hi : Ev (‖invTen g‖ ≤ K.val ^ τ) := by
    dominance only [(hc.post (invTen_cAt hd).continuousAt).dom, ht]
  have hn : Ev (‖normalizer g‖ ≤ K.val ^ τ) := by
    dominance only [(hc.post (normalizer_cAt hd hz).continuousAt).dom, ht]
  evt [(temp_cv hc hv).1, hi, hn] with h hi hn
  exact ⟨h, hi, hn⟩

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℋ (E → F)} {x : ℋ E}
  {d : ℋ ℝ}

theorem turn_jets [Finite ι] {r : ℕ}
    (hf : Ev (CAt r f x))
    (hb : ∀ w : List ι, w.length ≤ r → Ev (‖pds w f x‖ ≤ d)) :
    Ev (Train.Jets r f x d) := by
  exact (hf.and (Ev.forall_words hb)).mono fun h => ⟨h.1, h.2⟩

theorem set_jets [Finite ι] {r : ℕ} (hf : K.g.Sym r f x 1 d)
    {τ : ℝ} (ht : ¬ K.Lo τ d) :
    Ev (Train.Jets r f x (K.val ^ τ)) :=
  turn_jets (hf.uc _ le_rfl) fun w hw => by
    dominance only [hf.along_bound w (by exact_mod_cast hw), ht]

private theorem twinned {l : ℕ∞} (hf : K.g.Sym l (f - g) x 1 d)
    (hg : K.g.Sym l g x 1 1) (hd : K.g.Dom d 1) :
    K.g.Twin l f g x 1 d :=
  ⟨(hf.mono hd).along_add hg, hg, hf⟩

end

/-- Background data required in any frame. -/
structure Understory (k H : ℝ) (b g : TenF) (r s : Frozen) (x : X 4) : Prop where
  ref : Train.Jets 2 b x H ∧ Train.Safe (b x) H
  settings : ContinuousAt r.data x ∧ ContinuousAt s.data x
  small : ‖r.data x‖ ≤ H ∧ ‖s.data x - r.data x‖ ≤ Train.size k
  reg : CAt 2 g x
  safe : Train.Safe (g x) H

end Robust

namespace Focus.Presented
open scoped EvRW Source.Config

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {f : ℋ Image}
local notation "A" => Pinned.eqn p
local notation "B" => Pinned.eqn j.base
local notation "D" => j.D.wedge
local notation "k" => K.val

variable (h : Presented v K p)
include h
variable {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge))
include hx

theorem base_fleet : Fleet (j.base.pull x) :=
  (h.deck.pull_origin (hx.mono fun hx => h.inside hx)).2

theorem fleet : Fleet (p.pull x) :=
  let ⟨_, hc, ht⟩ := h.base_fleet hx
  ⟨_, (quarter (h.refl.pull hx)).cv hc, ht⟩

theorem ice_cost :
    K.g.Sym ⊤ j.base.ice.data x 1 1 ∧
    K.g.Sym ⊤ (p.ice.data - j.base.ice.data) x 1 (j.drift k) := by
  obtain ⟨n, z, hz, hc⟩ := h.house.stage.echo_cv hx
  have hb := (ice_period h.house.stage h.house.settings h.house.solves).1
  have hf := h.ice_pair hc (h.inside hz)
  refine ⟨hf.fixed.translate.congr ?_, hf.delta.translate.congr ?_⟩
  · evt []
    filter_upwards with y
    exact (Function.Periodic.zsmul hb n y).symm
  · evt [h.pin_period] with hp
    filter_upwards with y
    exact congrArg₂ (· - ·) (Function.Periodic.zsmul hp.1 n y).symm (Function.Periodic.zsmul hb n y).symm

theorem understory {τ : ℝ} (ht : 0 < τ) :
    Ev (Understory k (k ^ τ) j.base.pull p.pull j.base.ice p.ice x) := by
  obtain ⟨hb, hd⟩ := h.ice_cost hx
  have hj : Ev (Train.Jets 2 j.base.pull x (k ^ τ)) :=
    set_jets (((h.ref_pull hx).lower (by budget c [])).of_ordinary)
      (by dominance only [ht])
  have h₁ : Ev (‖j.base.ice.data x‖ ≤ k ^ τ) := by dominance only [hb.val, ht]
  have h₂ : Ev (‖p.ice.data x - j.base.ice.data x‖ ≤ Train.size k) := by
    change Ev (‖(p.ice.data - j.base.ice.data) x‖ ≤ _)
    unfold Train.size
    dominance only [hd.val, drift_mag K j]
  evt [hx, hj, h₁, h₂, (h.base_fleet hx).safe ht (K := K), (h.fleet hx).safe ht (K := K),
    h.refl.reg_pull, hd.uc 0 le_top] with hx hj h₁ h₂ hbs hs hr hd
  have hb := (h.base_ice_reg hx).continuousAt
  exact ⟨⟨hj, hbs⟩, ⟨hb, by simpa using! (hd.continuousAt.add hb)⟩,
    ⟨h₁, h₂⟩, (hr x hx).lower (by budget c []), hs⟩

/-! ## Tracking the flag -/

local notation "Δ" => (p.pull - j.base.pull)

theorem cost_delta {d : ℋ ℝ} (hd : K.g.Dom d 1) (hs : K.g.Dom (j.drift k) d)
    (hg : K.g.Sym 2 Δ x 1 d) :
    K.g.Dom (A x - B x) d := by
  obtain ⟨hb, hi⟩ := h.ice_cost hx
  have ht : K.g.Twin (0+2) p.pull j.base.pull x 1 d := by
    rw [zero_add]
    exact twinned hg (((h.ref_pull hx).lower (by budget c [])).of_ordinary) hd
  have hi : K.g.Twin 0 p.ice.data j.base.ice.data x 1 d :=
    twinned ((hi.lower le_top).mono hs) (hb.lower le_top) hd
  exact (Inp.eCoeff_twin (Frozen.input_twin ht hi)
    (h.fleet hx).adm (h.base_fleet hx).adm).sub_sym.val

theorem amber_test (ha : Ev (amber k (A x) (B x))) :
    ¬ K.g.Sym 2 Δ x 1 (k ^ (-0.05 : ℝ)) := by
  intro hg
  have hb := h.cost_delta hx (by dominance only) (by dominance only [drift_mag K j]) hg
  unfold amber at ha
  dominance only [ha, hb]

theorem amber_punct (ha : Ev (amber k (A x) (B x))) : Ev (x ∈ j.D.punct) := by
  by_contra hn
  have he : Ev (j.D.axis (x 0) = x) := by
    evt [Ev.not_iff.mpr hn] with hn
    exact (congrArg (X.cons (x 0)) (not_not.mp hn).symm).trans (X.cons_tail x)
  refine h.amber_test hx ha ((((h.axis _).along_move he).lower ?_).mono ?_)
  · budget c []
  · dominance only [drift_mag K j]

theorem amber_fast (hf : Resolves j K p f)
    (ha : Ev (amber k (A x) (B x))) (hn : Job.Away j.nodes x) :
    j.Outer x ∧ ¬ K.g.Sym 2 (p.pull - f.slow) x 1 (k ^ (-0.05 : ℝ)) := by
  have ho : j.Outer x := ⟨hx.and (h.amber_punct hx ha), hn⟩
  refine ⟨ho, fun hw =>
    h.amber_test hx ha (hw.along_trans (((h.slow hf ho).lower ?_).mono ?_))⟩
  · budget c []
  · dominance only [drift_mag K j]

/-- If the flag is triggered away from nodes, the resolved fast wave
must be present nearby. -/
theorem amber_shines (hf : Resolves j K p f)
    (ha : Ev (amber k (A x) (B x))) (hn : Job.Away j.nodes x) :
    j.Outer x ∧ Ev (x ∉ f.dark) := by
  obtain ⟨ho, hw⟩ := h.amber_fast hx hf ha hn
  refine ⟨ho, Ev.not_iff.mpr fun hz => hw (Gauge.Sym.zero.congr ?_)⟩
  exact (hf.germ_dark hz).mono fun he => he.mono fun _ he => sub_eq_zero.mpr he

omit [c.Ready] h hx in
/-- Launch depth exponent β versus allowed costs exponent τ, and
decay at launch. -/
structure Pace (j : Job c) (τ β : ℝ) : Prop where
  pos : 0 < τ
  small : τ ≤ 0.01
  rel : β = τ / 10000
  deep : 20 ≤ (j.m - 10) * β

omit [c.Ready] hx in
theorem pace (τ : ℝ) (ht : 0 < τ) (hs : τ ≤ 0.01) (hr : 100000000 / τ ≤ c.r) :
    Pace j τ (τ / 10000) := by
  refine ⟨ht, hs, rfl, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right h.m_bound ht.le, (div_le_iff₀ ht).mp hr, hs]

omit [c.Ready] h hx in
theorem Pace.positive {τ β} (hp : Pace j τ β) : 0 < β := by
  rw [hp.rel]
  exact div_pos hp.pos (by norm_num)

omit [c.Ready] h hx in
theorem Pace.minor {τ β} (hp : Pace j τ β) : β ≤ 0.000001 := by
  rw [hp.rel]
  linarith only [hp.small]

/-- And we're not as deep into the cusp as the intended packet launch. -/
theorem amber_depth {τ β} (hp : Pace j τ β)
    (ha : Ev (amber k (A x) (B x))) (hn : Job.Away j.nodes x) :
    ¬ K.Bd (-β) (j.ρ x) := by
  obtain ⟨f, hf⟩ := h.image
  obtain ⟨ho, hw⟩ := h.amber_fast hx hf ha hn
  obtain ⟨hρ, hρ', hc⟩ := h.rho_cost ho
  have hz := (h.wave hf ho).cost (c' := fun _ => k * (j.ρ x)⁻¹)
    (fun i => by dominance only [hc i])
  intro hl
  refine hw (hz.decost (n := 2) le_top fun b hb => ?_)
  unfold a
  dominance only [hρ, hρ', hb, h.deep, hp.deep, hl]

/-! ### Stronger Carve conclusions -/

omit hx in
theorem near_node_inside {i : j.Id} {n : ℋ ℤ} (hc : Cv (j.echo n x) (j.vertex i)) :
    Ev (x ∈ interior D) :=
  (hc.ev (isOpen_interior.mem_nhds (h.nodes_inside (vertex_node i)))).mono fun hx =>
    Job.Venue.Sound.echo_pull_interior (j := j) (n := n) (s := D)
      (fun z => (h.house.stage.periodic_D.int_mul n z).mp) hx

variable (ho : 8 ≤ j.order)
include ho

theorem carve_cost : K.g.Dom (A x - B x) 1 := by
  refine h.cost_delta hx Gauge.Dom.refl (by dominance only [drift_mag K j]) ?_
  have hg := h.carve ho hx (show 2 ≤ watch c from by budget c [])
  exact hg.mono (by dominance only [ho])

open Veil

theorem carve_center (ha : Ev (amber k (A x) (B x))) :
    ∃ (i : j.Id) (n : ℋ ℤ), Cv (j.echo n x) (j.vertex i) := by
  refine Job.near_node (fun hn => h.amber_test hx ha ?_)
  exact (h.away hx hn (show 2 ≤ watch c from by budget c [])).mono
    (by unfold charge; dominance only [ho])

theorem carve_radius (ha : Ev (amber k (A x) (B x))) {i : j.Id} {n : ℋ ℤ}
    (hc : Cv (j.echo n x) (j.vertex i)) :
    ordinary.Dom (X.tail (j.echo n x) - (j.beam i).a.path (j.echo n x 0)) (a k ^ 3) := by
  refine (Lens.path_dom (h.vertex_good i) (tendsto_pi_nhds.mp hc 0)).trans ?_
  suffices he : Ev (radius ((j.beam i).a.localize (j.echo n x)) ≤ 2 * a k ^ 3) from
    ⟨2, he.mono fun he => (Real.norm_of_nonneg (len_nonneg _)).le.trans (he.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two))⟩
  by_contra hn
  have hg := h.cap ho i _ hc
  evrw [show Ev (j.capSize i k (j.echo n x) = a k ^ j.order * a k ^ (1/4:ℝ)) from
    (Ev.not_iff.mpr hn).mono fun hn => by
      rw [Job.capSize, ite_eq_right hn]] at hg
  have hg : K.g.Sym 2 Δ (j.echo n x) 1 (k ^ (-0.05 : ℝ)) := by
    refine hg.decost (n := 2) le_top fun b hb => ?_
    unfold a
    dominance only [hb, ho]
  unfold Job.echo at hg
  refine h.amber_test hx ha (hg.translate.congr ?_)
  evt [h.echo n] with he
  filter_upwards with y
  exact (he y).symm

omit hx in
/-- In Carve, triggers are confined near nodes. Moreover by the
cap improvement, on any slice they're concentrated in power-thin
tubes: around each trigger x, no others on that slice except at
power-small distance. -/
theorem carve_thin :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ x ∈ D, amber k (A x) (B x) →
      ∀ y ∈ Metric.closedBall x r, y ∈ interior D ∧
        (x 0 = y 0 → amber k (A y) (B y) → dist x y ≤ k ^ (-0.5 : ℝ))) := by
  refine Spillover.right (fun r hr _ => ?_)
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun ha =>
    Ev.forall_imp.mpr fun y hd => ?_
  obtain ⟨i, n, hc⟩ := h.carve_center hx ho ha
  have hc' : Cv (j.echo n y) (j.vertex i) :=
    hc.congr_dist (squeeze_zero' (Ev.all dist_nonneg) (hd.mono fun hd => by
      simpa only [Job.echo, dist_add_right, dist_comm x, Metric.mem_closedBall] using hd) hr)
  have hy := h.near_node_inside hc'
  refine Ev.and hy (Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun ha' => ?_)
  have hy : Ev (y ∈ D) := hy.mono (fun h => interior_subset h)
  have hb := (h.carve_radius hx ho ha hc).sub (h.carve_radius hy ho ha' hc')
  have hb : ordinary.Dom (X.tail x - X.tail y) (a k ^ 3) := hb.congr (by
    evt [ht]
    rw [j.echo_tail, j.echo_tail, j.echo_time, j.echo_time, ht, sub_sub_sub_cancel_right])
  have he : Ev (‖X.tail x - X.tail y‖ ≤ k ^ (-0.5 : ℝ)) := by
    unfold a at hb
    dominance only [hb]
  evt [ht, he]
  rw [← X.cons_tail x, ← X.cons_tail y, dist_eq_norm, ← X.cons_sub, X.norm_cons, ht, sub_self,
    norm_zero, max_eq_right (norm_nonneg _)]
  exact he

end Focus.Presented

/-! ## Clipping and packing -/

namespace Robust

variable {p q : LinearEq IdS} {W : Set (X 4)} {k H M r t : ℝ}

def potential (a : Coeff IdS) (y : Ten ℝ) : Ten ℝ :=
  fun i => ∑ j, a.low none i j * y j

theorem potential_sub (a b : Coeff IdS) (y : Ten ℝ) :
    potential (a - b) y = potential a y - potential b y := by
  funext i
  rw [Pi.sub_apply]
  simp [potential, Coeff.low, sub_mul, Finset.sum_sub_distrib]

theorem potential_le (a : Coeff IdS) (y : Ten ℝ) :
    ‖potential a y‖ ≤ Fintype.card IdS * ‖a‖ * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [mul_assoc]
  refine (norm_sum_le_of_le _ (n := fun _ => ‖a‖ * ‖y‖) (fun j _ => ?_)).trans (by simp)
  rw [norm_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
    ((norm_le_pi_norm _ _).trans (norm_snd_le a)))

theorem potential_eq (a b : LinearEq IdS) (v : TenF) (x) :
    residual (replacePot a b) v x - residual a v x =
      potential (a x - b x) (v x) := by
  rw [potential_sub, residual, residual, replacePot_acc]
  simp only [smul_eq_mul]
  abel

theorem Opening.same (h : Opening r t W p) (e : EqOn q.wp p.wp (closure W)) :
    Opening r t W q :=
  ⟨h.window, fun x hx => by simp only [e hx]; exact h.escapes x hx⟩

theorem budget_compact (hw : IsCompact W) (hp : ContinuousOn p W)
    (hr : Energy.Regular p.wp W) :
    ∃ N, Budget p W N := by
  refine (ordinary_budget (Ev.all hp) (Ev.all hr) ?_ ?_).imp fun _ h => Ev.const_iff.mp h
  · intro x hx
    obtain ⟨z, hz, hc⟩ := exists_cv_mem hw hx
    exact ⟨_, hc.post (hr.smooth _ hz).continuousAt, hr.good z hz⟩
  · intro x hx
    obtain ⟨z, hz, hc⟩ := exists_cv_mem hw hx
    have h : Cv (p x) (p z) :=
      (hp z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc hx)
    exact ⟨h.dom, (hc.post (first_reg (n := 0) (hr.smooth _ hz)).continuousAt).dom⟩

private theorem wp_jets (h : Budget q univ M) (he : M ≤ H) (x : X 4) :
    Train.Jets 1 q.wp x H := by
  refine ⟨h.reg.smooth _ trivial, ?_⟩
  rintro (_|⟨i, _|⟨j, w⟩⟩) hw
  · exact (h.cost.coeff _ trivial).trans he
  · exact (h.cost.deriv _ trivial i).trans he
  · simp at hw

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous clipping off a closed region T. If, on the region
of interest (T or S), any above-threshold excess occurs in the
interior of T, the result agrees with the original throughout that
region. All relative to W. -/
private theorem clip_off {Y : Type} [TopologicalSpace Y]
    {S T W : Set Y} {d : Y → E} (hk : 0 < k)
    (hd : ContinuousOn d W) (ht : IsClosed T)
    (hex : ∀ x ∈ W ∩ (S ∪ T), k < ‖d x‖ → x ∈ interior T) :
    ∃ e, ContinuousOn e W ∧ EqOn e d (W ∩ (S ∪ T)) ∧ ∀ x ∉ T, ‖e x‖ ≤ 2 * k := by
  classical
  obtain ⟨f, hf, -⟩ := Energy.Wrap.clamp_zero (E := E) (mul_pos zero_lt_two hk)
  have eq {x} (hx : x ∈ W ∩ (S ∪ T)) (hn : x ∉ interior T) : f (d x) = d x := by
    apply hf.eq
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact le_of_not_gt fun h => hn (hex x hx h)
  refine ⟨T.piecewise d (f ∘ d), ?_, ?_, ?_⟩
  · exact ContinuousOn.piecewise
      (fun _ hx => (eq ⟨hx.1, .inr (ht.frontier_subset hx.2)⟩ hx.2.2).symm)
      (hd.mono inter_subset_left) ((hf.smooth.continuous.comp_continuousOn hd).mono inter_subset_left)
  · intro x hx
    by_cases hy : x ∈ T
    · exact piecewise_eq_of_mem _ _ _ hy
    · exact (piecewise_eq_of_notMem _ _ _ hy).trans
        (eq hx (fun h => hy (interior_subset h)))
  · intro x hx; rw [piecewise_eq_of_notMem _ _ _ hx]; exact (hf.small _).le

end

open Train Focus

section
variable {c : Source.Config}

/-- Local packet hypotheses of Frame, including compatibility with
the ambient operator q. -/
structure ReadyPacket (j : Job c) (k H : ℝ) (p : Play c) (q : LinearEq IdS)
    (r t : ℝ) (W : Set (X 4)) (h : Packet) : Prop where
  models : h.Models k H j.base.pull p.pull p.ice (closure W)
  begins : h.begins k r (closure W)
  hi : t < h.hi 0
  radius : h.image ⊆ Cyl.tube 1
  opt : ∀ x ∈ room r t 2 ∩ h.image, ‖h.opt x - q.wp x‖ ≤ H / k

/-- A family of packets to use with this window, support, and ambient
operator. Besides readiness and disjointness: on the union of support
and packets (all within window closure), require

* the ambient operator is the actual operator with potential replaced;
* all triggers are interior to packets. -/
structure Load (j : Job c) (k H : ℝ) (p : Play c) (q : LinearEq IdS)
    (r t : ℝ) (W S : Set (X 4)) (ps : Set Packet) : Prop where
  finite : ps.Finite
  disjoint : PairwiseDisjoint ps (fun h => h.image)
  packets : ∀ h ∈ ps, ReadyPacket j k H p q r t W h
  safe : ∀ x ∈ closure W, (x ∈ S ∨ ∃ h ∈ ps, x ∈ h.image) →
    let a := Pinned.eqn p
    let b := Pinned.eqn j.base
    q x = replacePot a b x ∧
    (amber k (a x) (b x) → ∃ h ∈ ps, x ∈ interior h.image)

abbrev Loaded (j : Job c) (k H : ℝ) (p : Play c) (q : LinearEq IdS)
    (r t : ℝ) (W S : Set (X 4)) :=
  ∃ ps, Load j k H p q r t W S ps

variable {j : Job c} {g : Play c} {S : Set (X 4)}

local notation "A" => Pinned.eqn g
local notation "B" => Pinned.eqn j.base

private theorem Load.frame {ps : Finset Packet}
    (hl : Load j k H g q r t W S ps)
    (hu : ∀ x ∈ closure W, Understory k H j.base.pull g.pull j.base.ice g.ice x)
    (hq : Port q M) (hM : M ≤ H) (ht : r < t) (ho : Opening r t W q)
    (hw : closure W ⊆ Cyl.tube 1) :
    Frame k H r t (closure W) j.base.pull g.pull j.base.ice g.ice ps q.wp where
  duration := ht
  compact := ho.window.bounded.isCompact_closure
  area := subset_inter (closure_minimal ho.window.sub
      (isClosed_Icc.preimage (continuous_apply 0))) hw
  ref x hx := (hu x hx).ref
  settings := ⟨fun x hx => (hu x hx).settings.1.continuousWithinAt,
    fun x hx => (hu x hx).settings.2.continuousWithinAt⟩
  small x hx := (hu x hx).small
  reg x hx := (hu x hx).reg
  safe x hx := (hu x hx).safe
  models h hm := (hl.packets h hm).models
  times h hm := ⟨(hl.packets h hm).begins, (hl.packets h hm).hi⟩
  radius h hm := (hl.packets h hm).radius
  disjoint := hl.disjoint
  ambient x _ := wp_jets hq.ambient hM x
  opt h hm := (hl.packets h hm).opt

/-- Clip the operator discrepancy off packets, then use the result to
adjust the potential term in q. In a packing with q this gives us an
operator agreeing with the actual one on S (and on packets), in
window closure. Needed because an ambient model may fail away from
the region of interest (e.g. near nodes). -/
private theorem Load.pack {ps : Finset Packet} (hl : Load j k H g q r t W S ps)
    (hk : 0 < k)
    (hs : Fintype.card IdS * (2 * k ^ (-0.02 : ℝ)) ≤ k ^ (-(1/100 : ℝ)))
    (ha : ContinuousOn A (closure W))
    (hb : ContinuousOn B (closure W))
    (hq : Port q M) (ho : Opening r t W q)
    (hf : Frame k H r t (closure W) j.base.pull g.pull j.base.ice g.ice ps q.wp) :
    ∃ p, EqOn A p (closure W ∩ S) ∧
      Packing k H M r t W p q j.base.pull g.pull j.base.ice g.ice ps := by
  -- Clip the coefficient discrepancy off packet images.
  let T := {x | ∃ h ∈ ps, x ∈ h.image}
  have hc : IsClosed T := by
    rw [show T = ⋃ h ∈ ps, h.image by ext; simp [T]]
    refine hl.finite.isClosed_biUnion fun h hm => ?_
    have hp := (hl.packets h hm).models.optical.param
    exact (isCompact_Icc.image_of_continuousOn (fun x hx =>
      (hp x hx).smooth.continuousAt.continuousWithinAt)).isClosed
  let ε := k ^ (-0.02 : ℝ)
  have hex : ∀ x ∈ closure W ∩ (S ∪ T), ε < ‖(B - A) x‖ → x ∈ interior T := by
    intro x hx ha
    rw [Pi.sub_apply, norm_sub_rev] at ha
    obtain ⟨h, hm, hx⟩ := (hl.safe x hx.1 hx.2).2 ha
    exact interior_mono (show h.image ⊆ T from fun _ hy => ⟨h, hm, hy⟩) hx
  obtain ⟨e, hec, he, heb⟩ := clip_off (Real.rpow_pos_of_pos hk _) (hb.sub ha) hc hex
  -- Put back just this much of the potential.
  let p := replacePot q (q - e)
  have hpc : ContinuousOn p (closure W) := by
    have hqc := hq.ambient.cts.mono (subset_univ (closure W))
    exact replaceMap.continuous.comp_continuousOn (hqc.prodMk (hqc.sub hec))
  have hp {x} (hx : x ∈ closure W) (ht : x ∈ S ∨ x ∈ T) : p x = A x := by
    unfold p
    rw [replacePot, Pi.sub_apply, he ⟨hx, ht⟩, (hl.safe x hx ht).1, replacePot]
    refine Prod.ext rfl (funext fun i => ?_)
    cases i with
    | some _ => rfl
    | none => exact sub_sub_cancel _ _
  refine ⟨p, fun _ hx => (hp hx.1 (.inl hx.2)).symm, {
    toPort := hq
    finite := budget_compact hf.compact hpc
      ⟨fun _ _ => hq.ambient.reg.smooth _ trivial, fun _ _ => hq.ambient.reg.good _ trivial⟩
    opening := ho.same (fun _ _ => rfl)
    frame := hf
    family := fun _ hx h hm hy => hp hx (.inr ⟨h, hm, hy⟩)
    family_cts := ha
    residual_model := fun x hx _ hv => (Frozen.linF_eq_acc _ (hf.safe x hx).temporal hv).symm
    diff := ?_
    away := ?_ }⟩
  · intro v h hm x hx
    rw [potential_eq, Pi.sub_apply, sub_sub_cancel, he ⟨hx.1, .inr ⟨h, hm, hx.2⟩⟩,
      Pi.sub_apply, potential_sub]
    rfl
  · intro v x _ hn
    rw [potential_eq, Pi.sub_apply, sub_sub_cancel]
    refine (potential_le ..).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hs) (norm_nonneg _))
    exact heb x fun ⟨h, hm, hy⟩ => hn h hm hy

end

theorem Loaded.open_short {c : Source.Config} {j : Job c} {g : Play c}
    (hl : Loaded j k H g q r t W univ)
    (ho : Opening r t W (Pinned.eqn g)) :
    Opening r t W q := by
  obtain ⟨_, hl⟩ := hl
  refine ho.same fun x hx => ?_
  exact (congrArg Prod.fst (hl.safe x hx (.inl trivial)).1).trans rfl

/-! ## Two tests -/

variable {c : Source.Config}

/-- Local test: assemble packets at infinitesimal scale for the
short estimate. `z` is not a vertex. -/
def PatchTest (j : Job c) (k H : ℋ ℝ) (p : ℋ (Play c)) (z : X 4) : Prop :=
  ∃ (q : ℋ (LinearEq IdS)) (M : ℝ), Ev (Port q M) ∧
    ∀ (r t : ℋ ℝ) (W : ℋ (Set (X 4))),
      Cv r (z 0) → Cv t (z 0) →
      Ev (closure W ⊆ j.base.slab (Icc r t)) →
      (∀ x : ℋ (X 4), Ev (x ∈ closure W) → Cv x z) →
      Ev (Loaded j k H p q r t W univ)

/-- For long slabs, assembly using a single ambient and tail supported trials. -/
def LongTest (j : Job c) (k H : ℋ ℝ) (p : ℋ (Play c)) : Prop :=
  ∃ (q : ℋ (LinearEq IdS)) (M : ℝ), Ev (Port q M) ∧
    Ev (∀ x ∈ frontier j.D.wedge, Barrier j.D.wedge (q.wp x).metric x) ∧
    ∀ w : ℋ ℝ, Cv w 0 → ∀ r t : ℋ ℝ,
      Ev (Loaded j k H p q r t
        (spaceTime j.base.slice (Icc r t)) (tailSet j.D w t))

end Robust

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)}
local notation "A" => Pinned.eqn p
local notation "D" => j.D.wedge
local notation "k" => K.val

variable (h : Presented v K p)
include h

theorem pin_compact {x : ℋ (X 4)} (hx : Ev (x ∈ D)) :
    ∃ q, Cv ((A).wp x) q ∧ q.Good := by
  obtain ⟨_, hg, ht⟩ := h.fleet hx
  change ∃ q, Cv (wp (p.pull x)) q ∧ q.Good
  exact ⟨_, hg.post (wp_cAt ht).continuousAt, wp_good ht⟩

theorem pin_charge : Charged K j.base.toStage A := by
  have s := h.pin_seed
  refine (moderate_budget (K := K) (s.ready.mono fun h => h.reg.continuousOn)
    ?_ (fun _ => h.pin_compact) ?_).imp ?_
  · exact s.ready.mono fun h => ⟨fun _ hx => CAt.lower (h.reg _ hx).fst (by norm_num), h.good⟩
  · intro x hx
    have hf := s.moderate x hx
    exact ⟨hf.bound [] (by simp), modt_of_all fun _ hg =>
      first_dom ((hf.sym hg).fst.lower (by norm_num))⟩
  · rintro M ⟨hm, hb⟩
    refine ⟨hm, ?_⟩
    evt [hb, s.ready] with hb hr
    exact ⟨hb, s.valid, hr.barrier⟩

variable {τ : ℝ} (ht : 0 < τ) (hm : Ev (Train.CanMend K.val (K.val ^ τ)))
include ht hm
local notation "H" => k ^ τ

theorem parcel {r t : ℋ ℝ} {W S : ℋ (Set (X 4))} {q : ℋ (LinearEq IdS)} {M : ℝ}
    (hq : Ev (Port q M)) (hr : Ev (r < t)) (ho : Ev (Opening r t W q))
    (hw : Ev (closure W ⊆ D))
    (hl : Ev (Loaded j k H p q r t W S)) :
    Parcel K A r t W S := by
  have hh (R : ℝ) : Ev (R ≤ H) := by dominance only [ht]
  have hk : Ev (0 < k) := by dominance only
  have hs : Ev (Fintype.card IdS * (2 * k ^ (-0.02 : ℝ)) ≤ k ^ (-(1/100 : ℝ))) := by dominance only
  have hu : Ev (∀ x ∈ D, Understory k H j.base.pull p.pull j.base.ice p.ice x) :=
    Ev.forall_imp.mpr fun _ hx => h.understory hx ht
  refine ⟨M, _, hh, hm, ?_⟩
  evt [hq, hr, ho, hw, hl, hk, hs, hu, hh M, h.pin_shaped]
    with hq hr ho hw hl hk hs hu hh ha
  obtain ⟨ps, hl⟩ := hl
  lift ps to Finset Train.Packet using hl.finite
  have hf := hl.frame (fun x hx => hu x (hw hx)) hq hh hr ho (fun _ hx => h.inside (hw hx))
  obtain ⟨_, he⟩ := hl.pack hk hs (ha.reg.continuousOn.mono hw)
    (h.base_pin_shaped.reg.continuousOn.mono hw) hq ho hf
  exact ⟨_, _, _, _, _, _, _, he⟩

/-- Stabilization criterion: it suffices to find suitable packets
at infinitesimal widths. -/
theorem route (hl : LongTest j k H p)
    (hs : ∀ z ∈ D, z ∉ j.nodes → PatchTest j k H p z) :
    Route j K A where
  charged := h.pin_charge
  periodic := h.pin_period.mono fun h => h.2
  compact _ hx := (h.pin_compact hx).imp fun _ => And.symm
  long := by
    obtain ⟨q, _, hq, hb, hl⟩ := hl
    obtain ⟨w, hw, hl⟩ := Spillover.right (r := 0)
      (p := fun w => ∀ r t, Loaded j k H p q r t
        (spaceTime j.base.slice (Icc r t)) (tailSet j.D w t))
      (fun w hw _ => Ev.forall_iff.mpr fun r => Ev.forall_iff.mpr (hl w hw r))
    have hv := h.pin_seed.valid
    exact ⟨w, hw, fun r t hr => h.parcel ht hm hq hr
      (hb.mono fun hb => ⟨space_window hv, space_escapes hv hb⟩)
      (Ev.all fun hx => (space_closed hv hx).1)
      (hl.mono fun hl => hl r t)⟩
  patch z hz hn := by
    obtain ⟨q, _, hq, hs⟩ := hs z hz hn
    obtain ⟨d, hd, hl⟩ := Spillover.right (r := 0)
      (p := fun d => ∀ r ∈ Metric.closedBall (z 0) d, ∀ t ∈ Metric.closedBall (z 0) d,
        ∀ W, closure W ⊆ j.base.slab (Icc r t) → closure W ⊆ Metric.closedBall z d →
          Loaded j k H p q r t W univ)
      (fun _ hd _ => Ev.forall_imp.mpr fun r hr => Ev.forall_imp.mpr fun t ht =>
        Ev.forall_imp.mpr fun W hw => Ev.imp_iff.mpr fun hb =>
          hs r t W (tiny_ball hd hr) (tiny_ball hd ht) hw
            (fun _ hx => tiny_ball hd ((hb.and hx).mono fun h => h.1 h.2)))
    refine ⟨d, hd, fun r t hr W ho hw => ?_⟩
    have hl : Ev (Loaded j k H p q r t W univ) := by
      evt [hl, hr, ho, hw]
      rw [Real.closedBall_eq_Icc] at hl
      exact hl r ⟨hr.1.le, (hr.2.1.trans hr.2.2).le⟩ t ⟨(hr.1.trans hr.2.1).le, hr.2.2.le⟩ W
        (fun _ hx => ⟨(hw hx).1, closure_minimal ho.window.sub
          (isClosed_Icc.preimage (continuous_apply 0)) hx⟩)
        (fun _ hx => (hw hx).2)
    exact h.parcel ht hm hq (hr.mono fun h => h.2.1)
      ((hl.and ho).mono fun h => h.1.open_short h.2)
      (hw.mono fun h _ hx => (h hx).1) hl

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
