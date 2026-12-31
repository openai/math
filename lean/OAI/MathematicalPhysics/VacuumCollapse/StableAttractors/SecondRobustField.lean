module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Costs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustIce
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.SecondRobustCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus

/-!
# Metric and coefficient estimates, including at vertices

The K output passes the `Contrast` criterion (with reference potential).
First the metric version, including for a negligibly changed play:
away and Carve cases use the global estimates; at nodes in the
stabilization case we use `core_bound`. Then we consider coefficients.
See Ice for chart jets and settings: power-close to the reference, with many
derivatives. We feed in the metric estimates to get regularity
with moderate growth. Finally the contrast calculation: in particular,
multiplying first-order coefficients in BOTH coordinate conventions by
the spine weight gives power-close results. Use that the first-order
parts are linear in the metric jet and certain settings (and chart
correction) so we can scale inputs and work with bounded, close data.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance Source.Config

open scoped Accelerate
open Filter Topology Set Wave ER Aug

/-! ## First-jet contrast for metrics -/

namespace Robust

variable {K : Scale}

private theorem pw_df {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 4 → E)} {x : ℋ (X 4)}
    {a : ℝ} (ha : a < 0) (h : K.g.Sym 1 (f - g) x 1 (K.val ^ a))
    (hg : Ev (DifferentiableAt ℝ g x)) :
    Pw K (fderiv ℝ f x - fderiv ℝ g x) := by
  refine Pw.congr (Pw.of_dom (by dominance only [ha]) (h.drift.d1_one le_rfl)) ?_
  evt [h.uc 1 le_rfl, hg] with h hg
  exact fderiv_sub (by simpa using! h.diff1.add hg) hg

theorem FieldContrast.unpack {D : ℋ (Set (X 4))} {v} {f : ℋ TenF} {b : TenF}
    (h : FieldContrast K D v f b) :
    FieldContrast K D v (tensor f) (tensor b) where
  power s x hx hs := Pw.map (h.power s x hx hs) unpackCLM
  node s := by
    obtain ⟨z, hz, hd⟩ := h.node s
    refine ⟨z, hz, fun x hx hs => ?_⟩
    refine (Pw.map (hd x hx hs) (ContinuousLinearMap.compL ℝ _ _ _ unpackCLM)).congr ?_
    evt []
    apply (gradEq _).injective
    funext i
    change _ = wrad K.val z x • (pd i (tensor f) x - pd i (tensor b) x)
    rw [pd_tensor, pd_tensor]
    rfl

end Robust

namespace Focus

open Robust
variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p q : ℋ (Play c)}

namespace Presented
variable (h : Presented v K p)
include h

theorem nodes_core : j.nodes ⊆ interior v.cores := by
  have hp := h.guard.toSound
  have hw : 0 ≤ 32 * j.w := by have := hp.pos; positivity
  exact ((Job.vertices_mono hw).trans hp.vertices_boxes).trans
    (subset_closure.trans (hp.boxes_cores h.deck (by linarith [hp.half_pos])))

theorem nodes_inside : j.nodes ⊆ interior j.D.wedge := by
  intro x hx
  have hc := h.guard.toSound.cores_subset h.deck (interior_subset (h.nodes_core hx))
  exact interior_mono (show j.arena ⊆ j.D.wedge from inter_subset_left) hc.1

theorem nodes_closed : IsClosed j.nodes :=
  h.guard.toSound.vertices_closed h.deck (by have := h.guard.pos; positivity)

theorem away_cv {x : ℋ (X 4)} {x₀} (hx : Cv x x₀) (hn : x₀ ∉ j.nodes) :
    Job.Away j.nodes x :=
  .cv h.nodes_closed hx hn

theorem core_small (ho : j.order = 1) : v.cores ⊆ Cyl.tube 0.01 := by
  obtain ⟨R, hR⟩ := h.central ho
  exact fun _ hx => le_trans (hR.local_core hx) hR.lobby.small.le

theorem phi_core (ho : j.order = 1) {p' : Play c} {k} (hc : p'.Charts k)
    {x} (hx : x ∈ v.cores) : p'.phi x = x := by
  have hb : Cyl.rad x ≤ 0.01 := h.core_small ho hx
  apply hc.phi_far
  linarith [(abs_le.mp (Cyl.rad_sub_focus x)).1]

theorem phi_core_germ (ho : j.order = 1) {p' : Play c} {k} (hc : p'.Charts k)
    {x} (hx : x ∈ interior v.cores) : p'.phi =ᶠ[𝓝 x] id :=
  Eventually.mono (mem_interior_iff_mem_nhds.mp hx) fun _ => h.phi_core ho hc

theorem pull_core_germ (ho : j.order = 1) {p' : Play c} {k} (hc : p'.Charts k)
    {x} (hx : x ∈ interior v.cores) : p'.pull =ᶠ[𝓝 x] p'.g := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [Play.pull, pullTen_congr (h.phi_core_germ ho hc hy) rfl, pullTen_id]

theorem vertex_good (i : j.Id) : (j.beam i).a.GoodAt j.G (j.tv i) := by
  apply (h.guard.beam i).axis
  rw [Job.tv, sub_self, abs_zero]
  linarith [h.guard.pos]

omit h in
theorem node_echo {x} (hx : x ∈ j.nodes) :
    ∃ (i : j.Id) (m : ℤ), j.echo m x = j.vertex i := by
  obtain ⟨i, n, t, ht, ht'⟩ := hx
  have := sub_eq_zero.mp (abs_nonpos_iff.mp ht')
  subst t
  exact ⟨i, _, ht⟩

omit h in
theorem vertex_node (i : j.Id) : j.vertex i ∈ j.nodes :=
  Job.pos_vertices (by rw [sub_self, abs_zero])

end Presented

variable [c.Ready]

namespace Presented
open StableAttractors.Extensions
variable (h : Presented v K p)
include h

omit [c.Ready] in
/-- In the monad of a node, use the corresponding beam axis as the spine.
Pull back through the echo, so the estimate is at our own point. -/
theorem vertex_spine (ho : j.order = 1) {x₀} (hn : x₀ ∈ j.nodes) :
    ∃ z : ℋ (ℝ → X 3), Spine x₀ (-(j.G x₀).shift) z ∧
      ∀ x : ℋ (X 4), Cv x x₀ →
        Pw K (wrad K.val z x • (fderiv ℝ p.pull x - fderiv ℝ j.base.pull x)) := by
  obtain ⟨i, m, he⟩ := node_echo hn
  obtain ⟨_, _, hx, hs⟩ := h.lens ho i
  have ha := h.vertex_good i
  have ht : x₀ 0 + m*j.root.L = j.tv i := by rw [← j.echo_time, he]; rfl
  let z (t : ℝ) := (j.beam i).a.path (t + m*j.root.L)
  refine ⟨z, fixed_spine ?_ ?_ ?_, fun x hc => ?_⟩
  · refine CAt.chain ?_ (contDiffAt_id.add contDiffAt_const)
    rw [ht]; exact ha.path_reg.lower le_top
  · unfold z; rw [ht, ← j.echo_tail m x₀, he, Job.vertex, Axis.pos, X.tail_cons]
  · have hv := ha.path.self_of_nhds
    have hg : j.G ((j.beam i).a.pos (j.tv i)) = j.G x₀ :=
      congrArg unpack ((congrArg j.base.pull he.symm).trans (h.base_echo m x₀))
    rw [hg, ← ht] at hv
    exact hv.comp_add_const _
  · have hc' : Cv (j.echo m x) (j.vertex i) :=
      he ▸ hc.post (j.echo_reg m x₀).continuousAt
    have hb := (hs.core_bound hx ha hc').2
    refine (quarter hb).congr ?_
    evt [h.echo_pull] with hp
    have df (f : TenF) (hf : ∀ y, f (j.echo m y) = f y) :
        fderiv ℝ f (j.echo m x) = fderiv ℝ f x :=
      Function.Periodic.fderiv_real hf x
    rw [df _ (hp m), df _ (h.base_echo m)]
    unfold wrad
    rw [j.echo_tail, j.echo_time]

theorem base_diff {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    Ev (DifferentiableAt ℝ j.base.pull x) :=
  ((h.ref_pull hx).uc 1 (by budget c [])).mono fun hh => hh.diff le_rfl

end Presented

namespace Companion
open scoped Price
variable (h : Companion v K p q)
include h

theorem pull_diff {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    Ev (DifferentiableAt ℝ q.pull x) := by
  evt [h.reg_pull, hx] with hr hx
  exact (hr _ hx).diff (by budget c [])

/-- Transfer the spine through a negligible correction. -/
theorem vertex_spine (ho : j.order = 1) {x₀} (hn : x₀ ∈ j.nodes) :
    ∃ z : ℋ (ℝ → X 3), Spine x₀ (-(j.G x₀).shift) z ∧
      ∀ x : ℋ (X 4), Ev (x ∈ j.D.wedge) → Cv x x₀ →
        Pw K (wrad K.val z x • (fderiv ℝ q.pull x - fderiv ℝ j.base.pull x)) := by
  obtain ⟨z, hz, hp⟩ := h.toPresented.vertex_spine ho hn
  refine ⟨z, hz, fun x hx hc => ?_⟩
  have hq := pw_df (by norm_num)
    (h.pull_tiny hx (show 1 < watch c by budget c []) (-1))
    (h.toPresented.refl.pull_diff hx)
  have hw : K.Bd 0 (wrad K.val z x) := by dominance only [hz.bounded hc K]
  refine ((hq.smul hw).add (hp x hc)).congr ?_
  evt []; rw [← smul_add, sub_add_sub_cancel]

/-- Away (or in high-order Carve) both gradients gain a power. -/
theorem both_df {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge))
    (ha : j.order = 1 → Job.Away j.nodes x) :
    Pw K (fderiv ℝ q.pull x - fderiv ℝ j.base.pull x) ∧
    Pw K (fderiv ℝ q.g (q.phi x) - fderiv ℝ j.base.g (q.phi x)) := by
  obtain ⟨a, ha, hu, hv⟩ : ∃ a < 0, Duo j K q x 1 a := by
    have hw : 1 < watch c := by budget c []
    rcases h.order with ho | ho
    · exact ⟨_, by norm_num [Presented.charge, ho], h.away_duo hx (ha ho) hw⟩
    · exact ⟨_, by price only [ho], h.carve_duo hx ho hw⟩
  refine ⟨pw_df ha hu (h.base_diff hx), pw_df ha hv ?_⟩
  evt [hx, h.solves] with hx hs
  have hi := (hs.charts.phi_tube (by norm_num)).mpr (h.inside hx)
  exact (h.deck.good.inner _ hi).diff (by budget c [])

theorem pull_contrast : FieldContrast K j.D.wedge (fun x => -(j.G x).shift)
    q.pull j.base.pull where
  power _ _ hx _ := Presented.quarter (h.pull hx)
  node x₀ := by
    by_cases he : j.order = 1 ∧ x₀ ∈ j.nodes
    · exact h.vertex_spine he.1 he.2
    obtain ⟨z, hz⟩ := exists_spine x₀ (-(j.G x₀).shift)
    exact ⟨_, hz, fun x hx hc =>
      (h.both_df hx fun ho => h.away_cv hc fun hn => he ⟨ho, hn⟩).1.smul
        (by dominance only [hz.bounded hc K])⟩

omit [c.Ready] in
theorem unplace {x : ℋ (X 4)} (hx : Ev (x ∈ q.domain)) :
    Ev (q.psi x ∈ j.D.wedge) ∧ Ev (q.phi (q.psi x) = x) := by
  constructor
  · evt [h.fixed, h.solves, hx] with hf hs hx
    have := hs.charts.mem_domain.mp hx
    rw [hf.1] at this
    exact this
  exact h.solves.mono fun hs => hs.charts.phi_psi _

theorem psi_cv {x : ℋ (X 4)} {x₀} (hc : Cv x x₀) : Cv (q.psi x) (j.base.psi x₀) :=
  Pw.cv ((Pw.of_dom (fee K j) (h.sym_psi x).val) : Pw K (q.psi x - j.base.psi x))
    (hc.post (h.baseCharts.psi_reg _).continuousAt)

/-- Lab analogue of `pull_contrast`. At nodes which need a spine estimate,
the charts are just identity. -/
theorem lab_contrast : FieldContrast K q.domain (fun x => -(j.base.tensor x).shift)
    q.g j.base.g where
  power _ x hx _ := by
    obtain ⟨hx', he⟩ := h.unplace hx
    refine (Presented.quarter (h.g hx')).congr ?_
    evt [he] with e; rw [e]
  node x₀ := by
    by_cases hn : j.order = 1 ∧ j.base.psi x₀ ∈ j.nodes
    · obtain ⟨ho, hn⟩ := hn
      have hc := h.nodes_core hn
      have he := h.phi_core ho h.baseCharts (interior_subset hc)
      rw [h.baseCharts.phi_psi] at he
      rw [← he] at hn hc
      obtain ⟨z, hz, hp⟩ := h.vertex_spine ho hn
      have hg : j.G x₀ = j.base.tensor x₀ :=
        congrArg unpack (h.pull_core_germ ho h.baseCharts hc).self_of_nhds
      rw [hg] at hz
      refine ⟨_, hz, fun x _ hx => ?_⟩
      have hx' := hx.ev (mem_interior_iff_mem_nhds.mp (h.nodes_inside hn))
      refine (hp x hx' hx).congr ?_
      evt [hx.ev (isOpen_interior.mem_nhds hc), h.solves] with hc hs
      rw [(h.pull_core_germ ho hs.charts hc).fderiv_eq,
        (h.pull_core_germ ho h.baseCharts hc).fderiv_eq]
    · obtain ⟨z, hz⟩ := exists_spine x₀ (-(j.base.tensor x₀).shift)
      refine ⟨_, hz, fun x hx hc => Pw.smul ?_ (by dominance only [hz.bounded hc K])⟩
      obtain ⟨hx', he⟩ := h.unplace hx
      refine (h.both_df hx' fun ho => h.away_cv (h.psi_cv hc) fun hp => hn ⟨ho, hp⟩).2.congr ?_
      evt [he] with he; rw [he]

end Companion
end Focus

/-! ## Global moderate estimates and geometry -/

namespace Robust

theorem ice_period {c : Source.Config} {p : Play c}
    (hs : p.Valid) (hp : p.Settings) (h : p.Solves) :
    Cyl.Periodic p.ice.data p.L ∧ Cyl.Periodic (Pinned.eqn p) p.L := by
  obtain ⟨hi, he⟩ := Play.periodic_ice hs hp h
  exact ⟨hi, fun x => congrArg Inp.eCoeff (he x)⟩

variable {K : Scale} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mod_tail {g : ℋ (X 4 → E)} (h : Tail.CMod K m g) (x : ℋ (X 4)) :
    CMod K m g x := by
  obtain ⟨r, h, hr⟩ := h
  refine ⟨hr.mono (fun a => a.reg.contDiffAt), fun w hw => ?_⟩
  have hh : Ev (‖pds w g x‖ ≤ r) := hr.mono fun a => a.bound w hw x
  dominance only [hh, h]

end Robust

namespace Focus.Presented

open Robust

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} (h : Presented v K p)
include h

theorem pin_period :
    Ev (Cyl.Periodic p.ice.data j.root.L ∧ Cyl.Periodic (Pinned.eqn p) j.root.L) := by
  evt [h.stage, h.settings_ok, h.approx.fixed, h.approx.solves]
    with hs hp hf h
  have e : p.L = j.root.L := congrArg Stage.L hf.1
  rw [← e]
  exact ice_period hs hp h

theorem aligned_period :
    Ev (Cyl.Periodic p.alignedEqn j.root.L) := by
  evt [h.stage, h.settings_ok, h.approx.fixed, h.approx.solves]
    with hs hp hf h
  have e : p.L = j.root.L := congrArg Stage.L hf.1
  rw [← e]
  exact h.periodic.alignedEqn hs hp

local notation "m" => mid c

omit [c.Ready] h in
private theorem global_mod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Stage} (hs : s.Valid) {l} {f : ℋ (X 4 → E)} (hp : Ev (Cyl.Periodic f s.L))
    (hf : ∀ x : ℋ (X 4), ∀ z, Ev (x ∈ s.D) → Cv x z → CMod K l f x)
    {x : ℋ (X 4)} (hx : Ev (x ∈ s.D)) : CMod K l f x := by
  obtain ⟨n, z, _, hc⟩ := hs.echo_cv hx
  have hx' := hf _ z (hx.mono (fun hx =>
    (Function.Periodic.zsmul hs.periodic_D n x).mpr hx)) hc
  refine CMod.mk_sym fun _ hg => (hx'.sym hg).translate.congr ?_
  evt [hp] with hp
  exact Eventually.of_forall fun x => (Function.Periodic.zsmul hp n x).symm

private theorem g_cmod (x : ℋ (X 4)) : CMod K (m + 2) p.g x :=
  (mod_tail h.approx.metric x).lower (by budget c [])

theorem pin_mod {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    CMod K m (Pinned.eqn p) x :=
  global_mod h.polyBase.valid (h.pin_period.mono fun h => h.2)
    (fun _ _ hx hc => h.pin_cmod hx hc ((h.pull_mod_iff hc).mpr (h.g_cmod _))) hx

theorem aligned_mod {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    CMod K m p.alignedEqn x :=
  global_mod h.polyBase.valid h.aligned_period
    (fun _ _ hx hc => h.aligned_cmod hx hc (h.g_cmod _)) hx

theorem principal_eq :
    Ev (∀ x ∈ j.D.wedge, (Pinned.eqn p x).p = (p.alignedEqn x).p) := by
  evt [h.polyBase.stage, rechart h.polyBase] with he hp
  exact fun x hx => hp.wp_eq (he.symm ▸ hx)

theorem aligned_shaped : Ev (Shaped j.base.toStage m p.alignedEqn) := by
  have hr : Ev (COn m p.alignedEqn j.D.wedge) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => (h.aligned_mod hx).reg
  obtain ⟨δ, _, ho⟩ := h.polyBase.out
  evt [h.polyBase.stage, h.stage, h.approx.solves, h.polyBase.settings, hr, ho, h.aligned_period]
    with he hs hp hm hr ho hc
  refine ⟨hr, hc, fun _ hx => hp.alignedEqn_good hs hm (he.symm ▸ hx), ?_⟩
  rw [← he]
  exact fun _ hx => hp.barrier hs hm ⟨δ, ho.1, ho.2⟩ hx

theorem base_aligned_shaped : Shaped j.base.toStage 110 j.base.alignedEqn :=
  have hb := h.house
  ⟨(hb.solves.alignedEqn_reg hb.stage hb.settings).lower (by budget c []),
    hb.solves.periodic.alignedEqn hb.stage hb.settings,
    fun _ => hb.solves.alignedEqn_good hb.stage hb.settings,
    fun _ => hb.solves.barrier hb.stage hb.settings hb.out⟩

theorem pin_shaped : Ev (Shaped j.base.toStage m (Pinned.eqn p)) := by
  have hr : Ev (COn m (Pinned.eqn p) j.D.wedge) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => (h.pin_mod hx).reg
  evt [hr, h.pin_period, h.aligned_shaped, h.principal_eq] with hr hp ha he
  refine ⟨hr, hp.2, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he x hx]; exact ha.good x hx
  · rw [he x (h.polyBase.valid.closed.frontier_subset hx)]
    exact ha.barrier x hx

theorem base_principal {x} (hx : x ∈ j.D.wedge) :
    (Pinned.eqn j.base x).p = (j.base.alignedEqn x).p :=
  (rechart (PolyBase.of_const h.house K)).exists.choose_spec.wp_eq hx

theorem base_ice_reg {x} (hx : x ∈ j.D.wedge) : CAt ⊤ j.base.ice.data x :=
  (h.ice_pair cv_const (h.inside hx)).ref

theorem base_pin_shaped : Shaped j.base.toStage 110 (Pinned.eqn j.base) := by
  have hb := h.house
  refine ⟨fun x hx => ?_, (ice_period hb.stage hb.settings hb.solves).2,
    fun x hx => ?_, fun x hx => ?_⟩
  · exact Frozen.eWave_cAt
      ((h.base_pull_reg hx).lower (by budget c []))
      (h.base_temporal hx) ((h.base_ice_reg hx).lower le_top)
  · rw [h.base_principal hx]; exact h.base_aligned_shaped.good x hx
  · rw [h.base_principal (hb.stage.closed.frontier_subset hx)]
    exact h.base_aligned_shaped.barrier x hx

end Focus.Presented

/-! ## Wave contrast -/

namespace Robust

variable {K : Scale} {x : ℋ (X 4)} {z : X 4}

theorem Couple.relay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℋ (X 4 → E)} {b d} (h : Couple K d x z g b) :
    PwCv K (g x) (b x) (b z) :=
  ⟨h.cost.of_dom h.delta.val, h.point.post h.ref.continuousAt⟩

section
variable {ι : Type} [Fintype ι] {s : Stage} {a b : LinearEq ι} {k : ℕ}

theorem Shaped.lower (h : Shaped s k a) {l} (hl : l ≤ k) : Shaped s l a :=
  { h with reg := h.reg.lower (by exact_mod_cast hl) }

theorem eq_dp (hs : s.Valid) {k : ℕ∞} (hk : 1 ≤ k) {x} (hx : x ∈ s.D)
    (ha : CAt k a x) (hb : CAt k b x) (he : EqOn a.wp b.wp s.D) :
    fderiv ℝ a.wp x = fderiv ℝ b.wp x :=
  have h : DifferentiableAt ℝ a.wp x := (ha.diff hk).fst
  have g : DifferentiableAt ℝ b.wp x := (hb.diff hk).fst
  (hs.lip.uniqueDiffOn _ hx).eq h.hasFDerivAt.hasFDerivWithinAt
    (g.hasFDerivAt.hasFDerivWithinAt.congr he (he hx))

end

/-- Scale second derivatives in a chart transition along with first-order coefficients. -/
def scaledChange (c : Change) (w : ℝ) : Change := (c.1, w • c.2)

theorem scaled_tr (c : Change) (w : ℝ) (p : WP) :
    (scaledChange c w).tr p = w • c.tr p := by
  funext k
  simp only [scaledChange, Change.tr, Pi.smul_apply, Finset.smul_sum, mul_smul_comm]

theorem weighted_pull {ι : Type} [DecidableEq ι] (a : Coeff ι) (c : Change) (w : ℝ) :
    weightedFront w (a.pull c) = (weightedFront w a).pull (scaledChange c w) := by
  refine Prod.ext rfl (funext ?_)
  rintro (_ | k)
  · rfl
  · funext i j
    simp only [weightedFront, Coeff.pull, Coeff.p, Coeff.low, Option.elim, Pi.smul_apply,
      scaled_tr, smul_sub, Finset.smul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun z _ => ?_) ?_
    · exact mul_smul_comm .. |>.symm
    · split
      · rfl
      · rw [smul_zero]

/-- Apply the weighted-front estimate, allowing the reference to be evaluated at a
slightly different point. We compare the metrics and their gradients at the same
point; regularity of the reference lets us move it. -/
private theorem front_step {g : ℋ TenF} {b : TenF} {y : ℋ (X 4)}
    {s : ℋ Frozen} {t : Frozen} {u} {w : ℋ ℝ} {w₀}
    (hx : PwCv K x y z) (ht : Temporal (unpack (b z))) (hb : CAt 2 b z)
    (hg : Pw K (g x - b x))
    (hd : Pw K (w • (fderiv ℝ g x - fderiv ℝ b x)))
    (hu : PwCv K (s.a x) (t.a y) u)
    (hw : Cv w w₀) :
    ∃ a, PwCv K (weightedFront w (s.eWave g x)) (weightedFront w (t.eWave b y)) a := by
  have h := (hx.post (hb.lower (by decide))).step hg
  simp only [smul_sub] at hd
  have h' := ((hx.post (hb.fderiv_right (by norm_num))).smul hw).step hd
  have hp := h'.post (gradEq (Ten ℝ)).contDiff.contDiffAt
  simp only [map_smul, gradEq_fderiv] at hp
  exact weighted_pw h ht hp (hu.smul hw)

end Robust

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} (h : Presented v K p)
include h

variable {x : ℋ (X 4)} {z : X 4} {w : ℋ ℝ}

/-- The pulled gradient comparison controls the lab one even for arbitrary bounded weight. -/
theorem lab_df (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x z) (hw : ordinary.Dom w 1)
    (hd : Pw K (w • (fderiv ℝ p.pull x - fderiv ℝ j.base.pull x))) :
    Pw K (w • (fderiv ℝ p.g (p.phi x) - fderiv ℝ j.base.g (p.phi x))) := by
  by_cases e : j.order = 1 ∧ z ∈ j.nodes
  · refine hd.congr ?_
    evt [h.approx.solves, hc.ev (isOpen_interior.mem_nhds (h.nodes_core e.2))]
      with hs hx
    rw [h.phi_core e.1 hs.charts (interior_subset hx),
      (h.pull_core_germ e.1 hs.charts hx).fderiv_eq,
      (h.pull_core_germ e.1 h.baseCharts hx).fderiv_eq]
  · have hp := (h.refl.both_df hx (fun ho => h.away_cv hc fun hn => e ⟨ho, hn⟩)).2
    exact hp.smul (by dominance only [hw])

omit [c.Ready] h in
/-- Intermediate criterion. Identify principal parts; verify just *pointwise*
comparison for the weighted front, given comparison of the pulled metric gradient
with the same bounded weight. -/
structure PreSeed (j : Job c) (K : Scale) (p : ℋ (Play c))
    (L : LinearEq IdS) (a : ℋ (LinearEq IdS)) : Prop where
  ref : Shaped j.base.toStage 110 L
  ready : Ev (Shaped j.base.toStage (mid c) a)
  moderate {x : ℋ (X 4)} : Ev (x ∈ j.D.wedge) → CMod K (mid c) a x
  wp0 : EqOn (Pinned.eqn j.base).wp L.wp j.D.wedge
  wp : Ev (EqOn (Pinned.eqn p).wp a.wp j.D.wedge)
  front {x : ℋ (X 4)} {z} {w : ℋ ℝ} :
    Ev (x ∈ j.D.wedge) → Cv x z → ordinary.Dom w 1 →
    Pw K (w • (fderiv ℝ p.pull x - fderiv ℝ j.base.pull x)) →
    Pw K (weightedFront w (a x) - weightedFront w (L x))

private theorem pin_check : PreSeed j K p (Pinned.eqn j.base) (Pinned.eqn p) where
  ref := h.base_pin_shaped
  ready := h.pin_shaped
  moderate := h.pin_mod
  wp0 _ _ := rfl
  wp := Ev.all (fun _ => rfl)
  front {x z _} hx hc hw hd := by
    have hz := h.wedge_cv hx hc
    have hu : PwCv K (p.ice.a x) (j.base.ice.a x) (j.base.ice.a z) :=
      (h.ice_pair hc (h.inside hz)).relay.post (f := ER.Data.a)
        (CAt.pi_iff.mpr fun i => contDiffAt_apply ℝ ℝ (IdD.a i) _)
    obtain ⟨_, hw⟩ := hw.exists_cv
    obtain ⟨_, hf⟩ := front_step (.refl hc) (h.base_temporal hz)
      ((h.base_pull_reg hz).lower (by budget c [])) (quarter (h.refl.pull hx)) hd hu hw
    exact hf.small

private theorem aligned_check : PreSeed j K p j.base.alignedEqn p.alignedEqn where
  ref := h.base_aligned_shaped
  ready := h.aligned_shaped
  moderate := h.aligned_mod
  wp0 _ := h.base_principal
  wp := h.principal_eq.mono fun he x => he x
  front {x z _} hx hc hw hd := by
    have hz := h.wedge_cv hx hc
    have hb : j.base.phi z ∈ Cyl.tube 1 :=
      (h.baseCharts.phi_tube (by norm_num)).mpr (h.inside hz)
    have hg := (h.deck.good.inner _ hb).lower (show 2 ≤ _ by budget c [])
    have ht := (rechart (PolyBase.of_const h.house K)).exists.choose_spec.labTime hz
    have hu : PwCv K (p.frozen.a (p.phi x)) (j.base.frozen.a (j.base.phi x))
        (j.base.frozen.a (j.base.phi z)) :=
      (h.ice_input hc (h.inside hz)).relay.post contDiffAt_fst
    obtain ⟨_, hw₀⟩ := hw.exists_cv
    obtain ⟨_, hf⟩ := front_step (h.phi_pair hc).relay ht hg (quarter (h.refl.g hx))
      (h.lab_df hx hc hw hd) hu hw₀
    have he := ((h.chart_pair hc).relay.prod (.refl hw₀)).post
      (f := fun a => scaledChange a.1 a.2)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.smul contDiffAt_fst.snd))
    simp only [Play.alignedEqn, LinearEq.align, weighted_pull]
    exact ((hf.prod he).post (Coeff.cAt_pull contDiffAt_fst contDiffAt_snd)).small

namespace PreSeed

variable {L : LinearEq IdS} {a : ℋ (LinearEq IdS)} (g : PreSeed j K p L a)
include g

/-- Principal coefficient gradients controlled by pulled metric gradient. -/
theorem dp (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x z) (hw : ordinary.Dom w 1)
    (hd : Pw K (w • (fderiv ℝ p.pull x - fderiv ℝ j.base.pull x))) :
    Pw K (w • (fderiv ℝ a.wp x - fderiv ℝ L.wp x)) := by
  have hz := h.wedge_cv hx hc
  have hb := h.base_pull_reg hz
  obtain ⟨w₀, hw₀⟩ := hw.exists_cv
  have hb₂ := hb.lower (show 2 ≤ _ by budget c [])
  have hb' := hc.post (hb₂.fderiv_right (m := 1) (by norm_num)).continuousAt
  simp only [smul_sub] at hd
  have hpin := hd.post_df (quarter (h.refl.pull hx)) (h.refl.pull_diff hx)
    (h.base_diff hx) (hc.post hb.continuousAt) (hw₀.smul hb')
    ((wp_cAt (h.base_temporal hz)).lower le_top)
  change Pw K (w • (fderiv ℝ (Pinned.eqn p).wp x - fderiv ℝ (Pinned.eqn j.base).wp x)) at hpin
  refine hpin.congr ?_
  evt [hx, h.pin_shaped, g.ready, g.wp] with hx hp ha he
  rw [eq_dp h.polyBase.valid (by budget c []) hx (hp.reg _ hx) (ha.reg _ hx) he,
    eq_dp h.polyBase.valid (by decide) hx (h.base_pin_shaped.reg _ hx) (g.ref.reg _ hx) g.wp0]

theorem contrast : Contrast K j.D.wedge (replacePot a L) L where
  wp z x hx hc := by
    obtain ⟨f, hf, hd⟩ := h.refl.pull_contrast.node z
    exact (g.front hx hc (hf.bounded hc K) (hd x hx hc)).fst
  node z := by
    by_cases hz : z ∈ j.D.wedge
    · obtain ⟨f, hf, hd⟩ := h.refl.pull_contrast.node z
      refine ⟨f, ?_, fun x hx hc => ?_⟩
      · change Spine z (-(L.wp z).d) f
        rw [← g.wp0 hz]
        exact hf
      · have hw := hf.bounded hc K
        have he := hd x hx hc
        exact (g.dp h hx hc hw he).prodMk (low_of_front (g.front hx hc hw he))
    · obtain ⟨f, hf⟩ := exists_spine z (-(L z).p.d)
      exact ⟨f, hf, fun _ hx hc => False.elim (hz (h.wedge_cv hx hc))⟩

theorem tame (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x z)
    (ha : j.order = 1 → z ∉ j.nodes) :
    Robust.Tame K L a x := by
  have hw : ordinary.Dom (1 : ℋ ℝ) 1 := by dominance
  have hd : Pw K ((1:ℝ) • (fderiv ℝ p.pull x - fderiv ℝ j.base.pull x)) := by
    simp only [one_smul]
    exact (h.refl.both_df hx fun ho => h.away_cv hc (ha ho)).1
  have hf := g.front hx hc hw hd
  have hl := low_of_front hf
  have hp := g.dp h hx hc hw hd
  simp only [one_smul] at hl hp
  exact (hf.fst.prodMk hl).prodMk hp

theorem seed : Seed K j.base.toStage L a where
  valid := h.polyBase.valid
  ref := g.ref
  ready := g.ready.mono fun hp => hp.lower (by budget c [])
  moderate _ hx := (g.moderate hx).lower (by budget c [])
  contrast := g.contrast h
  boundary _ hz _ hx hc := g.tame h hx hc (fun _ hn => hz.2 (h.nodes_inside hn))

end PreSeed

theorem pin_tame (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x z)
    (ha : j.order = 1 → z ∉ j.nodes) :
    Robust.Tame K (Pinned.eqn j.base) (Pinned.eqn p) x :=
  h.pin_check.tame h hx hc ha

/-- Pre-extension criterion in aligned tensor components. -/
theorem pin_seed : Seed K j.base.toStage (Pinned.eqn j.base) (Pinned.eqn p) :=
  h.pin_check.seed h

/-- Pre-extension criterion in lab tensor components. -/
theorem aligned_seed : Seed K j.base.toStage j.base.alignedEqn p.alignedEqn :=
  h.aligned_check.seed h

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
