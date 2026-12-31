module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Baffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Rack continuity and the stationary Baffle criterion

At a chamber reference the rack protects detuning measurements near
the bridges. Under a nearby, possibly detuned and nonperiodic change
of metric we have convergence of the boxes *and* of the ray segments
through these footprints. Apply this also to the pad margins for damping
(He2); the latter uses only simpler continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Code

variable {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack} {n : Node}

lemma Rack.sub (hn : n ∈ r.nodes) : (r.slot n).keep ⊆ r.keep :=
  fun _ hx => mem_iUnion₂.mpr ⟨n, hn, hx⟩

lemma Rack.finite_paths : (r.paths g).Finite :=
  r.nodes.finite_toSet.image _

lemma center_small {c : Hb.Cell} (hc : c.Valid P g) :
    ‖(0 : Hb.BP)‖ ≤ c.win.outer :=
  (norm_zero.trans_lt (hc.chart.pos.trans hc.chart.larger)).le

namespace WarmLaws
variable (h : WarmLaws θ P κ src g r)
include h

lemma pos : 0 < P := one_pos.trans_le h.zephyr.one

lemma regular (z) (hz : z ∈ r.keep) : Regular g z :=
  h.zephyr.reg z (interior_subset (h.keep hz))

lemma runs (hn : n ∈ r.nodes) : Through g (interior r.keep) 0 (r.bridge g n) P := by
  have hv := (h.pinned _ hn).valid
  have hc := (h.setting _ hn).protects (h.pass _ hn) _ (hv.chart.ray (center_small hv)).1
  exact through_normed.mpr (hc.mono (interior_mono (Rack.sub hn)))

lemma path {y} (hy : y ∈ r.paths g) {t} (ht : t ∈ Icc 0 P) :
    tx t (y t) ∈ interior r.keep ∧ rad (y t) < 0.120 ∧ ContinuousAt y t := by
  obtain ⟨n,hn,rfl⟩ := hy
  have ht' : t ∈ uIcc 0 P := by rwa [uIcc_of_le h.pos.le]
  refine ⟨(h.runs hn).mem t ht', ?_, ((h.runs hn).lives.sub ht').deriv.continuousAt.fst⟩
  obtain ⟨e,he⟩ := h.enclosure
  have hx := he.dag.inside n (by rw [he.nodes]; exact hn) t
  rw [Geometry.Sheet.gap, RadGraph.gap_tx, sub_neg] at hx
  exact hx.trans ((he.band _ _).2.trans (by norm_num))

lemma continuousOn {y} (hy : y ∈ r.paths g) :
    ContinuousOn y (Icc 0 P) :=
  fun _ ht => (h.path hy ht).2.2.continuousWithinAt

end WarmLaws

structure Nearby (θ : Turf) (P κ : ℝ) (src : Phase) (g : Met) (r : Rack)
    {ι : Type} (l : Filter ι) (gi : ι → Met) : Prop where
  laws : WarmLaws θ P κ src g r
  tends (z) : z ∈ r.keep → TendsCAt 200000 l gi g z
  reg (z) : z ∈ r.keep → ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2

open Ultra in
lemma Weather.nearby [Climate] [ClimateAPI] {k : Hy ℝ} {g' : Hy Met}
    (h : Weather θ P κ src g r k g') : Nearby θ P κ src g r uf (@g') :=
  ⟨h.warm.laws,h.tends,h.regular⟩

variable {ι : Type} {l : Filter ι} {gi : ι → Met}

namespace Nearby

variable (h : Nearby θ P κ src g r l gi)
include h

lemma cells (hn : n ∈ r.nodes) :
    (∀ᶠ i in l, (r.slot n).pass (gi i)) ∧
      Hb.TendsBox 100000 l (fun i => r.cell (gi i) n) (r.cell g n) := by
  obtain ⟨-, hp, hc⟩ := (h.laws.setting _ hn).plot (m := 100000) (by decide) (h.laws.pass _ hn)
    (fun z hz =>
      have hz' := Rack.sub hn hz
      plotAt_dummy ((h.tends z hz').of_le (by decide)) (h.laws.regular z hz') (h.reg z hz') (0 : ℝ))
  exact ⟨(tendsto_id.prodMk tendsto_const_nhds).eventually hp, hc.boxAt⟩

lemma bridge [Hb.CellAPI] (hn : n ∈ r.nodes) :
    Tendsto (fun i => r.bridge (gi i) n) l (𝓝 (r.bridge g n)) :=
  let hv := (h.laws.pinned _ hn).valid
  (((h.cells hn).2.convergence hv).dir (center_small hv)).tendsto_apply tendsto_const_nhds

lemma lite : Lite l gi g (interior r.keep) := by
  have ht : TendsCOn 1 l gi g (interior r.keep) :=
    fun z hz => (h.tends z (interior_subset hz)).of_le (by decide)
  exact lite_of_tends ⟨isOpen_interior,
    fun z hz => h.laws.regular z (interior_subset hz),
    fun z hz => h.reg z (interior_subset hz),
    ht.of_le (by decide)⟩ ht

lemma symbol_near {z} (hz : z ∈ r.keep) :
    Tendsto (fun y => symbol (gi y.1 y.2)) (l ×ˢ 𝓝 z) (𝓝 (symbol (g z))) :=
  (symbol_cd (n := 0) (h.laws.regular z hz).sliced).continuousAt.tendsto.comp (h.tends z hz).tendsto

lemma baffled [Hb.CellAPI] {d : He.Damp} (hb : r.Baffled θ P g d) (hs : r.Shrouded P d) :
    ∀ᶠ i in l, r.Baffled θ P (gi i) d := by
  obtain ⟨ε,hε,hd⟩ := hb.shift
  have ha : ∀ᶠ i in l, ∀ z ∈ r.keep, dist (symbol (gi i z)) (symbol (g z)) < ε := by
    apply h.laws.compact.eventually_all
    intro z hz
    have hr := h.laws.regular z hz
    have ct := ((symbol_cd (n := 2) hr.sliced).comp z hr.cd).continuousAt
    exact ((h.symbol_near hz).dist (ct.tendsto.comp tendsto_snd)).eventually
      (eventually_lt_nhds (by simpa))
  have hw : ∀ᶠ i in l, ∀ n ∈ r.nodes, ∀ t ∈ Icc 0 P,
      dist (ray (gi i) 0 (r.bridge (gi i) n) t).1 (ray g 0 (r.bridge g n) t).1 < ε := by
    refine r.nodes.finite_toSet.eventually_all.mpr fun n hn => isCompact_Icc.eventually_all ?_
    intro t ht
    have hc := (h.laws.runs hn).sub (show t ∈ _ by rwa [uIcc_of_le h.laws.pos.le])
    have hti := (h.lite.reindex tendsto_fst).tendsto_ray hc tendsto_const_nhds
      ((h.bridge hn).comp tendsto_fst) tendsto_snd
    exact (hti.fst_nhds.dist (hc.lives.deriv.continuousAt.fst.tendsto.comp tendsto_snd)).eventually
      (eventually_lt_nhds (by simpa))
  filter_upwards [ha,hw] with i ha hw
  apply hd
  · exact fun t ht x hx hp hq =>
      ha _ (interior_subset (hs t ht (subset_closure hp) x (subset_closure hq) hx))
  · rintro _ ⟨n,hn,rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, hw n hn⟩

end Nearby

open He

lemma disc_pos {A : Mat 4 4} (ha : WJ.GoodA A) (ξ : V 3) (hx : ξ ≠ 0) :
    0 < Damp.disc A ξ := by
  let u := tx (n := 3) 1 0
  let v := tx 0 ξ
  have hu : bil A u u = -1 := by
    simp [bil, u, dotProduct, Fin.sum_univ_succ (n := 3), Matrix.mulVec, ha.2]
  have hv : bil A v v = ξ ⬝ᵥ ((A.submatrix Fin.succ Fin.succ) *ᵥ ξ) := by
    rw [bil, dotProduct, Fin.sum_univ_succ]
    simp [Matrix.mulVec, v, dotProduct, Fin.sum_univ_succ (n := 3)]
  have hw : bil A u v = Damp.shift A ⬝ᵥ ξ := by
    simp [bil, u, v, dotProduct, Fin.sum_univ_succ (n := 3), Matrix.mulVec, Damp.shift]
  rw [Damp.disc, ← hv, ← hw, ← neg_lt_iff_pos_add, ← neg_one_mul, ← hu]
  refine ha.1.cauchy_lt (by rw [hu]; simp) ?_
  rintro ⟨r,e⟩
  exact hx (by simpa [v,u,sp_smul] using congrArg sp e)

lemma WarmLaws.design (h : WarmLaws θ P κ src g r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Damp, d.Simple P ∧ r.Shrouded P d ∧ r.Baffled θ P g d ∧
      (∀ t ∈ Icc 0 P, t ∈ tsupport d.pulse → |t - P/2| < ε) ∧
      (∀ x ∈ tsupport d.pad, ‖x‖ ≤ 1/2 → ∃ y ∈ r.paths g, dist x (y (P/2)) < ε) := by
  let m := P/2
  have hm : m ∈ Icc 0 P := ⟨(half_pos h.pos).le, (half_lt_self h.pos).le⟩
  have room : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ y ∈ r.paths g, ∀ (t : ℝ) (x : V 3),
      |t-m| < δ → dist x (y m) < δ → tx t x ∈ interior r.keep ∧ rad x < 0.120 := by
    refine Rack.finite_paths.eventually_all.mpr fun y hy => ?_
    obtain ⟨he,hx,-⟩ := h.path hy hm
    have ev : ∀ᶠ z in 𝓝 (m, y m),
        tx z.1 z.2 ∈ interior r.keep ∧ rad z.2 < 0.120 :=
      ((continuous_fst.tx continuous_snd).continuousAt.eventually
        (isOpen_interior.eventually_mem he)).and
        ((continuous_rad.comp continuous_snd).continuousAt.eventually (eventually_lt_nhds hx))
    obtain ⟨a,ha,hf⟩ := Metric.eventually_nhds_iff.mp ev
    filter_upwards [eventually_lt_nhds ha] with δ hδ t x ht hx
    exact @hf (t,x) (by rw [Prod.dist_eq, Real.dist_eq]; exact (max_lt ht hx).trans hδ)
  obtain ⟨δ,hd,hde,hf⟩ :=
    (Filter.Eventually.and (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin)
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hε).and room))).exists
  let a t x := symbol (g (tx t x))
  have hr (y) (hy : y ∈ r.paths g) := h.regular _ (interior_subset (h.path hy hm).1)
  have hc y (hy : y ∈ r.paths g) : ContinuousAt (Function.uncurry a) (m, y m) :=
    ((symbol_cd (hr y hy).sliced).comp _ (hr y hy).cd).continuousAt.comp
      (x := (m, y m)) (f := fun z : ℝ × V 3 => tx z.1 z.2)
      (continuous_fst.tx continuous_snd).continuousAt
  obtain ⟨d,hs,hg,ht,hx,hmargin⟩ := Damp.design h.pos Rack.finite_paths
    (fun _ => h.continuousOn)
    (fun _ hy => (norm_le_rad _).trans_lt ((h.path hy hm).2.1.trans (by norm_num)))
    hc (fun y hy => disc_pos (symbol_good (hr y hy).sliced)) (3 * θ.Λ) hd
  refine ⟨d, hs, ?_, ⟨hg, ?_, hmargin⟩,
    fun _ ht₀ ht' => (ht _ ht₀ ht').trans hde, ?_⟩
  · intro t ht₀ ht' x hp hb
    obtain ⟨y,hy,he⟩ := hx x hb hp
    exact (hf _ hy _ _ (ht _ ht₀ ht') he).1
  · intro x hb hp
    obtain ⟨y,hy,he⟩ := hx x hb hp
    exact (hf _ hy m _ (by simpa) he).2
  · intro x hp hb
    obtain ⟨y,hy,he⟩ := hx x hb hp
    exact ⟨_, hy, he.trans hde⟩

theorem baffleAPI [Climate] [ClimateAPI] [Hb.CellAPI] : BaffleAPI where
  design hw := hw.laws.design
  persists hb hs hw _ _ _ ht hr := Nearby.baffled ⟨hw.laws,ht,hr⟩ hb hs

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gear.baffleAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
