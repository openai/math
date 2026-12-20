module
public import OAI.NumberTheory.BSD.Prob.Penalty.OK
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Finite cap suprema

API for recovering horizontal degree through cap costs. The functions
`CapFinite` and `capSup` refer to supremum of `capCost`, not its negative.
Thus `CapFinite` is the finite-degree condition for one scalar reading,
and there `capSup` is the nonnegative cost, i.e. minus degree.

Note: pressure variable of `capCost` and `PressureOK` uses width convention.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Topology Set OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

namespace OAI.NumberTheory.BSD.C10

variable {L : Type*}

/-- Finiteness of cap costs at a target. -/
def CapFinite (r : L → ℝ) (W : ℝ → Penalty L → ℝ) (x : L) : Prop :=
  ∃ c : ℝ, ∀ u, 0 ≤ u → capCost r W x u u ≤ c

/-- Supremum of diagonal cap costs (meaningful when finite). -/
def capSup (r : L → ℝ) (W : ℝ → Penalty L → ℝ) (x : L) : ℝ :=
  sSup (range fun u : ℝ≥0 => capCost r W x u u)

namespace CapFinite

variable {r : L → ℝ} {W : ℝ → Penalty L → ℝ} {x y : L}

theorem bdd (hx : CapFinite r W x) :
    BddAbove (range fun u : ℝ≥0 => capCost r W x u u) := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, fun _ ⟨u, e⟩ => e ▸ hc u u.2⟩

theorem le (hx : CapFinite r W x) {u : ℝ} (hu : 0 ≤ u) :
    capCost r W x u u ≤ capSup r W x :=
  le_csSup hx.bdd ⟨⟨u, hu⟩, rfl⟩

end CapFinite

variable {r : L → ℝ} {W : ℝ → Penalty L → ℝ} {x : L}

theorem capSup_le {c : ℝ} (h : ∀ u, 0 ≤ u → capCost r W x u u ≤ c) :
    capSup r W x ≤ c :=
  csSup_le (range_nonempty _) (fun _ ⟨u, e⟩ => e ▸ h u u.2)

theorem exists_lt_of_lt_capSup {c : ℝ} (h : c < capSup r W x) :
    ∃ u, 0 ≤ u ∧ c < capCost r W x u u := by
  obtain ⟨-, ⟨u, rfl⟩, hu⟩ := exists_lt_of_lt_csSup (range_nonempty _) h
  exact ⟨u, u.2, hu⟩

namespace CapFinite

variable [Min L] [Max L] [Bot L] [Top L]

theorem le_capSup (hx : CapFinite r W x) (hw : PressureOK r W) {t s : ℝ}
    (h : 0 ≤ t + s) :
    capCost r W x t s ≤ capSup r W x :=
  let u := max 0 (max t s)
  (hw.capCost_mono x h
    (show t ≤ u from le_max_of_le_right (le_max_left ..))
    (show s ≤ u from le_max_of_le_right (le_max_right ..))).trans
    (hx.le (le_max_left ..))

theorem nonneg (hx : CapFinite r W x) (hw : PressureOK r W) :
    0 ≤ capSup r W x :=
  (hw.capCost_nonneg _ le_rfl le_rfl).trans (hx.le le_rfl)

theorem tendsto_of (hx : CapFinite r W x) (hw : PressureOK r W)
    {ι : Type*} {l : Filter ι} {t s : ι → ℝ}
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => capCost r W x (t i) (s i)) l (𝓝 (capSup r W x)) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨u, hu, huc⟩ := exists_lt_of_lt_capSup hc
    filter_upwards [ht.eventually (eventually_ge_atTop u), hs.eventually (eventually_ge_atTop u)]
      with i hi hi'
    exact huc.trans_le (hw.capCost_mono x (add_nonneg hu hu) hi hi')
  · intro c hc
    filter_upwards [ht.eventually (eventually_ge_atTop 0), hs.eventually (eventually_ge_atTop 0)]
      with i hi hi'
    exact (hx.le_capSup hw (add_nonneg hi hi')).trans_lt hc

theorem tendsto (hx : CapFinite r W x) (hw : PressureOK r W) :
    Tendsto (fun u => capCost r W x u u) atTop (𝓝 (capSup r W x)) :=
  hx.tendsto_of hw tendsto_id tendsto_id

theorem of_tendsto (hw : PressureOK r W) {c : ℝ}
    (h : Tendsto (fun u => capCost r W x u u) atTop (𝓝 c)) :
    CapFinite r W x :=
  ⟨c, fun u hu => ge_of_tendsto h ((eventually_ge_atTop u).mono fun _ ha =>
    hw.capCost_mono x (add_nonneg hu hu) ha ha)⟩

theorem bot (hw : PressureOK r W) : CapFinite r W ⊥ :=
  ⟨0, fun _ h => (hw.capCost_bot h h).le⟩

theorem top (hw : PressureOK r W) : CapFinite r W ⊤ :=
  ⟨0, fun _ h => (hw.capCost_top h h).le⟩

variable {y : L}

theorem inf (hx : CapFinite r W x) (hw : PressureOK r W) (hy : CapFinite r W y) :
    CapFinite r W (x ⊓ y) :=
  ⟨_, fun u hu => (le_add_of_nonneg_right (hw.capCost_nonneg _ hu hu)).trans
    ((hw.capCost_submod x y u u).trans (add_le_add (hx.le hu) (hy.le hu)))⟩

theorem sup (hx : CapFinite r W x) (hw : PressureOK r W) (hy : CapFinite r W y) :
    CapFinite r W (x ⊔ y) :=
  ⟨_, fun u hu => (le_add_of_nonneg_left (hw.capCost_nonneg _ hu hu)).trans
    ((hw.capCost_submod x y u u).trans (add_le_add (hx.le hu) (hy.le hu)))⟩

theorem submod (hx : CapFinite r W x) (hw : PressureOK r W) (hy : CapFinite r W y) :
    capSup r W (x ⊓ y) + capSup r W (x ⊔ y) ≤ capSup r W x + capSup r W y :=
  le_of_tendsto_of_tendsto'
    (((hx.inf hw hy).tendsto hw).add ((hx.sup hw hy).tendsto hw))
    ((hx.tendsto hw).add (hy.tendsto hw))
    (fun u => hw.capCost_submod x y u u)

end CapFinite

section
variable [Min L] [Max L] [Bot L] [Top L]

theorem capSup_eq_of_tendsto (hw : PressureOK r W) {c : ℝ}
    (h : Tendsto (fun u => capCost r W x u u) atTop (𝓝 c)) :
    capSup r W x = c :=
  tendsto_nhds_unique ((CapFinite.of_tendsto hw h).tendsto hw) h

theorem capSup_bot (hw : PressureOK r W) : capSup r W ⊥ = 0 :=
  le_antisymm (capSup_le fun _ h => (hw.capCost_bot h h).le)
    ((CapFinite.bot hw).nonneg hw)

theorem capSup_top (hw : PressureOK r W) : capSup r W ⊤ = 0 :=
  le_antisymm (capSup_le fun _ h => (hw.capCost_top h h).le)
    ((CapFinite.top hw).nonneg hw)

end

theorem lowerSemicontinuousOn_capSup {α : Type*} [TopologicalSpace α] {s : Set α}
    {r : α → L → ℝ} {W : α → ℝ → Penalty L → ℝ} {x : α → L}
    (hf : ∀ a ∈ s, CapFinite (r a) (W a) (x a))
    (hc : ∀ u, 0 ≤ u → ContinuousOn (fun a => capCost (r a) (W a) (x a) u u) s) :
    LowerSemicontinuousOn (fun a => capSup (r a) (W a) (x a)) s := by
  intro a ha c h
  obtain ⟨u, hu, huc⟩ := exists_lt_of_lt_capSup h
  filter_upwards [self_mem_nhdsWithin, (hc u hu a ha).eventually (lt_mem_nhds huc)]
    with b hb hbc
  exact hbc.trans_le ((hf b hb).le hu)

variable [RankLat L]

theorem lipschitz_capCost (hw : PressureOK len W) {u : ℝ} (hu : 0 ≤ u) :
    LipschitzWith ⟨u, hu⟩ (fun z => capCost len W z u u) :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    rw [Real.dist_eq, dist_eq_d1]
    unfold d1 gap
    rw [inf_comm z' z]
    exact hw.capCost_abs_sub_le _ _ hu

theorem continuous_capCost (hw : PressureOK len W) {u : ℝ} (hu : 0 ≤ u) :
    Continuous (fun z => capCost len W z u u) :=
  (lipschitz_capCost hw hu).continuous

end OAI.NumberTheory.BSD.C10
