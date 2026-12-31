module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReader
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixedDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadBody

-- internal

/-!
# Repeated channels: the Reader API

Construction of reader estimates from fixed lists.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

open Set Filter Topology

/-- Refinement of `ReadParam` (same properties, now for the finer `scan`). -/
public structure ScanParam (t P d : ℝ) (W : Set (X 4))
    (L : (X 4 → ι → ℝ) → X 4 → F) : Prop where
  cAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {u : E → X 4 → ι → ℝ} {p : E} {x : X 4} :
    (∀ y ∈ scan t P d W x, CAt k (Function.uncurry u) (p, y)) →
    CAt k (fun z : E × X 4 => L (u z.1) z.2) (p, x)
  pds {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    {u : E → X 4 → ι → ℝ} {p : E} {x : X 4} :
    ∀ w : List I, (∀ y ∈ scan t P d W x, CAt w.length (Function.uncurry u) (p, y)) →
    ∀ᶠ z : E × X 4 in 𝓝 (p, x),
      pds w (fun q => L (u q) z.2) z.1 = L (fun y => pds w (fun q => u q y) z.1) z.2
  germ {E : Type} [TopologicalSpace E] {u v : E → X 4 → ι → ℝ} {p : E} {x : X 4} :
    (∀ y ∈ scan t P d W x, Function.uncurry u =ᶠ[𝓝 (p, y)] Function.uncurry v) →
    ∀ᶠ z : E × X 4 in 𝓝 (p, x), L (u z.1) z.2 = L (v z.1) z.2

-- For a uniform API assume nonnegative delay also in these first
-- two lemmas (the proofs would work without it).

public theorem RepeatOn.scanParam {V W d t P} {cs : List (Channel ι F)}
    (h : RepeatOn ⊤ V d t P cs) (_hd : 0 ≤ d) (hV : repeatSet P V ⊆ W) :
    ScanParam t P d W (responseRep t P cs) := /-impl-/
  ⟨h.cat_scan hV, h.pds_scan hV, h.germ_scan hV⟩

public theorem RepeatOn.germ_congr_scan {V W d t P} {cs : List (Channel ι F)}
    (h : RepeatOn ⊤ V d t P cs) (_hd : 0 ≤ d) (hV : repeatSet P V ⊆ W)
    {u v : X 4 → ι → ℝ} {x : X 4} (he : EqOn u v (scan t P d W x)) :
    responseRep t P cs u =ᶠ[𝓝 x] responseRep t P cs v := /-impl-/
  h.congr_scan_aux hV he

public theorem RepeatOn.readParam {V W d t P} {cs : List (Channel ι F)}
    (h : RepeatOn ⊤ V d t P cs) (hd : 0 ≤ d) (hV : repeatSet P V ⊆ W) :
    ReadParam P W (responseRep t P cs) := /-impl-/
  h.param_impl hV hd

/-- A fixed channel list produces a reader. -/
public theorem RepeatOn.reader {V W d t P} {cs : List (Channel ι F)} (K : Scale)
    (h : RepeatOn ⊤ V d t P cs) (hd : 0 < d) (hV : repeatSet P V ⊆ W)
    (hc : ∀ c ∈ cs, HasCompactSupport c.act) :
    Reader K P W (responseRep t P cs) := /-impl-/ by
  have g : Gentle K cs := .of_fixed ⟨cs, .all rfl⟩ (.all h.toChannelsOn) (.all hc)
  exact g.reader (.all h) (.all fun hx => hV hx) hd

public theorem Settings.Channels.compact_aux {s : Settings} {k V d}
    (h : s.Channels k V d) (hs : s.scale = []) :
    ∀ c ∈ s.auxCh, HasCompactSupport c.act := by
  rw [auxCh_def, hs, List.map_nil, List.append_nil]
  intro c he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  exact (h.gauge c hc).actCompact.of_isClosed_subset (isClosed_tsupport _) (gaugeAct_ts _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
