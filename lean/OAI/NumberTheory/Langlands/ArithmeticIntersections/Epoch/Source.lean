module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Placement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
public import OAI.NumberTheory.Langlands.GaugeRescale
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.HeightULBasic

/-!
# Stage assembly: slots and gauges

From a single epoch with uniform costs for translated profiles, introduce
multiple epochs via indiscernible placements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet Filter
open scoped Topology ENNReal

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Single-epoch input to stage assembly, apart from horizon windows. -/
structure Source (S : Space) where
  slot : Pack → Profile G → S.pred Mat.one
  gauge : S.Gauge
  good : Pack → ℝ → Cell G → Prop
  slot_sup (p : Pack) (f g) : slot p (f ⊔ g) = slot p f ⊔ slot p g
  slot_len (p : Pack) (f) : p.size * S.len (slot p f) = min p.size f.mass
  slot_smul (g : Sym) (p : Pack) (f) : slot (g • p) f = g • slot p f
  fine (p a) : Cell.Fine (good p a)
  cheap (p : Pack) (f : Profile G) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ y,
      dist (slot p (f.right (pureTime t))) y ≤ ε ∧
      (gauge.rescale (Real.exp (-t))) y ≤ ENNReal.ofReal C
  fee (p : Pack) (c : Cell G) (hc : good p 1 c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t : ℝ, ∃ y,
      slot p ((c.strip a).right (pureTime t)) ≤ y ∧
      p.size * S.len y ≤ (c.strip a).mass + a * ε ∧
      (gauge.rescale (Real.exp (-t))) y ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

namespace Source

variable {G} {S V : Space} (A : Source G S)
  (U : Space.UL orderFrame (fun _ => S) V)

/-- Slots for placed epochs. -/
def slots (p : Pack) (f : MP G ℝ) : V.pred Mat.one :=
  U.cls (fun u => A.slot p (merge (clock u) f))

/-- Gauge at a placement j before ultraproduct. -/
def rebase (j : ℝ) (u : Place) : S.Gauge :=
  A.gauge.rescale (Real.exp (-clock u j))

/-- Gauges for placed epochs. -/
def gauges (j : ℝ) : V.Gauge := U.gauge (A.rebase j)

theorem mds : UnitMDS V (A.slots U) where
  sup p f g := by
    rw [slots, slots, slots, ← U.cls_sup]
    exact U.cls_congr ((merge_sup f g).mono fun u h => by rw [h, A.slot_sup])
  len p f := by
    refine tendsto_nhds_unique ((U.tendsto_len _).const_mul p.size) ?_
    simp only [A.slot_len, mass_merge]
    exact tendsto_const_nhds

theorem slots_smul (g : Sym) (p : Pack) (f) :
    A.slots U (g • p) f = g • A.slots U p f := by
  simp only [slots, A.slot_smul, U.cls_smul]

theorem slots_single (p : Pack) (j : ℝ) (f) :
    A.slots U p (.single j f) =
      U.cls (fun u => A.slot p (f.right (pureTime (clock u j)))) := by
  simp [slots, merge_single]

theorem slots_zero (p : Pack) (f) :
    A.slots U p (.single 0 f) = U.diag (A.slot p f) := by
  have : (pureTime 0 : TimeGroup G) = 1 := rfl
  simp [slots_single, this]
  rfl

private theorem gauge_ext {h k : S.Gauge}
    (e : ∀ {a} (p : S.pred a), h p = k p) : h = k := by
  cases h; cases k
  congr
  ext; apply e

theorem rebase_zero : A.rebase 0 = fun _ => A.gauge := by
  funext u
  exact gauge_ext (by simp [rebase])

theorem gauges_zero {a} (x : S.pred a) :
    A.gauges U 0 (U.diag x) = A.gauge x := by
  rw [gauges, A.rebase_zero, U.gauge_diag]

theorem slots_fee (p : Pack) (c : Cell G) (hc : A.good p 1 c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ℝ, ∃ y,
      A.slots U p (.single j (c.strip a)) ≤ y ∧
      p.size * V.len y ≤ (c.strip a).mass + a * ε ∧
      A.gauges U j y ≤ ENNReal.ofReal ((c.strip a).moment + a * ε) := by
  filter_upwards [A.fee p c hc ε hε] with a ha j
  choose x hx hr hf using fun u => ha (clock u j)
  rw [slots_single]
  exact ⟨U.cls x, U.cls_le (.of_forall hx),
    le_of_tendsto' ((U.tendsto_len x).const_mul p.size) hr,
    (U.gauge_ul (A.rebase j)).le_of_le x tendsto_const_nhds (.of_forall hf)⟩

theorem slots_active (p : Pack) (f : Profile G) (j : ℝ) :
    A.slots U p (.single j f) ∈ closure {y | A.gauges U j y < ∞} := by
  rw [Metric.mem_closure_iff, slots_single]
  intro ε hε
  obtain ⟨C, h⟩ := A.cheap p f _ (half_pos hε)
  choose x hd hf using fun u => h (clock u j)
  refine ⟨U.cls x, lt_of_le_of_lt
    ((U.gauge_ul (A.rebase j)).le_of_le x tendsto_const_nhds (.of_forall hf))
    ENNReal.ofReal_lt_top, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  simp only [RankPP.dist_eq] at hd ⊢
  exact le_of_tendsto' (U.tendsto_dist _ x) hd

theorem gauges_zero_of_lt {i j : ℝ} (h : i < j) {a} (y : V.pred a)
    (hy : A.gauges U i y < ∞) :
    A.gauges U j y = 0 := by
  have th : Tendsto (fun u => ENNReal.ofReal (Real.exp (-(clock u j - clock u i))))
      orderFrame.f (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (clock_gap h))
  obtain ⟨x, rfl, hx⟩ := (U.gauge_ul (A.rebase i)).recover y
  have ht := ENNReal.Tendsto.mul th (.inr hy.ne) hx (.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht
  apply le_zero_iff.mp
  apply (U.gauge_ul (A.rebase j)).le x
  apply ht.congr
  intro u
  dsimp only [rebase]
  rw [Space.Gauge.rescale_val, Space.Gauge.rescale_val, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rw [show -(clock u j - clock u i) + - clock u i = - clock u j by ring]

theorem fresh (p : Pack) (f : Profile G) {i j : ℝ} (h : i < j) :
    A.gauges U j (A.slots U p (.single i f)) = 0 := by
  apply le_zero_iff.mp
  exact ((A.gauges U j).lsc _ |>.isClosed_preimage 0).closure_subset_iff.mpr
    (fun x hx => (A.gauges_zero_of_lt U h x hx).le) (A.slots_active U p f i)

end Source

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
