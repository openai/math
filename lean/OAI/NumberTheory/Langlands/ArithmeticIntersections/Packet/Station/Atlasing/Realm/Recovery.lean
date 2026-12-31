module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Smooth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic

/-!
# No drop in reblocked gauges after stabilization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Realm

open Layout
open scoped Pointwise ENNReal

variable (R : Realm) {X Y Z : Word} {a b : Mat}

variable (h : R.S.Gauge)

def toll (t : ℝ≥0∞) (p : (R.sys X).pred a) : ℝ≥0∞ :=
  (R.desk X).height (Smooth.height h t) p

theorem toll_cost (t : ℝ≥0∞) (p : (R.sys X).pred a) :
    ENNReal.ofReal (R.L.size X) * R.toll h t p = Smooth.height h t (R.view p) :=
  (R.view_cost ..).symm

/-- Arbitrary precision near any raw predicate, with finite penalty. -/
theorem high (p : (R.sys X).pred a) {v : ℝ≥0∞} (hv : v < R.height h X p) :
    ∃ t : ℝ≥0∞, t ≠ ∞ ∧ v < R.toll h t p := by
  have e {x y} : ENNReal.ofReal (R.L.size X) * x < ENNReal.ofReal (R.L.size X) * y ↔ x < y := by
    rw [← not_le, ENNReal.mul_le_mul_iff_right (R.L.factor_ne_zero X) ENNReal.ofReal_ne_top,
      not_le]
  obtain ⟨t, ht, hf⟩ := Smooth.high h (R.view p) (v := ENNReal.ofReal (R.L.size X) * v)
    (by rw [R.view_cost]; exact e.mpr hv)
  exact ⟨t, ht, e.mp (by rwa [toll_cost])⟩

/-- Arbitrage impossible within one word. -/
theorem toll_le (t : ℝ≥0∞) (p q : (R.sys X).pred a) :
    R.toll h t p ≤ R.height h X q + t * edist p q := by
  apply R.L.cancel X
  rw [toll_cost]
  refine (Smooth.le h t (R.view p) (R.view q)).trans_eq ?_
  rw [R.view_cost, edist_dist, Booth.dist_view, edist_dist,
    ENNReal.ofReal_mul (R.L.pos X).le, mul_add, mul_left_comm t]
  rfl

theorem toll_cyl (f : X.Ar Y) (p : (R.sys X).pred a) (t : ℝ≥0∞) :
    R.toll h t (R.cyl f p) = R.toll h t p :=
  (R.passage f).cost (h := Smooth.height h t) (Smooth.smul h t _) p

theorem uniform (p : (R.sys X).pred a) {c : ℝ≥0∞} (hc : c < R.height h X p) :
    ∃ ε > 0, ∀ {Y} (f : X.Ar Y) (q : (R.sys Y).pred a),
      dist (R.cyl f p) q < ε → c < R.height h Y q := by
  obtain ⟨t, ht, hb⟩ := R.high h p hc
  obtain ⟨r, hr, d, hd, H⟩ := Corner.cheap hb ht
  obtain ⟨δ, hδ, hδd⟩ := exists_between hd
  refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' (hδd.trans_le le_top).ne, ?_⟩
  intro Y f q hq
  have he : edist (R.cyl f p) q < d := by
    rw [edist_dist]
    exact (ENNReal.ofReal_le_of_le_toReal hq.le).trans_lt hδd
  by_contra! hy
  exact (H _ _ he (hy.trans_lt hr)).not_ge (by rw [← R.toll_cyl h f]; exact R.toll_le ..)

theorem exact_cost (T : R.kit.Stabilization) (e : X.Placement)
    (p : (R.kit.sys X).pred a) :
    T.gauge (R.height h) (T.put e p) = R.height h X p := by
  refine le_antisymm (T.upper ..) (T.lower _ _ _ _ fun c hc => ?_)
  obtain ⟨ε, hε, u⟩ := R.uniform h p hc
  exact ⟨ε, hε, fun {_} f q d => (u f q d).le⟩

theorem lsc (X) : (R.height h X).Lsc := by
  intro a p c hc
  obtain ⟨ε, hε, u⟩ := R.uniform h p hc
  refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun q d => u X.refl q ?_⟩
  rw [cyl_refl, dist_comm]
  exact d

theorem dist_view (p q : (R.sys X).pred a) :
    dist (R.view p) (R.view q) = R.L.size X * dist p q :=
  (R.desk X).dist_view ..

theorem complete (X) (a) : CompleteSpace ((R.sys X).pred a) := by
  let f := fun p : (R.sys X).pred a => R.view p
  have hi : IsUniformInducing f := by
    have hp := R.L.pos X
    refine Metric.isUniformInducing_iff.mpr ⟨Metric.uniformContinuous_iff.mpr ?_, ?_⟩
    · exact fun ε he => ⟨ε / R.L.size X, div_pos he hp, fun _ _ h =>
        (R.dist_view ..).trans_lt ((lt_div_iff₀' hp).mp h)⟩
    · exact fun ε he => ⟨R.L.size X * ε, mul_pos hp he, fun h =>
        (mul_lt_mul_iff_right₀ hp).mp ((R.dist_view ..).symm.trans_lt h)⟩
  have e : range f = {p | Supports (range (R.axis X)) p} := by
    ext
    constructor
    · rintro ⟨_, rfl⟩; exact R.supp _
    · exact fun h => (R.desk X).onto h
  exact hi.completeSpace (e.symm ▸ (R.S.isClosed_supports _).isComplete)

end Realm
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
