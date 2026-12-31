module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Vertical Taylor gain

The strip between barriers carries tail estimates. Its vertical width
is small like angular radius. We exploit this in comparing two regular
parts: with agreement (away from axis) below the lower barrier,
we gain powers of vertical distance to it. Thus we can retain positive
powers of radius on changing witness. Useful for both WSmooth and Split estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Wedge Set Filter

namespace Wedge.Drum.Sound

variable {D : Drum} (h : D.Sound)
include h

/-- Interior of a dipped domain can meet the strip only beyond the dip depth. -/
public theorem strip_dipped {p : X 4} (d : ℝ → ℝ)
    (hp : p ∈ interior (D.below (fun t => D.graph step (d t)))) (hd : 0 < d (p 0))
    (hm : p ∈ D.strip) : d (p 0) < D.ρ p := /-impl-/ by
  have hr := h.cove_rel (h.cove_mono (by linarith only [h.tail_pos]) (h.strip_subset_cove hm))
  by_contra! hn
  exact ((interior_below hp hr).trans_eq (D.graph_step_lo _ hd hn)).not_ge hm.2.1

public theorem interior_core_not_strip {x : X 4} (hx : x ∈ interior D.core) :
    x ∉ D.strip := /-impl-/ by
  intro hm
  have ht : D.tail < 2*D.tail := by linarith only [h.tail_pos]
  exact (h.strip_dipped (fun _ => 2*D.tail) hx (h.tail_pos.trans ht) hm).not_ge (hm.1.trans ht.le)

end Wedge.Drum.Sound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Gauge} {B : ℋ (X 4 → E)} {k : ℕ∞} {j : ℕ} {R a d : ℋ ℝ}

namespace Gauge
open scoped EvRW

-- begin internal

/-- Segment estimate for a flat symbol: gain the distance for each spare derivative. -/
private theorem flat_segment {x y : ℋ (X 4)}
    (hf : ∀ z : ℋ (X 4), Ev (z ∈ segment ℝ x y) → G.Sym (k+j) B z (fun _ => R) a)
    (hx : Ev (x ∈ closure (interior {z | B z = 0})))
    (hd : G.Dom (y-x) d) :
    G.Sym k B y (fun _ => R) (a * (R*d)^j) := by
  have c := (hf x (.all (left_mem_segment ..))).uc
  have s : G.Savings (k+j) B x a (R*d) (fun _ => R) := by
    refine .zero c (fun w hw => ?_)
    evt [c w.length hw, hx] with c hx
    rw [pds_eq_boundary hx self_mem_nhdsWithin w c contDiffAt_const, pds_zero]
  exact s.move_cost hd (fun _ => .refl) hf j k le_rfl

private lemma delta (D : Drum) (x : X 4) (u : ℝ) :
    x - D.pt (x 0) u (D.θ x) = X.cons 0 (X.cons (D.v x - u) 0) := by
  nth_rw 1 [← D.pt_proj x]
  simp [Drum.pt, ← X.cons_sub]

-- end internal

/-- Taylor from a flat point along a vertical segment. -/
public theorem sym_flat_vertical (D : ℋ Drum) (x : ℋ (X 4)) (u : ℋ ℝ)
    (seg : ∀ v : ℋ ℝ, Ev (v ∈ segment ℝ u (D.v x)) →
      G.Sym (k+j) B (D.pt (x 0) v (D.θ x)) (fun _ => R) a)
    (hz : Ev (D.pt (x 0) u (D.θ x) ∈ closure (interior {z | B z = 0})))
    (dist : G.Dom (D.v x - u) d) :
    G.Sym k B x (fun _ => R) (a * (R*d)^j) := /-impl-/ by
  have hd : G.Dom (x - D.pt (x 0) u (D.θ x)) d :=
    dist.mono_left (.all (by simp [delta, X.norm_cons]))
  refine flat_segment ?_ hz hd
  intro z hz
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp (show Ev (∃ v ∈ segment ℝ u (D.v x),
      z = D.pt (x 0) v (D.θ x)) by
    simp only [segment_eq_image'] at hz ⊢
    evt [hz]
    obtain ⟨p, hp, e⟩ := hz
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [← e, delta]
    simp [Drum.pt, ← X.cons_smul, ← X.cons_add, add_assoc])
  evrw [hv.mono (·.2)]
  exact seg _ (hv.mono (·.1))

end Gauge

namespace Tail.Tidy
open scoped Dominance

variable {D : ℋ Drum} {x : ℋ (X 4)}

public theorem strip_v (h : Tidy G D) (hx : Ev (x ∈ D.strip)) :
    G.Dom (D.v x) (D.ρ x) := /-impl-/ by
  have e : Ev (|D.v x| ≤ (D.upper - D.lower + 2) * D.ρ x) := by
    evt [h.sound, hx] with s hx
    exact (s.band_subset_cove (s.strip_ρ_lt hx).le
      (show x ∈ D.band (D.ρ x) from ⟨le_rfl, hx.2⟩)).2
  dominance only [e, h.upper, h.lower]

private theorem foot (h : Tidy G D) (hx : Ev (x ∈ D.cove D.tail)) :
    Ev (D.pt (x 0) (D.lo (D.θ x)) (D.θ x) ∈ D.strip) := /-impl-/ by
  evt [h.sound, hx] with s hx
  constructor
  · rw [Drum.ρ_pt]; exact hx.1
  · simpa only [Drum.v_pt, Drum.θ_pt] using left_mem_Icc.mpr (s.lo_le_hi (D.θ x))

public theorem lo_dom (h : Tidy G D) (hx : Ev (x ∈ D.cove D.tail)) :
    G.Dom (D.lo (D.θ x)) (D.ρ x) := /-impl-/ by
  simpa only [Drum.v_pt, Drum.ρ_pt] using! h.strip_v (h.foot hx)

/-- Vertical Taylor gain on the cove from flatness under the lower barrier.
Both assumptions (symbol, accumulation of zero region)
need only be tested at points at the same time. -/
public theorem vertical_gain (h : Tidy G D) (hx : Ev (x ∈ D.cove D.tail))
    (hf : ∀ y : ℋ (X 4), Ev (y 0 = x 0) → Ev (y ∈ D.cove D.tail) →
      G.Sym (k+j) B y (fun _ => R) a)
    (hz : Ev (∀ y : X 4, y 0 = x 0 → y ∈ D.cove D.tail → y ∈ D.core →
      y ∈ closure (interior {z | B z = 0})))
    (hr : G.Dom (D.ρ x) d) (hv : G.Dom (D.v x) d) :
    G.Sym k B x (fun _ => R) (a * (R*d)^j) := /-impl-/ by
  let u : ℋ ℝ := D.lo (D.θ x)
  let base : ℋ (X 4) := D.pt (x 0) u (D.θ x)
  have c : Ev (base ∈ D.cove D.tail) := by
    evt [h.sound, h.foot hx] with s t
    exact s.strip_subset_cove t
  apply Gauge.sym_flat_vertical D x u
  · intro v hv
    apply hf _ (.all (Drum.time_pt ..))
    evt [hx, c, hv]
    refine ⟨by rw [Drum.ρ_pt]; exact hx.1, ?_⟩
    have e := c.2
    rw [Drum.v_pt] at e ⊢
    exact abs_le.mpr ((convex_Icc _ _).segment_subset (abs_le.mp e) (abs_le.mp hx.2) hv)
  · evt [h.sound, hz, c] with s hz c
    exact hz _ (Drum.time_pt ..) c ((s.core_cove c).mpr (by simp [base, u]))
  · exact hv.sub ((h.lo_dom hx).trans hr)

end Tail.Tidy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
