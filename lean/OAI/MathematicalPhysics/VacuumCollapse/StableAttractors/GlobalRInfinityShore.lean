module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityFarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoEnd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces

-- internal

/-!
# Causal geometry of the closed far rectangle

Temporal function and strong causality; optical monotonicity; future confinement
and endpoints. Ingredients towards [V] R2–4; used also for physical-side geometry
of the far piece.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

-- Thickness of far rectangles and spatial bands over a closed exterior.

theorem Thick.band {I : Set ℝ} {B : Set (X 3)} (hi : Thick I) (hb : Thick B) :
    Thick {x : X 4 | x 0 ∈ I ∧ X.tail x ∈ B} := /-impl-/
  (hi.prod hb).homeomorph_preimage (X.consEquiv 3).symm.toHomeomorph

theorem thick_exterior (d : ℝ) : Thick {x : X 3 | d ≤ len x} := /-impl-/ by
  have : {x : X 3 | d ≤ len x} = toEuclid.toHomeomorph ⁻¹' (Metric.ball 0 d)ᶜ := by
    ext x
    simp
  rw [this, ← interior_closedBall', ← closure_compl]
  exact Thick.homeomorph_preimage
    (thick_of_isOpen Metric.isClosed_closedBall.isOpen_compl).thick_closure _

namespace Global.Far

/-- Full far rectangle with its conformal metric (including gate and Scri). -/
abbrev shore (F : Far) (d : ℝ) : ST :=
  ST.coord (F.domain d) F.h Opt.τ

open Opt

theorem closed_domain (F : Far) (d : ℝ) : IsClosed (F.domain d) := /-impl-/
  (isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_le continuous_ret continuous_const))

theorem compact_trunc (F : Far) (d l : ℝ) :
    IsCompact {x ∈ F.domain d | l ≤ ret x} := /-impl-/ by
  refine (isCompact_closedBall 0 (max F.gate (-l))).of_isClosed_subset
    ((F.closed_domain d).inter (isClosed_le continuous_const continuous_ret)) ?_
  rintro x ⟨⟨ha, hb, _⟩, (hl : l ≤ ret x)⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← X.cons_tail x, X.norm_cons]
  apply max_le_max
  · rw [Real.norm_eq_abs, abs_of_nonpos hb]
    exact neg_le.mpr ha
  · exact (norm_le_len _).trans (le_neg.mpr hl)

namespace OK

variable {F : Far} {d : ℝ} (h : F.OK d) {x y : X 4}
include h

theorem ret_neg (hx : x ∈ F.domain d) : ret x < 0 := /-impl-/
  (h.optical x hx).ret_neg

theorem uncY_nonneg (hx : x ∈ F.domain d) : 0 ≤ uncY x := /-impl-/
  div_nonneg_of_nonpos hx.2.1 (h.ret_neg hx).le

theorem thick_domain : Thick (F.domain d) := /-impl-/ by
  have ti : Thick (Icc (-F.gate) 0) := by
    rw [Thick, interior_Icc, closure_Ioo (neg_neg_of_pos h.gate_pos).ne]
  simpa only [domain, ret, neg_le, ← and_assoc, mem_ofPred, mem_Icc] using
    ti.band (thick_exterior (-(-1+d)))

theorem shore_reg : (F.shore d).Regular 1 := /-impl-/
  ST.regular_coord h.thick_domain h.reg (fun x hx => (h.optical x hx).oriented)
    (fun _ hx => (contDiffAt_τ (k := 1) (h.ret_neg hx)).continuousAt.continuousWithinAt)

theorem fderiv_tempo (hx : x ∈ F.domain d) (v : X 4) :
    fderiv ℝ (fun z => ret z - uncY z) x v = τ x ⬝ᵥ v := /-impl-/ by
  have hr := h.ret_neg hx
  rw [fderiv_fun_sub (differentiableAt_ret hr) (differentiableAt_uncY hr),
    sub_apply, fderiv_ret, fderiv_uncY, τ, sub_dotProduct]

theorem shore_tempo :
    ∀ x ∈ F.domain d, (F.shore d).TempoAt (fun z => ret z - uncY z) x := /-impl-/ by
  intro x hx
  have hr := h.ret_neg hx
  refine (ST.tempoAt_coord h.shore_reg hx
    ((contDiffAt_ret hr).sub (contDiffAt_uncY hr))).mpr ?_
  intro v hv ne
  rw [h.fderiv_tempo hx]
  exact (h.optical x hx).oriented.dot_pos hv ne

theorem shore_strong : (F.shore d).Strong := /-impl-/ by
  refine ST.strong_of_tempo h.shore_reg ?_ h.shore_tempo
  intro x hx
  exact ST.lcAt_coord _ _ hx (.of_forall fun _ e => (F.closed_domain d).closure_subset e)

theorem shore_ret (le : (F.shore d).Le x y) : ret x ≤ ret y := /-impl-/ by
  obtain ⟨p, hp, m, rfl, rfl⟩ := le
  refine hp.monotone_coord h.shore_reg ordConnected_Icc
    (fun _ ht => contDiffAt_ret (h.ret_neg (m ht))) ?_
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  intro t ht v hv
  rw [fderiv_ret]
  exact (h.optical _ (m ht)).du_nonneg hv

theorem shore_uncY (le : (F.shore d).Le x y) : uncY y ≤ uncY x := /-impl-/ by
  obtain ⟨p, hp, m, rfl, rfl⟩ := le
  apply neg_le_neg_iff.mp
  refine hp.monotone_coord h.shore_reg ordConnected_Icc
    (fun _ ht => (contDiffAt_uncY (h.ret_neg (m ht))).neg) ?_
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  intro t ht v hv
  rw [fderiv_fun_neg, neg_apply, fderiv_uncY]
  exact neg_nonneg.mpr ((h.optical _ (m ht)).dy_nonpos hv)

theorem shore_time (le : (F.shore d).Le x y) : x 0 ≤ y 0 := /-impl-/ by
  have hx := h.ret_neg le.left
  have hy := h.ret_neg le.right
  rw [← ret_mul hx, ← ret_mul hy]
  exact (mul_le_mul_of_nonneg_right (h.shore_ret le) (h.uncY_nonneg le.left)).trans
    (mul_le_mul_of_nonpos_left (h.shore_uncY le) hy.le)

/-- Every causal curve in the shore has a future endpoint there. -/
theorem shore_ends {p : ℝ → X 4} {I : Set ℝ} (hp : (F.shore d).Causal p I)
    (ho : I.OrdConnected) (hn : I.Nonempty) :
    (F.shore d).Ends p (topOf I) := /-impl-/ by
  have := topOf_neBot hn
  obtain ⟨a, ha⟩ := hn
  refine h.shore_strong.ends_top hp ho self_mem_topOf (fun _ => eventually_ge_topOf)
    ?_ (F.compact_trunc d (ret (p a))) (Eventually.frequently ?_)
  · exact fun _ hx => hx.1
  · filter_upwards [self_mem_topOf, eventually_ge_topOf ha] with t ht le
    exact ⟨hp.maps ht, h.shore_ret (hp.le le (ho.out ha ht))⟩

end OK
end Global.Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
