module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Pose
public import OAI.MeasureTheory.Langlands.HaarProb
import Mathlib.MeasureTheory.Integral.Average
import OAI.NumberTheory.Langlands.Meter.Cell
import OAI.NumberTheory.Langlands.CutTilt

/-!
# Gauge cells are thin

For A a gauge cell and x invariant, we bound the rank of x ⊓ A by Haar mass times
the rank of x. Supermodularity and variance budget via random union/intersection with a translate.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory Set Filter
open scoped Ac _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [IsTopologicalGroup K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]

private theorem translate (ν : Measure K) [IsFiniteMeasure ν]
    {s : Set K} (hs : MeasurableSet s) :
    ∃ g : K, ν.real (s ∩ ((· * g) ⁻¹' s)) ≤ ν.real s * (haarProb K).real s := by
  let μ := haarProb K
  have h := measurePreserving_prod_mul_swap μ ν
  obtain ⟨g, hg⟩ := exists_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := ν) (h.measurable (hs.prod hs))).aemeasurable
  rw [← Measure.prod_apply (h.measurable (hs.prod hs)),
    h.measure_preimage (hs.prod hs).nullMeasurableSet, Measure.prod_prod] at hg
  refine ⟨g, ?_⟩
  rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) hg

-- Branching budget: both defects pass to the children on average;
-- mass is a bounded martingale; defect bounded above by mass jump.
private theorem budget {I : Type} (d m : I → ℝ) (B : ℝ)
    (hb : ∀ i, m i ^ 2 ≤ B)
    (step : ∀ i, ∃ j k, 2 * d i ≤ d j + d k ∧
      m j + m k = 2 * m i ∧ d i ≤ m i - m j) (x : I) : d x ≤ 0 := by
  by_contra! h
  let c := d x
  have hc : 0 < c := h
  have inv (n : ℕ) (i : I) : n * (2 * c * d i - c^2) + m i ^ 2 ≤ B := by
    induction n generalizing i with
    | zero => simpa only [Nat.cast_zero, zero_mul, zero_add] using hb i
    | succ n ih =>
      obtain ⟨j, k, hd, hm, hi⟩ := step i
      rw [Nat.cast_succ]
      have em : m k = 2 * m i - m j := by linarith
      have hk := ih k
      rw [em] at hk
      linarith only [ih j, hk,
        mul_le_mul_of_nonneg_left hd (show 0 ≤ n * c by positivity),
        mul_le_mul_of_nonneg_left hi hc.le, sq_nonneg (m i - m j - c)]
  obtain ⟨n, hn⟩ := exists_nat_gt (B / c ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hn
  specialize inv n x
  rw [show 2 * c * d x - c ^ 2 = c ^ 2 by dsimp [c]; ring] at inv
  linarith [sq_nonneg (m x)]

variable {W : Ac.{0}} [Tensor W] {M : WireSys W} {X : W} {a : M.RightAct K} {q : M.Label X K}

/-- Gauge cell bound against an invariant cut. Doesn't need positivity of the wire. -/
theorem cell_inf_le
    (hq : ∀ (k : K) {s : Set K}, MeasurableSet s →
      a.act k (q.cell s) = q.cell ((· * k⁻¹) ⁻¹' s))
    {x : M.pred X} (hx : ∀ k, a.act k x = x) {s : Set K} (hs : MeasurableSet s) :
    rk (q.cell s ⊓ x) ≤ (haarProb K).real s * rk x := by
  let μ := haarProb K
  let ν := q.measure
  have mass {u} (hu : MeasurableSet u) : ν.real u = rk (q.cell u) := by
    rw [q.measureReal_apply hu, M.rk_bot, sub_zero]
  apply sub_nonpos.mp
  refine budget (I := {s : Set K // MeasurableSet s})
    (fun s => rk (q.cell s ⊓ x) - μ.real s * rk x) (fun s => ν.real s)
    (ν.real univ ^ 2) (fun i => pow_le_pow_left₀ measureReal_nonneg
      (measureReal_mono (subset_univ _)) _) ?_ ⟨s, hs⟩
  rintro ⟨u, hu⟩
  obtain ⟨k, hk⟩ := translate ν hu
  let v := (· * k) ⁻¹' u
  have hv : MeasurableSet v := measurable_mul_const k hu
  change ν.real (u ∩ v) ≤ ν.real u * μ.real u at hk
  have cm : μ.real v = μ.real u :=
    (measurePreserving_mul_right μ k).measureReal_preimage hu.nullMeasurableSet
  have cc : q.cell v = a.act k⁻¹ (q.cell u) := by rw [hq _ hu, inv_inv]
  refine ⟨⟨_, hu.inter hv⟩, ⟨_, hu.union hv⟩, ?_, ?_, ?_⟩
  · dsimp only
    have h : rk (q.cell v ⊓ x) = rk (q.cell u ⊓ x) := by
      calc
        _ = rk (a.act k⁻¹ (q.cell u ⊓ x)) := by rw [cc, RawPP.Hom.app_inf, hx]
        _ = _ := WireSys.Emb.rk_app _ _
    rw [q.cell_inter hu hv, q.cell_union hu hv]
    have b := supermodular_rk_inf x (q.cell u) (q.cell v)
    dsimp only at b
    rw [h] at b
    have e := measureReal_union_add_inter (μ := μ) (s := u) hv
    rw [cm] at e
    linarith only [b, congrArg (· * rk x) e]
  · dsimp only
    rw [add_comm, measureReal_union_add_inter hv, mass hu, mass hv, cc,
      WireSys.Emb.rk_app, two_mul]
  · dsimp only
    have lo : rk (q.cell u ⊓ x) ≤ rk x := rk_mono inf_le_right
    have hi : rk (q.cell u ⊓ x) ≤ ν.real u := by rw [mass hu]; exact rk_mono inf_le_left
    have ht : 0 ≤ 1 - μ.real u := sub_nonneg.mpr measureReal_le_one
    linarith only [hk, mul_le_mul_of_nonneg_right hi ht,
      mul_le_mul_of_nonneg_left lo (show 0 ≤ μ.real u from measureReal_nonneg)]

namespace Gauge

theorem cell_rank (hq : Gauge a q) {s : Set K} (hs : MeasurableSet s) :
    rk (q.cell s) = (haarProb K).real s * M.mass X := by
  have h {u} (hu : MeasurableSet u) : rk (q.cell u) ≤ (haarProb K).real u * M.mass X := by
    simpa only [inf_top_eq, WireSys.mass] using
      cell_inf_le hq.cell (x := ⊤) (fun k => RawPP.Hom.app_top _) hu
  refine (h hs).antisymm ?_
  have b := rk_sup_add_rk_inf (q.cell s) (q.cell sᶜ)
  rw [← q.cell_union hs hs.compl, ← q.cell_inter hs hs.compl, union_compl_self,
    inter_compl_self, Meter.cell_univ, Meter.cell_empty, M.rk_bot, add_zero] at b
  change M.mass X = _ at b
  have e := measureReal_add_measureReal_compl (μ := haarProb K) hs
  rw [probReal_univ] at e
  linarith only [h hs.compl, b, congrArg (· * M.mass X) e]

theorem cell_pos (hq : Gauge a q) {s : Set K} (hs : IsOpen s) (hn : s.Nonempty) :
    0 < rk (q.cell s) := by
  rw [hq.cell_rank hs.measurableSet]
  exact mul_pos (ENNReal.toReal_pos (hs.measure_pos _ hn).ne' (measure_ne_top _ _)) hq.pos

theorem lcyl_inf_le (hq : Gauge a q) {Y : W} {x : M.pred (Y ⊗ₒ X)}
    (hx : ∀ k, a.act k x = x) {s : Set K} (hs : MeasurableSet s) :
    rk (M.ten.lcyl Y (q.cell s) ⊓ x) ≤ (haarProb K).real s * rk x := by
  have hcell (t) : (q.lcyl Y).cell t = M.ten.lcyl Y (q.cell t) := q.cell_push _ _
  rw [← hcell]
  apply cell_inf_le _ hx hs
  intro k t ht
  rw [hcell, hcell, WireSys.Emb.app_lcyl, hq.cell _ ht]

end Gauge

variable {C H L : WireSys W}
variable {Ω : Type} [TopologicalSpace Ω] {J : Joint H L Ω}
  {c : C.Emb M} {i : M.Emb H} {j : M.Emb L} {g : Ω → K}

/-- Pinning a low cell: its high label lies near g. -/
theorem Pose.pin (p : Pose J c i j a g) (hq : Gauge a q)
    {ι : Type*} [Finite ι] {s v : ι → Set K}
    (hs : ∀ r, IsCompact (s r)) (hv : ∀ r, IsOpen (v r)) (sub : ∀ r, s r ⊆ v r) :
    ∃ z : L.pred X, 0 < rk z ∧ ∀ (r) (ω : Ω), g ω ∈ s r →
      J.right ω z ≤ J.left ω (i (q.cell (v r))) := by
  have h : ∀ᶠ t in 𝓝 (1 : K), ∀ r, ∀ k ∈ s r, t * k ∈ v r := by
    refine eventually_all.mpr fun r => ?_
    obtain ⟨u, w, hu, _, h1, hw, h⟩ := generalized_tube_lemma
      (s := {(1 : K)}) isCompact_singleton (hs r) ((hv r).preimage continuous_mul)
      (by rintro ⟨_, k⟩ ⟨rfl, hk⟩; simpa using sub r hk)
    filter_upwards [hu.mem_nhds (h1 rfl)] with t ht k hk
    exact h (a := (t, k)) ⟨ht, hw hk⟩
  obtain ⟨u, hu, hou, h1⟩ := mem_nhds_iff.mp h
  refine ⟨j (q.cell u), ?_, ?_⟩
  · rw [j.rk_app]
    exact hq.cell_pos hou ⟨_, h1⟩
  · intro r ω hω
    rw [p.shift, hq.cell _ hou.measurableSet, WireSys.Emb.app_le_app, i.app_le_app]
    apply q.cell_mono (measurable_mul_const _ hou.measurableSet) (hv r).measurableSet
    intro k hk
    change k * (g ω)⁻¹ ∈ u at hk
    simpa using hu hk r (g ω) hω

end OAI.ArithmeticGeometry.Langlands.Viaduct
