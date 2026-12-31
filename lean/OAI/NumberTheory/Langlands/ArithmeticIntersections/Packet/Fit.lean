module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Penalty

/-!
# Fitting by a supported predicate with gauge control
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

private theorem Frame.exists_supported (s : Set Wire) (a : Mat) :
    ∃ e : Frame a, Supports s e := by
  obtain ⟨g, hg⟩ := exists_injective_nat (Idx a)
  let f (i : Idx a) : Key := (0, fun n => if g i = n then 1 else 0)
  refine ⟨⟨⟨f, ?_⟩⟩, Frame.supports ?_⟩
  · intro i j h
    apply hg
    by_contra h'
    have := congrArg (fun k => k.2 (g j)) h
    simp [f, h'] at this
  · rintro _ ⟨i, rfl⟩
    change ↑(0 : Address).support ⊆ s
    simp

namespace Space.Gauge
open Cut
variable (h : S.Gauge)

private theorem placed (d : ℝ) (e : Frame a) (x y : S.pred a) :
    h.penalty d d (place e x) (place e y) = h y + ENNReal.ofReal (d * dist x y) := by
  rw [penalty_def, drift, ← mul_add, ← dist_eq_gap,
    dist_place, dist_comm, h.cut_place]

theorem fit {d : ℝ} (hd : 0 ≤ d) {s : Set Wire} {x : S.pred a} (hx : Supports s x) :
    ∃ z, Supports s z ∧ ∀ y, h z + ENNReal.ofReal (d * dist x z) ≤
      h y + ENNReal.ofReal (d * dist x y) := by
  obtain ⟨e, he⟩ := Frame.exists_supported s a
  obtain ⟨w, hw, hs, hb⟩ := h.soft_exists hd hd (place e x)
  have ht : w.In e.range := le_place_top.mp
    (hb _ ((h.flat_place e _).mpr h.top) (place_le_place.mpr le_top))
  obtain ⟨z, rfl⟩ := ht.exists_place
  refine ⟨z, ?_, ?_⟩
  · intro g hg
    have := hs s (Supports.place he hx) g hg
    rwa [smul_place, he g hg, place_inj] at this
  · intro y
    rw [← placed h d e, ← placed h d e, hw]
    exact h.soft_le_penalty ..

theorem fit_le {d c r t : ℝ} (hd : 0 < d)
    {s : Set Wire} {x y : S.pred a} (hx : Supports s x)
    (hc : 0 ≤ c) (hy : h y ≤ ENNReal.ofReal c)
    (hr : d * dist x y ≤ r) (ht : c + r ≤ d * t) :
    ∃ z, Supports s z ∧ dist x z ≤ t ∧ h z ≤ ENNReal.ofReal (c + r) := by
  obtain ⟨z, hz, h'⟩ := h.fit hd.le hx
  have hr' : 0 ≤ r := (mul_nonneg hd.le dist_nonneg).trans hr
  have h₁ : h z + ENNReal.ofReal (d * dist x z) ≤ ENNReal.ofReal (c + r) := by
    rw [ENNReal.ofReal_add hc hr']
    exact (h' y).trans (add_le_add hy (ENNReal.ofReal_le_ofReal hr))
  refine ⟨z, hz, ?_, le_self_add.trans h₁⟩
  exact le_of_mul_le_mul_left (((ENNReal.ofReal_le_ofReal_iff (add_nonneg hc hr')).mp
    (le_add_self.trans h₁)).trans ht) hd

variable {D : Set (S.pred a)}
  (hD : ∀ x ∈ D, ∃ s, Supports s x ∧ ∀ z, Supports s z → z ∈ D)
include hD

private theorem approx {y} (hy : y ∈ closure D) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ D, dist y z ≤ ε ∧ h z ≤ h y + ENNReal.ofReal ε := by
  by_cases ht : h y = ⊤
  · obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨z, hz, hz'.le, by simp [ht]⟩
  let c := (h y).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hcy : ENNReal.ofReal c = h y := ENNReal.ofReal_toReal ht
  let d := (c + ε) / (ε/2)
  have hε' := half_pos hε
  have hd : 0 < d := div_pos (add_pos_of_nonneg_of_pos hc hε) hε'
  obtain ⟨x, hx, hx'⟩ := Metric.mem_closure_iff.mp hy _ (lt_min hε' (div_pos hε hd))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hx'
  obtain ⟨s, hs, hs'⟩ := hD x hx
  have hr : d * dist x y ≤ ε := by rw [mul_comm, dist_comm]; exact (le_div_iff₀ hd).mp h₂.le
  have hb : c + ε ≤ d * (ε/2) := (div_mul_cancel₀ _ hε'.ne').ge
  obtain ⟨z, hz, hz', hh⟩ := h.fit_le hd hs hc hcy.ge hr hb
  rw [ENNReal.ofReal_add hc hε.le, hcy] at hh
  refine ⟨z, hs' z hz, (dist_triangle _ x _).trans ?_, hh⟩
  exact (add_le_add h₁.le hz').trans_eq (add_halves ε)

theorem fit_recover {y} (hy : y ∈ closure D) :
    ∃ r : ℕ → S.pred a, (∀ n, r n ∈ D) ∧
      Tendsto r atTop (𝓝 y) ∧ Tendsto (fun n => h (r n)) atTop (𝓝 (h y)) := by
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose r hr hr' hh using fun n => approx h hD hy (hε n)
  have hp : Tendsto r atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le (hr' n)) hε'
  refine ⟨r, hr, hp, tendsto_order.mpr ⟨fun b hb => hp.eventually (h.lsc a y b hb), ?_⟩⟩
  have hq : Tendsto (fun n => h y + ENNReal.ofReal (ε n)) atTop (𝓝 (h y)) := by
    simpa using (ENNReal.tendsto_ofReal hε').const_add (h y)
  exact fun b hb => (hq.eventually (gt_mem_nhds hb)).mono fun n hn => (hh n).trans_lt hn

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
