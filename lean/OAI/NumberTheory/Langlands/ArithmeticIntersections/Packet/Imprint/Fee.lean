module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Slot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fit
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.NomMetric

/-!
# Little-oh proxies for genuine packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
namespace Imprint

open Set Filter
open scoped Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable (T : Stage G ℝ S)
variable (p : PacketName) (c : Cell G)

private theorem filled_fee (hc : T.good p.pack 1 c) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ℝ,
      ∃ y, dist (pad T p (.single j (c.strip a))) y ≤ a * δ ∧
        T.gauge j y ≤ ENNReal.ofReal (p.width * ((c.strip a).moment + a * δ)) := by
  filter_upwards [T.fee _ _ hc δ hδ, self_mem_nhdsWithin] with a h ha j
  change 0 < a at ha
  obtain ⟨x, hx, hm, hg⟩ := h j
  refine ⟨p.fill x, ?_, ?_⟩
  · have hl : pad T p _ ≤ p.fill x := p.fill_mono hx
    rw [S.dist_eq]
    refine (S.len.dist_of_le hl).trans_le ?_
    rw [pad_rank, MP.mass_single, sub_le_iff_le_add', ← min_add_add_right]
    refine le_min ?_ ?_
    · rw [← p.full S]
      exact (S.strict.mono le_top).trans (le_add_of_nonneg_right (mul_pos ha hδ).le)
    · rw [p.len_fill, ← p.size_eq]
      exact hm
  · rw [p.gauge_fill, ENNReal.ofReal_mul p.width_pos.le]
    exact mul_le_mul_right hg _

set_option backward.isDefEq.respectTransparency.types false in
private theorem moment [T2Space G] {a : ℝ} (ha : 0 < a) :
    (c.strip a).moment = a * (c.strip 1).moment := by
  let b : ℝ≥0 := ⟨a, ha.le⟩
  have h : c.strip a = b • c.strip 1 := by
    ext x
    by_cases hx : x ∈ c.set <;> simp [b, Cell.strip_apply, hx, max_eq_left ha.le]
    rfl
  rw [h, Profile.moment_smul]
  rfl

theorem readout_fee [T2Space G] (hc : T.good p.pack 1 c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ℝ,
      ∃ X, Supports {p.wire} X ∧
        dist (readout T p (.single j (c.strip a))) X ≤ a * ε ∧
        price T j X ≤ ENNReal.ofReal (p.width * (c.strip a).moment + a * ε) := by
  let d := (p.width * (c.strip 1).moment + ε) / ε
  let δ := ε / (p.width + d)
  have hw := p.width_pos
  have hd : 0 < d := div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg hw.le (Profile.moment_nonneg _)) hε) hε
  have hw' := add_pos hw hd
  have hδ : 0 < δ := div_pos hε hw'
  filter_upwards [filled_fee T p c hc δ hδ, self_mem_nhdsWithin] with a h ha j
  change 0 < a at ha
  obtain ⟨y, hy, hg⟩ := h j
  let C := p.width * ((c.strip a).moment + a * δ)
  have hC : 0 ≤ C := mul_nonneg hw.le
    (add_nonneg (Profile.moment_nonneg _) (mul_pos ha hδ).le)
  have h1 : C + d * (a * δ) = p.width * (c.strip a).moment + a * ε := by
    have h : δ * (p.width + d) = ε := div_mul_cancel₀ _ hw'.ne'
    rw [← h]
    unfold C
    ring
  have h2 : C + d * (a * δ) = d * (a * ε) := by
    rw [h1, moment c ha, mul_left_comm d]
    unfold d
    rw [div_mul_cancel₀ _ hε.ne']
    ring
  obtain ⟨z, hz, hz', hgz⟩ := (T.gauge j).fit_le hd (pad_supports T p _) hC hg
    (mul_le_mul_of_nonneg_left hy hd.le) h2.le
  rw [h1] at hgz
  refine ⟨(Raw.packet hz).here, (genuine S).emb.supports_app.mp hz, ?_, hgz⟩
  rw [← (genuine S).emb.isometry.dist_eq]
  exact hz'

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
