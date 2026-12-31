module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Fees in unnormalized units

Unify weak and strong with a Boolean flag (here Prop): in case of strong,
the witnesses also have the inclusion. For weak, no interpolation needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
namespace PreForum

theorem mobile (T : PreForum G ι S) : T.slots.Mobile :=
  fun g p f => (T.slot_smul g p f).symm

/-- Strip slot. -/
def seat (T : PreForum G ι S) (p : Pack) (i : ι) (s : Strip G) :=
  T.slots.atPack p (.single i s.profile)

variable (T : PreForum G ι S) (cover : Prop)

/-- Tiny strips have proxies at small cost (covering if required). -/
def Rent : Prop :=
  ∀ (p : Pack) (c : Cell G), T.good p 1 c → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in c.tiny, ∀ i : ι, ∃ U,
      (cover → T.seat p i s ≤ U) ∧ dist (T.seat p i s) U ≤ ε * s.mass ∧
      (T.gauge i).cut U ≤ ENNReal.ofReal (p.size * s.profile.moment + ε * s.mass)

end PreForum

theorem Cut.mono_copies {S : PP Mat} {x y : S.pred Mat.one} (e : x ≤ y) (K : Finset Key) :
    Cut.copies K x ≤ Cut.copies K y :=
  sup_eq_right.mp (by rw [← Cut.copies_sup, sup_eq_right.mpr e])

theorem Cut.dist_copies {S : RankPP Mat} (K : Finset Key) (x y : S.pred Mat.one) :
    dist (copies K x) (copies K y) = K.card * dist x y := by
  rw [Cut.dist_eq, Cut.rk_inf, ← Cut.copies_sup, rk_copies, rk_copies, rk_copies, S.dist_eq,
    S.len.dist_eq, S.len.gap_eq, S.len.gap_eq, sup_comm y x]
  ring

namespace PreForum

/-- Normalized distance fee with optional containment. -/
def Rate (T : PreForum G ι S) (cover : Prop) :=
  ∀ (p : Pack) (c : Cell G), T.good p 1 c → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, (cover → T.slot p (.single j (c.strip a)) ≤ X) ∧
        p.size * dist (T.slot p (.single j (c.strip a))) X ≤ a * ε ∧
        T.gauge j X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

variable {T : PreForum G ι S} {cover : Prop}

theorem Weak.rate (h : T.Weak) : T.Rate False := by
  intro p c g ε he
  filter_upwards [h p c g ε he] with a ha j
  obtain ⟨x, d, k⟩ := ha j
  exact ⟨x, False.elim, d, k⟩

theorem Rate.weak (h : T.Rate cover) : T.Weak := by
  intro p c g ε he
  filter_upwards [h p c g ε he] with a ha j
  obtain ⟨x, -, d, k⟩ := ha j
  exact ⟨x, d, k⟩

theorem Rate.rent (h : T.Rate cover) : T.Rent cover := by
  intro p c g ε he
  let δ := ε * c.area / (1 + p.size)
  have dpos : 0 < δ := div_pos (mul_pos he c.area_pos) (add_pos one_pos p.size_pos)
  have e : (1 + p.size) * δ = ε * c.area := mul_div_cancel₀ _ (add_pos one_pos p.size_pos).ne'
  filter_upwards [(Cell.tendsto_age_tiny c).eventually (h p c g δ dpos),
    c.eventually_tiny_cell] with s hs sc i
  subst c
  obtain ⟨x, cov, d, k⟩ := hs i
  refine ⟨Cut.copies p.keys x, fun g => Cut.mono_copies (cov g) p.keys, ?_, ?_⟩
  · rw [seat, Slots.atPack, Cut.dist_copies, p.card_keys, s.mass_eq, ← mul_assoc, ← e]
    refine d.trans ?_
    rw [mul_comm s.age]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dpos.le
      (by linarith [p.size_pos])) s.pos.le
  · rw [(T.gauge i).cut_copies, p.card_keys, ← ENNReal.ofReal_natCast]
    apply (mul_le_mul_right k _).trans
    rw [← Pack.size, ← ENNReal.ofReal_mul (show 0 ≤ p.size from p.size_pos.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [s.mass_eq, ← mul_assoc ε, ← e, mul_comm s.age, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) dpos.le) s.pos.le

theorem Weak.rent (h : T.Weak) : T.Rent False := h.rate.rent

theorem Strong.rate {T : Forum G ι S} (h : T.Strong) : T.Rate True := by
  intro p c g ε he
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0, (c.strip a).mass ≤ p.size := by
    have t : Tendsto (fun a => (c.strip a).mass) (𝓝[>] 0) (𝓝 0) := by
      simp only [Cell.mass_strip]
      have t : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.max (tendsto_const_nhds (x := 0))).const_mul c.area
    exact t.eventually_le_const p.size_pos
  filter_upwards [h p c g ε he, small] with a ha s j
  obtain ⟨x, cvr, d, k⟩ := ha j
  refine ⟨x, fun _ => cvr, ?_, k⟩
  rw [S.dist_eq, S.len.dist_of_le cvr, mul_sub, T.len, MP.mass_single, min_eq_right s]
  exact sub_le_iff_le_add'.mpr d

theorem Strong.weak {T : Forum G ι S} (h : T.Strong) : T.Weak := h.rate.weak

theorem Strong.rent {T : Forum G ι S} (h : T.Strong) : T.Rent True := h.rate.rent

end PreForum

theorem Forum.slotMDS (T : Forum G ι S) : T.slots.MDS := T.mds

theorem Stage.rent (T : Stage G ι S) : T.forum.Rent True := T.strong.rent

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
