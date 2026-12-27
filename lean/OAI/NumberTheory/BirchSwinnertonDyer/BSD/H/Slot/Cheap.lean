module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Chips
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore

/-!
# Cheap simplex scores

When the labelling and tint of the simplex are settled by a sticker,
we will get a partition of the tint into shades with constant labels,
affordable within the price budget (`Chips`). Here we bound the per-rank
height of every strict level using such a partition.

This uses the cheap width for each group of rows, rather than paying
for the whole tensor basis: the positive score levels use just rows
in the rectangle through `Loom.reach`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual
open scoped Classical

namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff}
  {ι : Type} {c : Coords σ} {l : Loom ι c}

open Real

/-- A shade priced at most `r` (for the tariff error times band length). -/
def Priced (t : Tariff) (s : Shade F) (r : ℝ) :=
  ∃ H : ℝ, Generators s.K H ∧ t.C * (s.deg : ℝ) ^ t.A * H ≤ r

variable {r : ℝ} {a : l.Pattern F} {s : Shade F}

lemma Priced.nonneg (hr : Priced t s r) : 0 ≤ r := by
  obtain ⟨H, hH, h⟩ := hr
  exact le_trans (mul_nonneg (mul_nonneg t.pos.le (by positivity)) hH.pos.le) h

/-- Per-rank price for a box. -/
def rateCard (B : FreqBox) (u r : ℝ) :=
  exp B.y * (u + r * B.h / B.len)

lemma rateCard_nonneg (B : FreqBox) {u : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    0 ≤ rateCard B u r :=
  mul_nonneg (exp_pos _).le
    (add_nonneg hu (div_nonneg (mul_nonneg hr B.pos.le) B.len_pos.le))

lemma price_le_rateCard {u H ρ : ℝ} (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (B : FreqBox)
    (hH : Generators s.K H) (hr : t.C * (s.deg : ℝ) ^ t.A * H ≤ r) :
    t.price s H B ρ u ≤ ρ * B.μ * rateCard B u r := by
  unfold rateCard
  rw [← mul_assoc, mul_assoc ρ]
  refine mul_le_mul (mul_le_mul_of_nonneg_left B.ν_le_μ_mul_exp hρ)
    (add_le_add le_rfl ?_) (add_nonneg hu (mul_nonneg B.pos.le (t.error_pos B hH).le))
    (mul_nonneg hρ (mul_nonneg B.μ_pos.le (exp_pos _).le))
  rw [Tariff.error, ← mul_div_assoc, mul_comm B.h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr B.pos.le) B.len_pos.le

namespace Fleet
attribute [local instance] world_good

variable (S : Fleet A t)
variable {W V : ℝ}

lemma base_cost (c : Coords σ) (B : FreqBox) (h : B.μ ≤ W) (hr : Priced t s r) :
    A.ht (S.base c W B s).ofDual ≤ ENNReal.ofReal (s.units c * B.μ * rateCard B W r) := by
  have hw := B.μ_pos.le.trans h
  obtain ⟨H, hH, hp⟩ := hr
  exact (ENNReal.ofReal_toReal (S.finite c hw B s)).ge.trans (ENNReal.ofReal_le_ofReal <|
    (S.cost c B h s hH).trans (price_le_rateCard hw (s.units_nonneg c) B hH hp))

lemma block_cost {B : FreqBox} {J : Mat c c} (h : B.μ ≤ W) (hv : W ≤ V)
    (hj : Moderate σ F J) (hi : Inj σ J) (hr : Priced t s r)
    {m : Mask c} (hm : Allowed σ F (V-W) (m.take J)) :
    A.ht (S.block W B s J m).ofDual ≤
      ENNReal.ofReal (size (S.block W B s J m) * rateCard B V r) := by
  rw [S.size_block h hj hi, S.block_eq (B.μ_pos.le.trans h) hv _ _ hm]
  exact (A.ht_pull_le _ _).trans (S.base_cost _ B (h.trans hv) hr)

section
variable [Fintype ι] {fee : ι → ℝ}

lemma step_allow (hl : l.Good F) (ha : a.OK W) {p : l.Labels} (hs : Solid a s p)
    (hc : l.Costs a fee) {z : ℝ} (hz : 0 ≤ z) (q : Step a z)
    {m : Mask c} (hm : m ≤ l.pick q.y) :
    Allowed σ F (∑ i, fee i) (m.take (l.basis p)) := by
  obtain ⟨g, hg, rfl⟩ := hs.example
  exact (l.allowed_take (a.labels g) _ _ (hc.2 g hg)).subrow
    (Mask.subrow_of_le (hm.trans (hl.pick_mono (q.reach ha hz))) _)

lemma step_cost (hl : l.Good F) (ha : a.OK W) {p : l.Labels} (hs : Solid a s p)
    (hc : l.Costs a fee) (hr : Priced t s r)
    {z : ℝ} (hz : 0 ≤ z) (q : Step a z) {m : Mask c} (hm : m ≤ l.pick q.y) :
    A.ht (S.block W q.B s (l.basis p) m).ofDual ≤
      ENNReal.ofReal (size (S.block W q.B s (l.basis p) m) * l.bill a W r fee) := by
  have hv : W ≤ W + ∑ i, fee i := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hc.1 i))
  refine (S.block_cost (q.usable ha hz) hv (hl.moderate p) (hl.inj p) hr
    (by simpa using step_allow hl ha hs hc hz q hm)).trans ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (size_nonneg _))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (q.u_le ha hz) hr.nonneg)
      a.B.len_pos.le)) (exp_pos _).le

theorem rate (hl : l.Good F) (ha : a.OK W) (hr : 0 ≤ r) (X : Chips a t r) (hc : l.Costs a fee) :
    A.Rate (S.score W a) (l.bill a W r fee) := by
  have nn : 0 ≤ l.bill a W r fee := rateCard_nonneg a.B
    (add_nonneg (a.B.μ_pos.le.trans ha.usable) (Finset.sum_nonneg (fun i _ => hc.1 i)))
    hr
  let := Fintype.ofFinite X.ι
  choose g hg using fun i => (X.σ i).colors_nonempty
  let p := fun i => a.labels (g i)
  have solid i : Solid a (X.σ i) (p i) :=
    ⟨X.sub _, fun _ h => X.label_eq h (hg i)⟩
  exact {
    nn := nn
    nonneg := Layout.simplex_nonneg _ _
    le := Layout.simplex_le_one _ _
    bound _ hz := S.strict_assembly X.σ p (A.assembly_ht nn) hl ha hz solid
      (fun _ => X.cover)
      (S.free_base c ha.usable _ (fun _ _ h => X.disj h))
      (fun _ _ => S.block_disjoint ha.usable (hl.moderate _) (hl.inj _) _ _)
      (fun i q _ => S.step_cost hl ha (solid i) hc (X.cheap i) hz q)
  }

end
end Fleet

/-! ## Finiteness without price constraints -/

lemma exists_chips (a : l.Pattern F) (t : Tariff) : ∃ r ≥ 0, Nonempty (Chips a t r) := by
  have h := Tariff.gens_spec F.toIntermediateField
  exact ⟨t.r (some F), (t.r_pos _).le, ⟨{
    ι := a.tint
    σ g := .single F g
    sub g := by simp [g.prop]
    label_eq := by
      intro _ _ _ h₁ h₂
      simp at h₁ h₂
      rw [h₁, h₂]
    cover {g} hg := ⟨⟨g, hg⟩, by simp⟩
    disj := fun {i j} hij => by
      simpa using Subtype.coe_injective.ne hij
    cheap _ := ⟨Tariff.gens F.toIntermediateField, h, le_rfl⟩
  }⟩⟩

lemma exists_fee (hl : l.Good F) (a : l.Pattern F) : ∃ fee, l.Costs a fee := by
  choose f hf using fun i g => (hl i).hm (a.paint i g) (Loom.reach (a.k i))
  choose r hr using fun i => Finite.exists_le (f i)
  exact ⟨fun i => max 0 (r i), fun _ => le_max_left ..,
    fun _ _ i => (hf _ _).mono ((hr i _).trans (le_max_right ..))⟩

lemma Fleet.exists_rate [Fintype ι] (S : Fleet A t)
    {W : ℝ} (hl : l.Good F) (ha : a.OK W) :
    ∃ R, A.Rate (S.score W a) R := by
  obtain ⟨_, hr, ⟨X⟩⟩ := exists_chips a t
  obtain ⟨_, hc⟩ := exists_fee hl a
  exact ⟨_, S.rate hl ha hr X hc⟩

end BSD.H.Slot

end OAI.NumberTheory.BirchSwinnertonDyer
