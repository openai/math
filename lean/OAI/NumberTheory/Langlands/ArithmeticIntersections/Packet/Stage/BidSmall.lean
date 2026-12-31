module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DarbouxUpper
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RentLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Upper bounds at small ages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Stage

variable (T : Stage G ι S) (p : Pack) (j : ι)

private theorem act_mds : T.slots.MDS := T.mds

private def act (f : Profile G) := T.slots.atPack p (.single j f)

private theorem thin_bid (ps : p.size = 1) {c : Cell G} (g : T.good p 1 c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in c.tiny, ∀ d ∈ Icc (0 : ℝ) 1,
      (T.gauge j).bid d (T.act p j s.profile) ≤
        s.profile.moment + (d + ε) * s.mass := by
  filter_upwards [T.rent.quote p c g (half_pos he)] with s a d hd
  obtain ⟨U, q⟩ := a j
  have inc : T.act p j s.profile ≤ U := q.inclusion trivial
  have rk : U.rk ≤ s.mass + ε / 2 * s.mass := by
    have k : (T.act p j s.profile).rk ≤ s.mass := by
      rw [act, T.act_mds.rk_atPack, MP.mass_single]
      exact min_le_right ..
    have e : dist (T.act p j s.profile) U ≤ ε / 2 * s.mass := q.dist_le
    rw [Cut.dist_of_le inc] at e
    linarith
  refine ((T.gauge j).bid_le hd.1 inc q.paid).trans ?_
  have a : ((T.gauge j).cut U).toReal ≤ s.profile.moment + ε / 2 * s.mass := by
    have a := q.cash_le
    rw [ps, one_mul] at a
    exact a
  have e := mul_le_mul_of_nonneg_left rk hd.1
  linarith [mul_le_mul_of_nonneg_right hd.2 (mul_nonneg (half_pos he).le s.mass_pos.le)]

private theorem small_strip (ps : p.size = 1) (s : Strip G) (g : T.good p 1 s.cell)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ Icc (0 : ℝ) 1,
      (T.gauge j).bid d (T.act p j (t.toNNReal • s.profile)) ≤
        t * (s.profile.moment + (d + ε) * s.profile.mass) := by
  obtain ⟨δ, hd, u⟩ := Cell.eventually_tiny.mp (T.thin_bid p j ps g he)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd s.pos)] with t ht d dw
  let v : Strip G := ⟨s.cell, t * s.age, mul_pos ht.1 s.pos⟩
  have eq : v.profile = t.toNNReal • s.profile := by
    ext x
    rw [Profile.smul_apply, Real.coe_toNNReal _ ht.1.le, Strip.profile_apply, Strip.profile_apply]
    simp only [v]
    by_cases hx : x ∈ s.cell.set <;> simp [hx]
  have a := u v.age v.pos ((lt_div_iff₀ s.pos).mp ht.2) d dw
  change (T.gauge j).bid _ (T.act p j v.profile) ≤ v.profile.moment + _ * v.profile.mass at a
  rw [eq, Profile.moment_smul, Profile.mass_smul, Real.coe_toNNReal _ ht.1.le] at a
  exact a.trans (le_of_eq (by ring))

private theorem act_sup (f g : Profile G) :
    T.act p j (f ⊔ g) = T.act p j f ⊔ T.act p j g := by
  rw [act, MP.single_sup]
  exact (T.act_mds.atPack_interp p).sup ..

private theorem act_ae {f g : Profile G} (e : f.toFun ≤ᵐ[kappa G] g.toFun) :
    T.act p j f ≤ T.act p j g := by
  rw [← sup_eq_right, ← T.act_sup]
  have a := (T.act_mds.atPack_interp p).dist_le (.single j (f ⊔ g)) (.single j g)
  have k : dist (f ⊔ g) g = 0 := by
    rw [Profile.dist_eq_zero_iff]
    exact e.mono fun _ h => sup_eq_right.mpr h
  rw [one_mul, MP.dist_single, k, dist_le_zero] at a
  exact a

private theorem group_bid (t : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) {κ : Type} (s : Finset κ)
    (f : κ → Profile G) :
    (T.gauge j).bid d (T.act p j (t • s.sup f)) ≤
      ∑ i ∈ s, (T.gauge j).bid d (T.act p j (t • f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty, show (⊥ : Profile G) = 0 from rfl, smul_zero,
      act, Finsupp.single_zero, T.act_mds.atPack_zero,
      (T.gauge j).bid_flat hd (T.gauge j).flat_bot, Cut.rk_bot, mul_zero]
  | @insert i s h ih =>
    have k : t • (f i ⊔ s.sup f) = t • f i ⊔ t • s.sup f := by
      ext
      exact mul_max_of_nonneg _ _ t.coe_nonneg
    rw [Finset.sum_insert h, Finset.sup_insert, k, act_sup]
    exact ((le_add_of_nonneg_right ((T.gauge j).bid_nonneg)).trans
      ((T.gauge j).bid_submod hd ..)).trans (add_le_add le_rfl ih)

theorem bid_small [SecondCountableTopology G] [T2Space G]
    (ps : p.size = 1) {f : Profile G} (hf : f.Jordan) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ Icc (0 : ℝ) 1,
      (T.gauge j).bid d (T.slots.atPack p (.single j (t.toNNReal • f))) ≤
        t * (f.moment + d * f.mass + ε) := by
  have a : 0 < ε / 3 := by positivity
  obtain ⟨B, g, le, mass, mo⟩ := StripPack.exists_upper hf (T.fine p 1) a
  let δ := ε / 3 / (B.profile.mass + 1)
  have k := B.profile.mass_nonneg
  have hd : 0 < δ := by positivity
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.mpr
    (fun i => T.small_strip p j ps (B.strip i) (g i).1 hd)] with t ht b d dw
  calc
    _ ≤ (T.gauge j).bid d (T.act p j (t.toNNReal • B.profile)) := by
      apply (T.gauge j).bid_mono d
      change T.act p j _ ≤ _
      exact T.act_ae p j (le.mono fun _ h => mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ t * (B.profile.moment + (d + δ) * B.profile.mass) := by
      rw [B.moment_profile, B.mass_profile, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum, B.profile_eq_sup]
      exact (T.group_bid p j _ dw.1 _ _).trans (Finset.sum_le_sum fun i _ => b i d dw)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt ht)
      have e : δ * (B.profile.mass + 1) = ε / 3 := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left mass.le dw.1, mul_le_mul_of_nonneg_right dw.2 a.le]

end Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
