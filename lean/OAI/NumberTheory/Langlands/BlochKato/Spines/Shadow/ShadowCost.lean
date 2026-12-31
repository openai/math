module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow.ShadowEngine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.CutWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact

/-!
# The last-layer cap via column pricing

Let X be flat in a paid observation W and disjoint from probe rectangle
R (area r m with m the probe mass, r the horizontal rank).
Enclose R by a proxy U, with rank ≤ r m + o(m)
and height ≤ r m p.size + o(m). Thus the generic intersection X∩U
costs only o(m) in rank. To bound observed intersection, we must
also pay the observation bonus. But the column lower bound means height
drops by at most m X.rk + o(m) when joining U with X.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}
variable {T : Stage G ℝ S} {p : Pack} {W : S.Window}
    {B : ℝ → Cut S} {D : ℝ → Cut W.dst}


open Filter
open scoped Topology

/-- We use the payment for joining with a flat cut. -/
def Reward (T : Stage G ℝ S) (W : S.Window) : Prop :=
  ∀ X U, (T.gauge 0).Flat X →
    (T.gauge 0).cut (X ⊔ U) + ENNReal.ofReal (W.cutBonus X U) ≤ (T.gauge 0).cut U

/-- Outer proxy for the probe. -/
def Cover (T : Stage G ℝ S) (p : Pack) (A : Cut S) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t in thin (1 : TimeGroup G), ∃ U, probe T p t ≤ U ∧ U.Bare ∧
    Apart A U ∧ U.rk ≤ t.mass * (1 + δ) ∧
    (T.gauge 0).cut U ≤ ENNReal.ofReal (t.mass * (p.size + δ))


lemma bonus_bound (pay : Reward T W) {X U R : Cut S} (hx : (T.gauge 0).Flat X)
    (inc : R ≤ U) (dis : X ⊓ R = ⊥)
    {upper lower : ℝ} (nn : 0 ≤ upper)
    (hi : (T.gauge 0).cut U ≤ ENNReal.ofReal upper)
    (lo : ENNReal.ofReal lower ≤ (T.gauge 0).cut (X ⊔ U)) :
    (W.cut R ⊓ W.cut X).rk ≤ upper - lower + W.scale * (U.rk - R.rk) := by
  have w : lower + W.cutBonus X U ≤ upper := by
    apply (ENNReal.ofReal_le_ofReal_iff nn).mp
    exact (ENNReal.ofReal_add_le ..).trans ((add_le_add_left lo _).trans ((pay X U hx).trans hi))
  have ex : (X ⊓ U).rk ≤ U.rk - R.rk := by
    have le := Cut.rk_mono (sup_le_sup le_rfl inc : X ⊔ R ≤ X ⊔ U)
    rw [Cut.rk_sup, Cut.rk_sup, dis, Cut.rk_bot] at le
    linarith
  rw [inf_comm]
  apply (Cut.rk_mono (inf_le_inf le_rfl (W.cut_mono inc))).trans
  change lower + ((W.cut X ⊓ W.cut U).rk - (W.cut (X ⊓ U)).rk) ≤ upper at w
  rw [W.rk_cut] at w
  linarith only [w,mul_le_mul_of_nonneg_left ex W.nonneg]

private def estimate (r x n s δ m u : ℝ) :=
  r * (n + δ) - u * (n*r - (x + r * (m * (1+δ)))) + s * (r * δ)

variable [T2Space G] [SecondCountableTopology G]

private theorem once [ColumnLaw] (pay : Reward T W)
    {A U X} (hx : (T.gauge 0).Flat X) (a : (T.gauge 0).Flat A) (ha : Apart A p.wire)
    {t} {δ : ℝ} (hd : 0 < δ) (inc : probe T p t ≤ U) (bu : U.Bare) (hu : Apart A U)
    (rk : U.rk ≤ t.mass * (1+δ))
    (hi : (T.gauge 0).cut U ≤ ENNReal.ofReal (t.mass * (p.size+δ)))
    (rkR : (A ⊗ᵤ probe T p t).rk = A.rk * t.mass)
    (dis : X ⊓ A ⊗ᵤ probe T p t = ⊥) :
    (W.cut (A ⊗ᵤ probe T p t) ⊓ W.cut X).rk ≤
      estimate A.rk X.rk p.size W.scale δ t.mass (t.profile.moment / t.mass) * t.mass := by
  have rk' : (A ⊗ᵤ U).rk ≤ A.rk * (t.mass * (1+δ)) := by
    rw [Cut.rk_tensor bu hu.symm]
    exact mul_le_mul_of_nonneg_left rk A.rk_nonneg
  refine (bonus_bound pay hx (Cut.tensor_mono le_rfl inc) dis
    (mul_nonneg A.rk_nonneg (mul_nonneg t.mass_pos.le (add_nonneg p.size_pos.le hd.le))) ?_
    (lower := t.profile.moment * (p.size*A.rk-(X.rk + A.rk * (t.mass * (1+δ))))) ?_).trans ?_
  · rw [Cut.tensor_comm, ENNReal.ofReal_mul A.rk_nonneg]
    exact ((T.gauge 0).tensor_le_of_flat hu.symm a).trans (mul_le_mul' le_rfl hi)
  · apply le_trans _ (ColumnLaw.lower T a ha.symm t.jordan_profile _)
    · apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
        ((Cut.rk_sup_le ..).trans (add_le_add le_rfl rk'))) t.profile.moment_nonneg
    · rw [Cut.tensor_comm]
      exact (Cut.tensor_mono le_rfl inc).trans le_sup_right
  · rw [rkR]
    refine (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub rk' le_rfl) W.nonneg)).trans ?_
    apply le_of_eq
    have := t.mass_pos.ne'
    unfold estimate
    field_simp
    ring

theorem cap [ColumnLaw] (pay : Reward T W) {A} (cover : Cover T p A)
    (a : (T.gauge 0).Flat A) (ha : Apart A p.wire)
    {X} (hx : (T.gauge 0).Flat X)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in thin (1 : TimeGroup G),
      (A ⊗ᵤ probe T p t).rk = A.rk * t.mass →
      X ⊓ A ⊗ᵤ probe T p t = ⊥ →
      (W.cut (A ⊗ᵤ probe T p t) ⊓ W.cut X).rk ≤ (X.rk + ε) * t.mass := by
  let F := estimate A.rk X.rk p.size W.scale
  have lim : Tendsto (fun δ => F δ 0 1) (𝓝[>] 0) (𝓝 (F 0 0 1)) := by
    unfold F estimate
    exact (by fun_prop : ContinuousAt _ _).mono_left nhdsWithin_le_nhds
  have z : F 0 0 1 < X.rk + ε := by dsimp [F,estimate]; linarith
  obtain ⟨δ,hd,pos⟩ := ((lim.eventually (gt_mem_nhds z)).and self_mem_nhdsWithin).exists
  have ct : Continuous (fun x : ℝ × ℝ => F δ x.1 x.2) := by unfold F estimate; fun_prop
  have moment : Tendsto (fun t : Strip G => t.profile.moment / t.mass) (thin 1) (𝓝 1) := by
    simpa using Strip.tendsto_moment_div_mass (1 : TimeGroup G)
  have b := (ct.tendsto (0,1)).comp ((Strip.tendsto_mass_thin _).prodMk_nhds moment)
  filter_upwards [cover δ pos, b.eventually (gt_mem_nhds hd)] with t ht hb
  obtain ⟨U,i,u,h,r,c⟩ := ht
  intro rk dis
  exact (once pay hx a ha pos i u h r c rk dis).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hb) t.mass_pos.le)

omit [T2Space G] [SecondCountableTopology G] in
lemma tiny_rank (h : T.slots.Scene) (p : Pack) :
    ∀ᶠ t in thin (1 : TimeGroup G), (probe T p t).rk = t.mass := by
  filter_upwards [((Strip.tendsto_mass_thin _).eventually (gt_mem_nhds p.size_pos))] with t ht
  rw [probe,h.mds.rk_atPack,MP.mass_single]
  exact min_eq_right ht.le

omit [T2Space G] [SecondCountableTopology G] in
lemma probe_supp (h : T.slots.Scene) (p : Pack) (t : Strip G) :
    Supports {p.wire} (probe T p t) := by
  rw [probe,← T.slots.slot_chart]
  exact h.mobile.supports_slot p.chart _

omit [T2Space G] [SecondCountableTopology G] in
lemma probe_bare (h : T.slots.Scene) (p : Pack) (t : Strip G) :
    (probe T p t).Bare := by
  rw [probe,← T.slots.slot_chart]
  exact (T.slots.bare_obj _).has (h.mds.has_slot ..)

omit [T2Space G] [SecondCountableTopology G] in
lemma tiny_miss (h : T.slots.Scene) {D : T.slots.Divisor} (active : D.Onto 0) (hw : D.deg < p.size) :
    ∀ᶠ t in thin (1 : TimeGroup G), D p.chart ⊓ probe T p t = ⊥ := by
  filter_upwards [(Strip.tendsto_mass_thin _).eventually (gt_mem_nhds (sub_pos.mpr hw))] with t ht
  rw [probe,← T.slots.slot_chart,(active.clean h.mds _).inf h.mds]
  · symm
    apply Cut.eq_of_le_of_rk_ge bot_le
    simp [T.slots.obj_lo, h.mds.rk_atPack,p.size_pos.le]
  · rw [Chart.width_cut, Chart.width_chart, MP.mass_single]
    exact le_sub_comm.mp ht.le

open scoped Pointwise in
theorem cap_active [ColumnLaw] (pay : Reward T W) {A} (cover : Cover T p A)
    (a : (T.gauge 0).Flat A) (ha : Apart A p.wire) (h : T.slots.Scene)
    {D : T.slots.Divisor} (active : D.Onto 0) (hw : D.deg < p.size)
    {X} (hx : (T.gauge 0).Flat X) (le : X ≤ A ⊗ᵤ D p.chart) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in thin (1 : TimeGroup G),
      (W.cut (A ⊗ᵤ probe T p t) ⊓ W.cut X).rk ≤ (X.rk + ε) * (probe T p t).rk := by
  filter_upwards [cap pay cover a ha hx he,tiny_rank h p,tiny_miss h active hw] with t ht rk miss
  have a₁ : Apart A ({p.wire} : Set Wire) := by simpa [apart_singleton]
  have d := a₁.of_support (.singleton _) (probe_supp h p t)
  have d' := a₁.of_support (.singleton _) (D.supports p.chart)
  rw [rk]
  apply ht
  · rw [Cut.rk_tensor (probe_bare h _ _) d.symm,rk]
  · refine le_bot_iff.mp ((inf_le_inf le le_rfl).trans ?_)
    rw [← Cut.tensor_inf ((T.slots.bare_obj _).has (D.has _)) (probe_bare h _ _) d' d,
      miss,Cut.tensor_bot]

end OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow
