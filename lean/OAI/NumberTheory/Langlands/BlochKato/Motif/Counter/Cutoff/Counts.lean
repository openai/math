module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Clamps
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Drop

/-!
# Clamp totals

Size limits on the clamps suffice once we have a lower pool rank.
Integrate scalar tariff in a single lane to get size limits of stack
and hood. Then pass the rank inequalities to the limit, using tender
for the middle term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet _root_.Filter
open scoped Topology

namespace Cutoff

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space}
variable {T : Stage G J S} {k : J}
  {M : Motif G (Cut S)} {s : Set Wire} {Q : Chart G J} {H : Cut S}
  {D : T.slots.Divisor}
local notation "A" => T.slots
variable {i : J} {z : Profile G}

/-- Square kernel size convergence. -/
def Tends (s : Set Wire) (B : Slots G J S) (Q : Chart G J) (i : J) (z : Profile G)
    (x : Pack → Cut S) (v : ℝ) : Prop :=
  Tendsto (fun p => (box B Q p).size (kern B Q i z p (x p))) (wide s Q) (𝓝 v)

variable (h : Cutoff T k M s Q H D i z)
include h
local notation:max "X" p:max => M.square A (Pack.chart p) Q H
local notation:max "Y" p:max => shelf A Q p D M.cap
local notation "K" => kern A Q i z
local notation "U" => pool M A Q i z
local notation "I" => box A Q
local notation "Lim" => Tends s A Q i z

private lemma blend_limit (l) (x : Pack → (M.lane l).I → Cut S)
    (w : ∀ p j, Within p Q (x p j)) {v : (M.lane l).I → ℝ}
    (t : ∀ j, Lim (fun p => x p j) (v j)) :
    Lim (fun p => mix (M.lane l) (x p)) (∑ j, (M.lane l).weight j * v j) := by
  unfold Tends at *
  refine (tendsto_finsetSum Finset.univ (fun j _ =>
    (t j).const_mul ((M.lane l).weight j))).congr' ?_
  filter_upwards [locations s Q] with p hp
  exact (mix_inf_size (h.req.partition l) (I p) (fun j => h.sep₂ hp l (w p j))
    (h.sep₂ hp l (within_row p (h.scene.mobile.supports_slot Q _)))).symm

variable [T.slots.DivisorLaws] [T.slots.DetectionLaws] [NoMinOrder J]

lemma shelf_limit {f} (g : Valid M f) :
    Lim (fun p => shelf A Q p D f) (z.mass * f.V) :=
  h.tariff s h.clear _ g.pos g.compact (by linarith [h.room, Age.H_mono g.le])

lemma edge_limit {f} (g : Valid M f) :
    Lim (fun p => edge A Q p f) (z.mass * f.V) := by
  obtain ⟨E, e, b, cl⟩ := blank h.scene
  have t := h.tariff s (Q := Q) (z := z) (cl i) _ g.pos g.compact
    (by linarith [h.room, Age.H_mono g.le, D.nonneg])
  simp_rw [shelf_blank h.scene.mds _ (b Q)] at t
  exact t

lemma stack_limit (l) :
    Lim (fun p => stack M A Q p l) (z.mass * (M.lane l).mean.V) := by
  have e := h.blend_limit l (fun p j => edge A Q p ((M.lane l).f j))
    (fun _ _ => within_edge h.scene.mobile Q _ _) (fun j => h.edge_limit (h.lane l j))
  simp_rw [mul_left_comm ((M.lane l).weight _), ← Finset.mul_sum] at e
  simp_rw [Lane.mean, map_sum, map_smul, smul_eq_mul]
  exact e

lemma hood_limit (l) :
    Lim (fun p => hood M A Q p D l) (z.mass *
      (M.cap.V - (M.lane l).cap.V + (M.lane l).mean.V)) := by
  have e := h.blend_limit l (fun p j => shelf A Q p D (high M l j))
    (fun _ _ => within_shelf h.scene.mobile Q _ D _) (fun j => h.shelf_limit (h.top_high l j))
  simp_rw [mul_left_comm ((M.lane l).weight _), ← Finset.mul_sum] at e
  have av : (∑ j, (M.lane l).weight j * (high M l j).V) =
      M.cap.V - (M.lane l).cap.V + (M.lane l).mean.V := by
    simp_rw [high, map_add, map_sub, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, (h.req.partition l).total, one_mul]
    simp_rw [Lane.mean, map_sum, map_smul, smul_eq_mul]
  rw [← av]
  exact e

lemma lossless {η ε} (g : Samples M A z η) (he : η < ε) (pos : 0 < z.mass)
    (B : T.slots.Divisor) (clear : ClearOf B i) :
    ∀ᶠ p in wide s Q,
      (I p).size (X p ⊓ stamp A Q i z p (B p.chart)) ≤ ε * z.mass := by
  have t := h.shelf_limit h.cap
  unfold Tends at t
  have e : z.mass * M.cap.V < ε * z.mass + z.mass * (M.cap.V - η) := by
    linarith [mul_pos pos (sub_pos.mpr he)]
  filter_upwards [t.eventually (gt_mem_nhds e),
    g.loss h.scene.toGenerated h.margin_z.le s B clear] with p pr loss
  have a : (I p).size (K p (Y p)) ≤ _ := le_of_lt pr
  have b := loss _ (h.pool_total i z)
  refine le_trans ?_ (b.trans (by linarith))
  exact (I p).size_mono (le_inf
    (le_inf (le_trans inf_le_left h.square_total)
      (le_trans inf_le_right (stamp_le h.scene.mds Q i z (B.has p.chart))))
    inf_le_right)

lemma price [MatchPricing] [T2Space G] [SecondCountableTopology G]
    {η ε} (g : Samples M A z η) (he : η ≤ ε) (hn : Fintype.card M.ι * η ≤ ε) :
    |M.fee T k Q H - M.fee T k Q (H ⊔ crop A Q i z) - z.mass * M.mean.V| ≤ ε * z.mass := by
  let := wide_ne h.req.local_ Q
  let r := z.mass * (M.cap.V - η)
  have rp : ∀ᶠ p in wide s Q, r ≤ (I p).size (U p) :=
    g.rank h.scene.toGenerated h.margin_z.le i s
  have t := h.shelf_limit h.cap
  have l := h.stack_limit
  have w := h.hood_limit
  have c (j) := h.edge_limit (h.lane_cap j)
  unfold Tends at t l w c
  have m : (∑ j, (M.lane j).mean.V) = M.mean.V := by rw [Motif.mean, map_sum]
  have d : (∑ j, (M.lane j).cap.V) = M.cap.V := by rw [Motif.cap, map_sum]
  rw [abs_le]
  constructor
  · have a := ((tendsto_finsetSum Finset.univ (fun j _ => l j)).sub
      (tendsto_finsetSum Finset.univ (fun j _ => c j))).add_const r
    have b := le_of_tendsto_of_tendsto a h.tender (by
      filter_upwards [rp] with p hp
      exact le_trans (add_le_add le_rfl hp) (h.clamp_below i z))
    rw [← Finset.mul_sum, ← Finset.mul_sum, m, d] at b
    dsimp [r] at b
    linarith only [b, mul_le_mul_of_nonneg_left he z.mass_nonneg]
  · have a := t.add (tendsto_finsetSum Finset.univ (fun j _ => (w j).sub_const r))
    have b := le_of_tendsto_of_tendsto h.tender a (by
      filter_upwards [rp, locations s Q] with p hp loc
      exact (h.clamp_above i z loc).trans
        (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => sub_le_sub_left hp _)))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, m, d, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at b
    dsimp [r] at b
    linarith only [b, mul_le_mul_of_nonneg_left hn z.mass_nonneg]

end Cutoff

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
