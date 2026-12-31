module

public import OAI.NumberTheory.Langlands.FlagDegree.FlagBounds
public import OAI.NumberTheory.Langlands.LovaszConcave
public import OAI.Combinatorics.Langlands.BoundedValuation
public import OAI.NumberTheory.Langlands.Degree.HN2

/-!
# Every flag degree is the Lovász extension of its restriction

Including energy finiteness, maximization and density transfer.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

private theorem realized_upper {d : Score L → EReal}
    (usc : ∀ {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
      {x : Score2 L} {y : ℝ → Score2 L} {B : ℝ},
      (∀ i, (y i).InRange 0 B) → x.InRange 0 B → Tendsto y l (𝓝 x) →
      limsup (fun i => d (y i)) l ≤ d x)
    {G : Grid ℝ L} {F f} (rf : G.Realizes F f)
    {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
    {Y : ℝ → Score L} {g : ℝ → ℝ → ℝ} (rY : ∀ i, G.Realizes (Y i) (g i))
    (hp : ∀ t, Tendsto (fun i => g i t) l (𝓝 (f t))) {B : ℝ}
    (hb : ∀ i, (Y i).InRange 0 B) {c} (hc : d F < c) :
    ∀ᶠ i in l, d (Y i) < c := by
  have hf : F.InRange 0 B := rf.mem_Icc_of_tendsto
    (G.realizes_constant _) (G.realizes_constant _) rY (ae_of_all _ hp) hb
  have lim : Tendsto (fun i => (⟨Y i, (hb i).l2⟩ : Score2 L)) l (𝓝 ⟨F, hf.l2⟩) :=
    rf.tendsto_of_mem_Icc (A := .constant 0) (B := .constant B)
      (G.realizes_constant _) (G.realizes_constant _) rY (ae_of_all _ hp) hb
  exact eventually_lt_of_limsup_lt ((usc hb hf lim).trans_lt hc)

attribute [local irreducible] Degree.lovasz

theorem Degree.isFlagValuation (D : Degree L) :
    IsFlagValuation D.total D.lovasz where
  scale _ _ := D.lovasz_scale _
  shift h := D.lovasz_addConst (D.admissible_of_bounded h)
  add_le h g := D.lovasz_superadd h g
  split {F} h r := by
    have hr := Score.bounded_constant (L := L) r
    rw [D.lovasz_addConst (D.admissible_of_bounded (h.sup hr)),
      ←add_assoc, neg_mul, EReal.coe_neg, ←sub_eq_add_neg, EReal.le_sub_iff_add_le
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← D.lovasz_constant, add_comm (D.lovasz (_ ⊓ _))]
    exact D.lovasz_supermod_bounded h hr
  upper rf := realized_upper (fun hb hx => D.limsup_lovasz_le_of_inRange hb hx) rf

namespace FlagDegree

variable (d : FlagDegree L)

open Classical in
private def s (F : Score L) : EReal := if h : F.L2 then d ⟨F, h⟩ else ⊥

private theorem s_eq {F : Score L} (h : F.L2) : d.s F = d ⟨F, h⟩ := dite_eq_left h

private theorem s2 (x : Score2 L) : d.s x = d x := d.s_eq x.l2

private theorem valuation : IsFlagValuation d.total d.s where
  scale h r hr := by
    rw [d.s_eq (h.l2.scale r), d.s_eq h.l2, ← d.scale _ hr]
    rfl
  shift h r := by
    rw [d.s_eq (h.l2.addConst r), d.s_eq h.l2, ← d.addConst]
    rfl
  add_le h g := by
    rw [d.s_eq (h.l2.add g.l2), d.s_eq h.l2, d.s_eq g.l2]
    exact d.superadd ..
  split h r := by
    have hr := (Score.bounded_constant (L := L) r).l2
    rw [d.s_eq h.l2, d.s_eq (h.l2.inf hr), d.s_eq ((h.l2.sup hr).addConst _)]
    exact d.le_split ..
  upper rf := realized_upper (fun _ _ h => by
    simp_rw [d.s2]
    exact (limsup_le_iff).mpr fun _ hr => h.eventually (d.usc _ _ hr)
    ) rf

theorem lovasz_degree_of_bounded (x : Score2 L) (hx : x.Bounded) :
    d.degree.lovasz x = d x := by
  have v := d.degree.isFlagValuation
  rw [degree_total] at v
  rw [← d.s2]
  refine v.eq_of_ind d.valuation (fun z => ?_) hx
  rw [Degree.lovasz_ind, d.degree_apply]
  exact (d.s2 (.ind z)).symm

theorem degree_hn_l2 : d.degree.hn.L2 := by
  obtain ⟨C, hC, h⟩ := d.linear_bound
  refine ((d.degree.linear_iff hC.le).mp (fun F hF => ?_)).1
  exact (d.lovasz_degree_of_bounded ⟨F, hF.l2⟩ hF).trans_le (h _)

/-- Layer formula. -/
theorem lovasz_degree (x : Score2 L) : d.degree.lovasz x = d x := by
  refine tendsto_nhds_unique ?_ (d.tendsto_clip x tendsto_neg_atTop_atBot tendsto_id)
  have t := (d.degree.flagDegree d.degree_hn_l2).tendsto_clip x
    tendsto_neg_atTop_atBot tendsto_id
  simp only [Degree.flagDegree_apply] at t
  exact t.congr (fun _ => d.lovasz_degree_of_bounded _ (x.bounded_clip ..))

theorem dense_ind [MetricSpace L] [RankMetric L] (h : Dense {x | d x ≠ ⊥}) :
    Dense {a | d (.ind a) ≠ ⊥} := by
  simp_rw [← d.degree_apply]
  exact d.degree.dense_of_dense_lovasz (by simp_rw [d.lovasz_degree]; exact h)

theorem le_pair (x : Score2 L) : d x ≤ ↑(d.degree.hn.pair x) :=
  (d.lovasz_degree x).symm.trans_le (d.degree.lovasz_le_pair d.degree_hn_l2 x.l2)

theorem val_hn2 :
    d d.degree.hn2 = ↑(d.degree.hn.pair d.degree.hn) := by
  rw [← lovasz_degree, d.degree.hn2_eq d.degree_hn_l2, d.degree.lovasz_hn d.degree_hn_l2]

theorem optimal_gap (x : Score2 L) :
    d x - ↑(dist x 0 ^ 2 / 2 : ℝ) ≤
      d d.degree.hn2 - ↑(dist d.degree.hn2 0 ^ 2 / 2 : ℝ) -
        ↑(dist x d.degree.hn2 ^ 2 / 2 : ℝ) := by
  rw [val_hn2, dist_comm x d.degree.hn2, Score2.dist_eq, Score2.dist_eq, Score2.dist_eq,
    d.degree.hn2_eq d.degree_hn_l2, Score2.toScore_zero, Score.d2_zero_sq, Score.d2_zero_sq,
    Score.d2_sq d.degree_hn_l2 x.l2]
  have h := d.le_pair x
  refine le_trans (show _ ≤ ↑(d.degree.hn.pair x) - ↑(x.pair x / 2) from add_le_add h le_rfl) ?_
  simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

theorem optimal (x : Score2 L) :
    d x - ↑(dist x 0 ^ 2 / 2 : ℝ) ≤
      d d.degree.hn2 - ↑(dist d.degree.hn2 0 ^ 2 / 2 : ℝ) := by
  refine (d.optimal_gap x).trans ?_
  rw [sub_eq_add_neg (_ - _)]
  apply add_le_of_nonpos_right
  rw [← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact neg_nonpos.mpr (by positivity)

end FlagDegree
end OAI.NumberTheory.Langlands
