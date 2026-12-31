module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Axial.Cell

/-!
# Grading one axis

Pass a side test to the graded cells, using the grading inequality on a
tilted degree. At the chain point the potential and metric formulas are
exact.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Axial

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {n : ℕ} (C : FlagChain L n) {s : Fin n → ℝ}

lemma mass_split (x : Score2 L) :
    dist x 0 ^ 2 = ∑ i, dist (x.slice2 (C.le i)) 0 ^ 2 := by
  simp only [← pairing_self, Score2.pairing_eq]
  exact C.pair_self_sum_slice x

lemma point_norm (hs : Antitone s) :
    dist (C.point s) 0 ^ 2 =
      ∑ i, dist (Score2.constant (L := RankIcc (C.le i)) (s i)) 0 ^ 2 := by
  rw [mass_split C]
  simp only [C.slice2_point hs]

lemma point_dist (hs : Antitone s) (x : Score2 L) :
    dist x (C.point s) ^ 2 = ∑ i, dist (x.slice2 (C.le i)) (.constant (s i)) ^ 2 := by
  rw [dist_comm, C.dist_sq_point_left x hs]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_comm]

lemma point_pair (hs : Antitone s) (x : Score2 L) :
    pairing (C.point s) x = ∑ i, pairing (.constant (s i)) (x.slice2 (C.le i)) := by
  rw [Score2.pairing_eq, C.pair_point_left x hs]
  exact Finset.sum_congr rfl fun i _ => by rw [pairing_comm, pair_const, mul_comm]; rfl

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
variable {D E : Degree L}

set_option backward.isDefEq.respectTransparency.types false in
lemma point_val (hc : ∀ i, D.Regular (C.cut i)) (hs : Antitone s) :
    D.potential (C.point s) = ∑ i, (D.slice' (C.le i)).potential (.constant (s i)) := by
  rw [(D.gf (hc 0).hn_l2 C).point_val (fun i => (hc i).finite) hs]
  exact Finset.sum_congr rfl fun i _ => (val ((hc _).hn_slice (hc _) (C.le i)) _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma point_joint (hd : ∀ i, D.Regular (C.cut i)) (he : ∀ i, E.Regular (C.cut i))
    (hs : Antitone s) {a b} (ha : 0 < a) (hb : 0 < b) (τ) (x : Score2 L) :
    Guard.joint (D.pairWith E) a b τ x (C.point s) =
      ∑ i, Guard.joint ((D.slice' (C.le i)).pairWith (E.slice' (C.le i))) a b τ
        (x.slice2 (C.le i)) (.constant (s i)) := by
  simp only [Guard.joint, DegreePair.mix_apply _ ha hb, Degree.pairWith_h, Degree.pairWith_v]
  rw [point_val C hd hs, point_val C he hs, point_norm C hs, point_dist C hs]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

omit [Degree.EnergyAPI] in
private lemma side_eq (h : D.hn.L2) {a} (ha : 0 < a) (u) (x z : Score2 L)
    {p} (hp : p ∈ D.potential.dom) :
    Guard.side D.potential a u x z p =
      a * (D + (x.scale a⁻¹).degree).potential p - a * u * pairing z p -
      (dist x 0 ^ 2 + dist p 0 ^ 2) / 2 := by
  rw [Guard.side, dist_sq_eq, (D.pf h).tilt_val _ hp, Score2.toScore_scale,

    Score.scale_pair _ _ (inv_pos.mpr ha).le, ← Score2.pairing_eq]
  field_simp
  ring

lemma side_le (hc : ∀ i, D.Regular (C.cut i)) (hs : Antitone s)
    {a} (ha : 0 < a) (u) (x : Score2 L) {p} (hp : p ∈ D.potential.dom) :
    Guard.side D.potential a u x (C.point s) p ≤
      ∑ i, Guard.side (D.slice' (C.le i)).potential a u
        (x.slice2 (C.le i)) (.constant (s i)) (p.slice2 (C.le i)) := by
  have h := (hc 0).hn_l2
  rw [side_eq h ha _ _ _ hp, point_pair C hs, mass_split C x, mass_split C p]
  apply le_trans (sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left
    ((Degree.gf _ ((D.pf h).tilt_l2 _) C).grade_le
      (fun i => (D.regular_tilt h _ _).mpr (hc i))
      (by rwa [(D.pf h).tilt_dom]))
    ha.le) _) _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (D.slice' (C.le i)).hn.L2 := (hc _).hn_slice (hc _) _
  rw [side_eq hi ha _ _ _ ((D.gf h C).grade_mem hc hp i),
    D.slice_tilt (C.le i) (hc _).finite (hc _).finite,
    Score2.toScore_scale, Augment.slice_scale _ _ (inv_pos.mpr ha).le]
  exact le_rfl
