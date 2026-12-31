module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharOperator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Rect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQCharBase

-- internal

/-!
# Energy flux zero estimate for use in constraint propagation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char

set_option autoImplicit false

public section
noncomputable section

open Set

variable {a b : Shell → ℝ} {q : Fin 3 → Shell → ℝ}

/-- Zero from zero incoming flux on a rectangle. -/
theorem flux_zero_rect {R : Rect} (hR : R.Ok)
    (ha : COn 1 a (tube R.region))
    (hb : COn 1 b (tube R.region))
    (hq : ∀ i, COn 1 (q i) (tube R.region))
    (hn : ∀ x ∈ tube R.region, 0 ≤ a x ∧ 0 ≤ b x)
    {C : ℝ}
    (hdiv : ∀ x ∈ tube R.region,
      |du a x - dy b x + ∑ i, dang i (q i) x| ≤ C * (a x + b x))
    (ho : ∀ x ∈ tube R.onOut, a x = 0)
    (hi : ∀ x ∈ tube R.onIn, b x = 0) :
    ∀ x ∈ tube R.region, a x = 0 ∧ b x = 0 := /-impl-/ by
  obtain ⟨e, P, Q, he, hP, hQ, hu, hy⟩ : ∃ e P Q : ℝ, |e| = 1 ∧ 0 < P ∧ 0 < Q ∧
      R.u₀ + e*P = R.u₁ ∧ R.y₀ + -e*Q = R.y₁ := by
    rcases hR with h | h
    · exact ⟨1, _, _, abs_one, sub_pos.mpr h.1, sub_pos.mpr h.2, by ring, by ring⟩
    · exact ⟨-1, _, _, by simp, sub_pos.mpr h.1, sub_pos.mpr h.2, by ring, by ring⟩
  have aff (a b e P : ℝ) (hP : 0 < P) (he : a+e*P = b) :
      (fun p => a+e*p) '' Icc 0 P = uIcc a b := by
    change ((a+·) ∘ (e*·)) '' _ = _
    rw [← uIcc_of_le hP.le, image_comp, image_const_mul_uIcc, image_const_add_uIcc,
      mul_zero, add_zero, he]
  let u (p : ℝ) := R.u₀ + e*p
  let y (q : ℝ) := R.y₀ + -e*q
  let D : Zone := ⟨false, P, Q⟩
  let T := Prod.map u y
  have him : T '' D.set = R.region := by
    change Prod.map _ _ '' (Icc 0 P ×ˢ Icc 0 Q) = _
    rw [prodMap_image_prod, aff _ _ _ _ hP hu, aff _ _ _ _ hQ hy]
    rfl
  have hm : MapsTo T D.set R.region := mapsTo_iff_image_subset.mpr him.subset
  rintro ⟨z, g⟩ ⟨hz, hg⟩
  obtain ⟨w, hw, rfl⟩ := him.symm.subset hz
  refine zero_chart D he (fun _ => ⟨hP, hQ⟩) u y (fun _ => 1) T rfl hm ?_ ?_
    ha hb hq hn (fun _ _ hk => ⟨C, fun x hx => hdiv _ (hk hx)⟩) ?_ ?_ w hw g hg
  · intro z _
    exact ⟨contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id),
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id), contDiffAt_const⟩
  · intro z _
    exact ⟨by simpa only [mul_one] using! ((hasDerivAt_id' z.1).const_mul e).const_add R.u₀,
      by simpa only [mul_one] using! ((hasDerivAt_id' z.2).const_mul (-e)).const_add R.y₀, zero_lt_one⟩
  · intro z hz (h : z.1 = 0) g hg
    exact ho _ ⟨⟨hm hz, show u z.1 = _ by simp [u, h]⟩, hg⟩
  · intro z hz (h : z.2 = 0) g hg
    exact hi _ ⟨⟨hm hz, show y z.2 = _ by simp [y, h]⟩, hg⟩

/-- Zero from zero gate data on the unbounded region. -/
theorem flux_zero_wedge {c g : ℝ} (hc : c < 0) (hg : 0 < g)
    {s : Set Plane} (hs : s = {p | p.1 ≤ c ∧ 0 < p.2 ∧ (-p.1)*p.2 ≤ g})
    (ha : COn 1 a (tube s))
    (hb : COn 1 b (tube s))
    (hq : ∀ i, COn 1 (q i) (tube s))
    (hn : ∀ x ∈ tube s, 0 ≤ a x ∧ 0 ≤ b x)
    (hdiv : ∀ k : Set Shell, IsCompact k → k ⊆ tube s →
      ∃ C : ℝ, ∀ x ∈ k, |du a x - dy b x + ∑ i, dang i (q i) x| ≤ C * (a x + b x))
    (hgate : ∀ x ∈ tube s, (-x.1.1)*x.1.2 = g → a x = 0 ∧ b x = 0) :
    ∀ x ∈ tube s, a x = 0 ∧ b x = 0 := /-impl-/ by
  rintro ⟨⟨u, y⟩, k⟩ ⟨hxy, hk⟩
  have hu : u ≤ c ∧ 0 < y ∧ -u*y ≤ g := hs.subset hxy
  let Q := g/y
  have hQ : -u ≤ Q := (le_div_iff₀ hu.2.1).mpr hu.2.2
  let D : Zone := ⟨true, u, Q⟩
  have hz : (u, Q) ∈ D.set := ⟨⟨neg_le.mp hQ, le_rfl⟩, ⟨hQ, le_rfl⟩⟩
  let Y (q : ℝ) := g/q
  let V (q : ℝ) := g/q^2
  let T (z : Plane) := (z.1, Y z.2)
  have hp (z : Plane) (hz : z ∈ D.set) : 0 < z.2 :=
    lt_of_lt_of_le (neg_pos.mpr ((hz.1.2.trans hu.1).trans_lt hc)) hz.2.1
  have hm : MapsTo T D.set s := by
    intro z hz
    refine hs.symm.subset ⟨hz.1.2.trans hu.1, div_pos hg (hp _ hz), ?_⟩
    calc
      -z.1 * Y z.2 ≤ z.2 * Y z.2 :=
        mul_le_mul_of_nonneg_right hz.2.1 (div_pos hg (hp _ hz)).le
      _ = _ := mul_div_cancel₀ _ (hp _ hz).ne'
  have gate (z : Plane) (hz : z ∈ D.set) (he : -z.1 = z.2)
      (k) (hk : k ∈ sphere) : a (T z, k) = 0 ∧ b (T z, k) = 0 := by
    refine hgate _ ⟨hm hz, hk⟩ ?_
    change -z.1 * Y z.2 = g
    rw [he]
    exact mul_div_cancel₀ _ (hp _ hz).ne'
  have he : T (u, Q) = (u, y) := Prod.ext rfl (div_div_cancel₀ hg.ne')
  rw [← he]
  refine zero_chart D abs_one (by simp [D]) id Y V T rfl hm ?_ ?_
    ha hb hq hn hdiv
    (fun z hz he k hk => (gate z hz (neg_eq_iff_eq_neg.mpr he) k hk).1)
    (fun z hz he k hk => (gate z hz he.symm k hk).2) (u, Q) hz k hk
  · intro z hz
    exact ⟨contDiffAt_id, contDiffAt_const.div contDiffAt_id (hp _ hz).ne',
      contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero _ (hp _ hz).ne')⟩
  · intro z hz
    refine ⟨hasDerivAt_id _, ?_, div_pos hg (pow_pos (hp _ hz) _)⟩
    simpa only [zero_mul, mul_one, zero_sub, neg_div, one_mul] using!
      (hasDerivAt_const _ g).div (hasDerivAt_id' _) (hp _ hz).ne'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char
