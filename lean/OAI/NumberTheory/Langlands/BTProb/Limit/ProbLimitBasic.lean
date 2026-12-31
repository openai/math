module

public import OAI.NumberTheory.Langlands.BTProb.ProbLimit

/-!
# Elementary BT scale-limit properties
-/

public section

namespace OAI.NumberTheory.Langlands.BTProb.Limit

open Filter
open scoped Topology

variable {I : Type} {u : UFrame I} {D : I → PosReal}
  {X : I → BTProb} {Y : BTProb} {L : Limit u D X Y}
  {x y : Seq X} {p q : Y}

lemma Rep.sup (hx : L.Rep x p) (hy : L.Rep y q) : L.Rep (fun i => x i ⊔ y i) (p ⊔ q) :=
  L.rep_sup hx hy

lemma Rep.inf (hx : L.Rep x p) (hy : L.Rep y q) : L.Rep (fun i => x i ⊓ y i) (p ⊓ q) :=
  L.rep_inf hx hy

lemma Rep.shift {r : I → ℝ} {t} (hx : L.Rep x p)
    (ht : Tendsto (fun i => r i / D i) u.f (𝓝 t)) :
    L.Rep (fun i => shift (x i) (r i)) (shift p t) :=
  L.rep_shift hx ht

lemma Rep.shift_mul (hx : L.Rep x p) (t : ℝ) :
    L.Rep (fun i => BT.shift (x i) (t * D i)) (BT.shift p t) :=
  L.rep_shift hx (by simp [fun i => mul_div_cancel_right₀ t (D i).property.ne'])

lemma Rep.rank (hx : L.Rep x p) : Tendsto (fun i => rk (x i) / D i) u.f (𝓝 (rk p)) :=
  L.tendsto_rank hx

lemma Rep.bounded (hx : L.Rep x p) : Bounded u D x := L.bounded hx

lemma Rep.rdist (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i => rdist (x i) (y i) / D i) u.f (𝓝 (rdist p q)) := by
  simp only [rdist_eq, sub_div]
  exact (hx.sup hy).rank.sub (hx.inf hy).rank

lemma Rep.gap (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i => gap (x i) (y i) / D i) u.f (𝓝 (gap p q)) := by
  simp only [gap_eq, sub_div]
  exact (hx.sup hy).rank.sub hy.rank

lemma Rep.unique (hx : L.Rep x p) (hy : L.Rep x q) : p = q := by
  apply rdist_eq_zero.mp
  exact tendsto_nhds_unique (hx.rdist hy) (by simp)

lemma Rep.eq_of_rdist (hx : L.Rep x p) (hy : L.Rep y q)
    (h : Tendsto (fun i => Langlands.rdist (x i) (y i) / D i) u.f (𝓝 0)) : p = q :=
  rdist_eq_zero.mp (tendsto_nhds_unique (hx.rdist hy) h)

/-- Lower semicontinuity of distance in threshold form. -/
lemma Rep.lt_dist (hx : L.Rep x p) (hy : L.Rep y q) {a : ℝ} (ha : a < dist p q) :
    ∀ᶠ i in u.f, a < dist (x i) (y i) / D i := by
  rcases lt_or_ge a 0 with h | h
  · exact Eventually.of_forall fun i =>
      h.trans_le (div_nonneg dist_nonneg (D i).property.le)
  have hlim : Tendsto (fun t => dist p q ^ 2 - tail₂ p q t ^ 2)
      atTop (𝓝 (dist p q ^ 2)) := by
    simpa using (tendsto_tail₂ p q).pow 2 |>.const_sub (dist p q ^ 2)
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop 0).and
    (hlim.eventually (lt_mem_nhds ((sq_lt_sq₀ h dist_nonneg).mpr ha)))).exists
  filter_upwards [(L.tendsto_truncated hx hy t ht).eventually (lt_mem_nhds hlt)] with i hi
  exact (sq_lt_sq₀ h (div_nonneg dist_nonneg (D i).property.le)).mp
    ((show _ < _ from hi).trans_le (sub_le_self _ (sq_nonneg _)))

lemma Rep.tendsto_dist (hx : L.Rep x p) (hy : L.Rep y q)
    (hle : ∀ b, dist p q < b → ∀ᶠ i in u.f, dist (x i) (y i) / D i < b) :
    Tendsto (fun i => dist (x i) (y i) / D i) u.f (𝓝 (dist p q)) :=
  tendsto_order.2 ⟨fun _ => hx.lt_dist hy, hle⟩

lemma Rep.eq_of_dist (hx : L.Rep x p) (hy : L.Rep y q)
    (h : Tendsto (fun i => dist (x i) (y i) / D i) u.f (𝓝 0)) : p = q := by
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique (hx.tendsto_dist hy ?_) h
  exact fun _ hb => h.eventually (gt_mem_nhds (dist_nonneg.trans_lt hb))

lemma Strong.tendsto_tail (hx : L.Strong x p) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => tail₂ (x i) 0 (t * D i) / D i) u.f (𝓝 (tail₂ p 0 t)) := by
  have e := ((hx.tendsto_dist_zero.pow 2).sub (L.tendsto_truncated hx.rep L.zero t ht)).sqrt
  simpa only [sub_sub_cancel, Real.sqrt_sq (tail₂_nonneg ..),
    Real.sqrt_sq (div_nonneg (tail₂_nonneg ..) (D _).property.le)] using e

lemma Strong.tame (hx : L.Strong x p) : Tame u D x := by
  intro ε hε
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_tail₂ p 0).eventually (gt_mem_nhds hε))).exists
  exact ⟨t, ht, (hx.tendsto_tail ht).eventually (gt_mem_nhds hlt)⟩

end OAI.NumberTheory.Langlands.BTProb.Limit
