module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Iterating seam stability (Stow.2)

Consider a stepper for a seam recurrence, with error `a` in the state, and a scalar `b`
such as Λ times squared scale. We allow failure of a step (detected by a predicate `ok`).
Assume:

* For inputs sufficiently small, one step works, contracts `b`, and the new `a` is at
  worst linear in the two small errors.
* On some fixed number `n` of steps, if all input states are OK with error `|a|` at
  most ε and `|b|` at most δ (`δ ≪ ε ≪ 1`), the terminal `|a|` is at most ε/2.

Then from an OK initial state with `a = O(δ)`, `|b| ≤ δ`, one bootstraps forever,
with exponential decay from sizes ε and δ respectively. See `SeamEst.iterate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Positive infinitesimal. -/
structure Tiny (ε : ℋ ℝ) : Prop where
  pos : Ev (0 < ε)
  small : ¬ ordinary.Dom (1 : ℋ ℝ) ε

variable {x y ε δ : ℋ ℝ}

lemma Tiny.of_dom (h : Tiny ε) (hp : Ev (0 < δ)) (hd : ordinary.Dom δ ε) : Tiny δ :=
  ⟨hp, fun hh => h.small (hh.trans hd)⟩

lemma dom_of_le (h : Ev (|x| ≤ y)) : ordinary.Dom x y :=
  .of_le (h.mono fun hx => hx.trans (le_abs_self _))

lemma le_of_tiny (hx : Ev (0 < x)) (hy : ¬ ordinary.Dom x y) : Ev (|y| ≤ x) := by
  by_contra h
  apply hy
  apply Gauge.Dom.of_le
  evt [Ev.not_iff.mpr h, hx] with h hx
  simpa only [Real.norm_of_nonneg hx.le] using (lt_of_not_ge h).le

/-- A primary error scale and little-o auxiliary scale. -/
structure TwoTiny (ε δ : ℋ ℝ) : Prop where
  outer : Tiny ε
  pos : Ev (0 < δ)
  sep : ¬ ordinary.Dom ε δ

lemma TwoTiny.dom (h : TwoTiny ε δ) : ordinary.Dom δ ε :=
  dom_of_le (le_of_tiny h.outer.pos h.sep)

lemma TwoTiny.inner (h : TwoTiny ε δ) : Tiny δ := h.outer.of_dom h.pos h.dom

lemma TwoTiny.mul (h : TwoTiny ε δ) (hx : Ev (0 < x ∧ x ≤ 1)) : TwoTiny (ε * x) (δ * x) := by
  have hp : Ev (0 < x) := hx.mono And.left
  have hpos : Ev (0 < ε * x) := (h.outer.pos.and hp).mono fun hh => mul_pos hh.1 hh.2
  refine ⟨h.outer.of_dom hpos (dom_of_le ?_), ?_, ?_⟩
  · evt [h.outer.pos, hpos, hx] with hε hpos hx
    rw [abs_of_pos hpos]
    exact mul_le_of_le_one_right hε.le hx.2
  · exact (h.pos.and hp).mono fun hh => mul_pos hh.1 hh.2
  · exact fun hd => h.sep (hd.mul_cancel_right (hp.mono fun hh => hh.ne'))

/-- One-step and multi-step estimates on a seam recurrence (already chosen). -/
structure SeamEst (ok : ℋ (ℕ → Prop)) (a b : ℋ (ℕ → ℝ)) (q : ℝ) (n : ℕ) : Prop where
  npos : 0 < n
  qlt : q < 1
  step (j : ℋ ℕ) {ε : ℋ ℝ} : Tiny ε → Ev (ok j) → ordinary.Dom (a j) ε →
    ordinary.Dom (b j) ε →
      Ev (ok (j + 1)) ∧ ordinary.Dom (a (j + 1)) ε ∧ Ev (|b (j + 1)| ≤ |b j| * q)
  block (j : ℋ ℕ) {ε δ : ℋ ℝ} : TwoTiny ε δ →
    (∀ k : ℕ, k < n → Ev (ok (j + k) ∧ |a (j + k)| ≤ ε ∧ |b (j + k)| ≤ δ)) →
      Ev (|a (j + n)| ≤ ε / 2)

variable {ok : ℋ (ℕ → Prop)} {a b : ℋ (ℕ → ℝ)} {q : ℝ} {n : ℕ}

/-- Suitable geometric rate `r` depending only on the contraction parameters. -/
structure SeamRate (q : ℝ) (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  lt_one : r < 1
  ge : q ≤ r
  pow : 1 / 2 ≤ r ^ n

open Filter Topology in
lemma SeamRate.exists (hq : q < 1) (n : ℕ) : ∃ r : ℝ, SeamRate q n r := by
  have hp : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 1 / 2 < r ^ n :=
    (continuousAt_id.pow n).eventually (lt_mem_nhds (by
      rw [Pi.pow_apply, id_eq, one_pow]; exact half_lt_self zero_lt_one))
  suffices ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), SeamRate q n r from this.exists
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hq).filter_mono nhdsWithin_le_nhds,
    hp.filter_mono nhdsWithin_le_nhds, (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with r h1 hq hp h0
  exact ⟨h0, h1, hq.le, hp.le⟩

private lemma induction_block (p : ℋ (ℕ → Prop))
    (h : ∀ j < n, Ev (p j))
    (hs : ∀ j : ℋ ℕ, (∀ k < n, Ev (p (j + k))) → Ev (p (j + n))) :
    Ev (∀ m, p m) := by
  have hns : Ev (∀ j, (∀ k < n, p (j + k)) → p (j + n)) :=
    Ev.forall_imp.mpr fun j h => hs j fun k hk => h.mono fun h => h k hk
  have init := (Ev.forall_mem_finite (p := p) (Set.finite_Iio n)).mpr h
  evt [init, hns] with h hs
  exact @Nat.stepInduction p n h hs

variable {r : ℝ}

lemma SeamRate.tiny (hr : SeamRate q n r) (ht : TwoTiny ε δ) (j : ℋ ℕ) :
    TwoTiny (ε * r ^ j) (δ * r ^ j) :=
  ht.mul (Ev.all ⟨pow_pos hr.pos _, pow_le_one₀ hr.pos.le hr.lt_one.le⟩)

private lemma b_step (hr : SeamRate q n r) (i : ℕ) {d u v : ℝ}
    (hb : |u| ≤ d * r ^ i) (hs : |v| ≤ |u| * q) :
    |v| ≤ d * r ^ (i + 1) := by
  rw [pow_succ, ← mul_assoc]
  exact hs.trans ((mul_le_mul_of_nonneg_left hr.ge (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hb hr.pos.le))

private lemma shrink (x : ℋ ℝ) (hr : 0 < r) (i : ℕ) :
    ordinary.Dom (x * r ^ i) (x * r ^ (i + 1)) := by
  refine (Gauge.Dom.refl (a := x * r ^ (i + 1))).const_mul r⁻¹ |>.congr ?_
  evt []
  rw [pow_succ, ← mul_assoc x, ← mul_assoc,
    mul_comm _ (x * r ^ i), mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

section
variable (h : SeamEst ok a b q n) (hr : SeamRate q n r) (ht : TwoTiny ε δ)
include h hr ht

private lemma start
    (ho : Ev (ok 0)) (ha : ordinary.Dom (a 0) δ) (hb : Ev (|b 0| ≤ δ))
    (i : ℕ) :
    Ev (ok i) ∧ ordinary.Dom (a i) (δ * r ^ i) ∧ Ev (|b i| ≤ δ * r ^ i) := by
  induction i with
  | zero => simpa only [pow_zero, mul_one] using And.intro ho (And.intro ha hb)
  | succ i ih =>
    obtain ⟨ho, ha, hb⟩ := ih
    obtain ⟨ho', ha', hs⟩ := h.step i (hr.tiny ht i).inner ho ha (dom_of_le hb)
    refine ⟨ho', ha'.trans (shrink _ hr.pos i), ?_⟩
    evt [hb, hs]
    exact b_step hr i hb hs

/-- Stow seam iteration. -/
theorem SeamEst.iterate
    (ho : Ev (ok 0)) (ha : ordinary.Dom (a 0) δ) (hb : Ev (|b 0| ≤ δ)) :
    Ev (∀ i, ok i ∧ |a i| ≤ ε * r ^ i ∧ |b i| ≤ δ * r ^ i) := by
  refine induction_block (n := n) _ ?_ ?_
  · intro i _
    obtain ⟨ho, ha, hb⟩ := start h hr ht ho ha hb i
    have ht' := hr.tiny ht i
    exact ho.and ((le_of_tiny ht'.outer.pos fun he => ht'.sep (he.trans ha)).and hb)
  intro j hi
  have htj := hr.tiny ht j
  have hj := h.block j htj (by
    intro k hk
    evt [hi k hk, ht.outer.pos, ht.pos] with ha hε hδ
    have hp : r ^ (j + k) ≤ r ^ j := pow_le_pow_of_le_one hr.pos.le hr.lt_one.le
      (Nat.le_add_right _ _)
    exact ⟨ha.1, ha.2.1.trans (mul_le_mul_of_nonneg_left hp hε.le),
      ha.2.2.trans (mul_le_mul_of_nonneg_left hp hδ.le)⟩)
  let i : ℋ ℕ := j + (n - 1)
  obtain ⟨ho, ha, hb⟩ : Ev (ok i) ∧ Ev (|a i| ≤ ε * r ^ i) ∧ Ev (|b i| ≤ δ * r ^ i) := by
    rw [← Ev.and_iff, ← Ev.and_iff]
    exact hi _ (Nat.pred_lt h.npos.ne')
  have hti := hr.tiny ht i
  obtain ⟨ho', _, hb'⟩ := h.step i hti.outer ho (dom_of_le ha)
    ((dom_of_le hb).trans hti.dom)
  evt [ho', hb', hb, hj, htj.outer.pos] with ho' hb' hb hj hp
  constructor
  · simpa only [i, add_assoc, Nat.sub_add_cancel h.npos] using ho'
  constructor
  · refine hj.trans ?_
    rw [div_eq_mul_one_div, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr.pow hp.le
  · simpa only [i, add_assoc, Nat.sub_add_cancel h.npos] using b_step hr i hb hb'

end

/-- Summing exponentially decaying seam increments (e.g., the scale readout
error) yields a common offset and a decaying tail. -/
lemma sum_decay (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ i : ℋ ℕ, ordinary.Dom (a (i + 1) - a i) (ε * r ^ i)) :
    ∃ d : ℋ ℝ, ∀ i : ℋ ℕ, ordinary.Dom (a i - d) (ε * r ^ i) := by
  obtain ⟨c, hc, ha⟩ := Gauge.Dom.uniform (I := ℕ) (p := fun _ => True)
    (x := fun i => a (i + 1) - a i) (a := fun i => ε * r ^ i) (fun i _ => h i)
  have hex : Ev (∃ d, ∀ i : ℕ,
      ‖a i - d‖ ≤ (1 - r)⁻¹ * c * |ε * r ^ i|) := by
    evt [ha]
    have hdist (i : ℕ) : dist (a i) (a (i + 1)) ≤ (c * |ε|) * r ^ i := by
      rw [dist_comm, dist_eq_norm, mul_assoc]
      simpa only [abs_mul, abs_of_nonneg (pow_nonneg hr i)] using ha.2 i trivial
    obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr1 hdist)
    refine ⟨d, fun i => ?_⟩
    rw [← dist_eq_norm, abs_mul, abs_of_nonneg (pow_nonneg hr i)]
    simpa only [div_eq_inv_mul, mul_assoc] using
      dist_le_of_le_geometric_of_tendsto _ _ hr1 hdist hd i
  obtain ⟨d, hd⟩ := Ev.exists_iff.mp hex
  exact ⟨d, fun i => (hc.const_mul _).apply (hd.mono fun hd => hd _)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
