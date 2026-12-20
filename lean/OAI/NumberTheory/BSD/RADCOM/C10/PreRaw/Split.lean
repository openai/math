module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

namespace OAI.NumberTheory.BSD.RADCOM.C10.Transfer
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology DistRank

noncomputable section

variable {L : Type*} [ValLat L] {D G : Deg L ℝ} {φ ψ : L → L} {k w : ℝ}

@[expose] public section

structure Exact (D G : Deg L ℝ) (φ : L → L) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  reg {x} : D.Reg x → G.Reg (φ x)
  gap_eq {x y} : D.Reg x → D.Reg y → gap (φ x) (φ y) = gap x y * k
  deg_eq {x y} : D.Reg x → D.Reg y →
    G.deg (φ x) - G.deg (φ y) = (D.deg x - D.deg y) * k

def slack {ι : Type} [Fintype ι] (D : Deg L ℝ)
    (p : Pens ι L) (t : ℝ) (x : L) : ℝ :=
  D.P p t - D.pObj p t x

structure Stable [TopologicalSpace L] (D G : Deg L ℝ) (φ : L → L) (k : ℝ) : Prop
    extends Exact D G φ k where
  source : D.RelativeLaw
  target : G.RelativeLaw
  slack_eq {ι : Type} [Fintype ι] {p : Pens ι L} :
    p.Nonneg → (∀ i, D.Reg (p.tgt i)) → ∀ t {x}, D.Reg x →
    slack G (p.map φ) t (φ x) = slack D p t x * k

end

variable {ι : Type} [Fintype ι] {p : Pens ι L} {x y : L}

namespace Exact

variable (e : Exact D G φ k)
include e

lemma len_eq (hx : D.Reg x) (hy : D.Reg y) :
    len (φ x) - len (φ y) = (len x - len y) * k := by
  rw [← gap_sub_rev, e.gap_eq hx hy, e.gap_eq hy hx, ← sub_mul, gap_sub_rev]

lemma loss_eq (hp : ∀ i, D.Reg (p.tgt i)) (hx : D.Reg x) :
    (p.map φ).loss (φ x) = p.loss x * k := by
  rw [Pens.loss_eq, Pens.loss_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← e.gap_eq hx (hp i)]
  rfl

public lemma pObj_eq (hp : ∀ i, D.Reg (p.tgt i)) (t : ℝ) (hx : D.Reg x) (hy : D.Reg y) :
    G.pObj (p.map φ) t (φ x) - G.pObj (p.map φ) t (φ y) =
      (D.pObj p t x - D.pObj p t y) * k := by
  simp only [Deg.pObj, e.loss_eq hp hx, e.loss_eq hp hy]
  linear_combination e.deg_eq hx hy + t * e.len_eq hx hy

public lemma mono [Strict L] (hx : D.Reg x) (hy : D.Reg y) (h : x ≤ y) :
    φ x ≤ φ y := by rw [← gap_eq_zero, e.gap_eq hx hy, gap_of_le h, zero_mul]

end Exact

variable [OrderBot L] [LenZero L]

lemma slack_nonneg (d : D.Feasible) (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    0 ≤ slack D p t x :=
  sub_nonneg.mpr (d.pObj_le_P p t hx)

/-- Use an arbitrarily near optimal cut. -/
lemma reduce (d : D.Feasible) (p : Pens ι L) (t k : ℝ) {a b : ℝ}
    (h : ∀ x, D.Reg x → a ≤ b + slack D p t x * k) :
    a ≤ b := by
  by_cases hk : 0 < k
  · by_contra! hn
    obtain ⟨x,hx,hl⟩ := d.lt_P_iff.mp
      (sub_lt_self (D.P p t) (div_pos (sub_pos.mpr hn) hk))
    have := (lt_div_iff₀ hk).mp (sub_lt_comm.mp hl)
    rw [← slack] at this
    linarith only [this, h x hx]
  obtain ⟨x,hx⟩ := d.nonempty
  exact (h x hx).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (slack_nonneg d _ _ hx) (le_of_not_gt hk)))

lemma Exact.slack_lower (e : Exact D G φ k) (d : D.Feasible) (g : G.Feasible)
    (hp : ∀ i, D.Reg (p.tgt i)) (t : ℝ) (hx : D.Reg x) :
    slack D p t x * k ≤ slack G (p.map φ) t (φ x) := by
  refine reduce d p t k (fun y hy => ?_)
  unfold slack
  linarith only [e.pObj_eq hp t hx hy, g.pObj_le_P (p.map φ) t (e.reg hy)]

variable [MetricSpace L] [DistRank L]

public lemma Stable.restrict (s : Stable D G φ k)
    {a b : L} (ha : D.Reg a) (hb : D.Reg b) (hab : a ≤ b) :
    Stable (D.restrict (· ∈ Icc a b))
      (G.restrict (· ∈ Icc (φ a) (φ b))) φ k := by
  have hab' := s.mono ha hb hab
  have hm {x} (hx : D.Reg x ∧ x ∈ Icc a b) : φ x ∈ Icc (φ a) (φ b) :=
    ⟨s.mono ha hx.1 hx.2.1, s.mono hx.1 hb hx.2.2⟩
  refine {
    nonneg := s.nonneg
    reg := fun hx => ⟨s.reg hx.1, hm hx⟩
    gap_eq := fun hx hy => s.gap_eq hx.1 hy.1
    deg_eq := fun hx hy => s.deg_eq hx.1 hy.1
    source := s.source.restrict_Icc ⟨a, ha, le_rfl, hab⟩
    target := s.target.restrict_Icc ⟨_, s.reg ha, le_rfl, hab'⟩
    slack_eq := ?_ }
  intro ι _ p hp ht t x hx
  have l := s.target.tendsto_clamped (s.reg ha) (s.reg hb) hab' (hp.map φ) t
  have r := s.source.tendsto_clamped ha hb hab hp t
  refine tendsto_nhds_unique_of_eventuallyEq
    (l.sub_const (G.pObj (p.map φ) t (φ x)))
    ((r.sub_const (D.pObj p t x)).mul_const k) ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← Deg.clampedObj_mem _ _ t R (hm hx), ← Deg.clampedObj_mem _ _ t R hx.2]
  simp only [Deg.clamped, Deg.clampedObj, sub_sub_sub_cancel_right, ← Pens.map_push]
  apply s.slack_eq ((hp.push hR _).push hR _) _ _ hx.1
  rintro ((i|_)|_)
  · exact (ht i).1
  · exact ha
  · exact hb

lemma iterate_compare (A B : ℝ → ℝ) (hA : ∀ t, 0 ≤ A t) (ca : Continuous A)
    (l : Filter ℝ) [l.NeBot] (lh : Tendsto id l (𝓝 0)) (t : ℝ)
    (h : ∀ᶠ h in l,
      (∀ u, B u ≤ B (u-h) + (A (u+h) - A u)) ∧
      Tendsto (fun n : ℕ => B (t - n*h)) atTop (𝓝 0)) :
    B t ≤ A t := by
  have lt : Tendsto (fun h => A (t+h)) l (𝓝 (A t)) :=
    (ca.tendsto _).comp (by simpa using lh.const_add t)
  refine ge_of_tendsto lt ?_
  filter_upwards [h] with h hh
  apply sub_nonpos.mp
  refine ge_of_tendsto hh.2 (Eventually.of_forall fun n => ?_)
  have mono (n : ℕ) :
      B t - A (t+h) ≤ B (t - n*h) - A (t - n*h + h) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, sub_add_cancel]
      linarith only [ih, hh.1 (t - n*h)]
  exact (mono n).trans (sub_le_self _ (hA _))

section
variable {S : Deg L ℝ} (e : Exact D S ψ w) (d : D.Feasible) (g : S.Feasible)
include e d g

omit [MetricSpace L] [DistRank L] in
lemma step_compare (t h k : ℝ) {b : L} (hb : D.Reg b)
    (trim : ∀ x, D.Reg x → ∀ y, S.Reg y →
      ∃ z, S.Reg z ∧ h * len z ≤ h * len (ψ x) ∧
        S.pObj (p.map ψ) t y ≤ S.pObj (p.map ψ) t z + slack D p t x * k) :
    slack S (p.map ψ) t (ψ b) ≤ slack S (p.map ψ) (t-h) (ψ b) +
      (slack D p (t+h) b * w - slack D p t b * w) := by
  refine reduce d p t (k+w) (fun x hx => ?_)
  rw [slack, sub_le_iff_le_add, g.P_le_iff]
  intro y hy
  obtain ⟨z,hz,hl,he⟩ := trim x hx y hy
  have hstep (y : L) :
      S.pObj (p.map ψ) t y - S.pObj (p.map ψ) (t-h) y = h * len y := by
    rw [Deg.pObj_sub_pObj, sub_sub_cancel]
  simp only [slack] at he ⊢
  have hu := mul_le_mul_of_nonneg_right (d.pObj_le_P p (t+h) hx) e.nonneg
  linear_combination he + g.pObj_le_P (p.map ψ) (t-h) hz +
    hstep z - hstep (ψ b) + hl + h * e.len_eq hx hb + hu -
    w * D.pObj_add_width p t h x + w * D.pObj_add_width p t h b

omit [MetricSpace L] [DistRank L] in
lemma eq_compare (hp : ∀ i, D.Reg (p.tgt i)) (t k : ℝ) {b : L} (hb : D.Reg b)
    (l : Filter ℝ) [l.NeBot] (lh : Tendsto id l (𝓝 0))
    (cond : ∀ᶠ h in l,
      Tendsto (fun n : ℕ => slack S (p.map ψ) (t - n*h) (ψ b)) atTop (𝓝 0) ∧
      ∀ u x, D.Reg x → ∀ y, S.Reg y →
        ∃ z, S.Reg z ∧ h * len z ≤ h * len (ψ x) ∧
          S.pObj (p.map ψ) u y ≤ S.pObj (p.map ψ) u z + slack D p u x * k)
    (hx : D.Reg x) :
    slack S (p.map ψ) t (ψ x) = slack D p t x * w := by
  refine le_antisymm ?_ (e.slack_lower d g hp t hx)
  have base : slack S (p.map ψ) t (ψ b) ≤ slack D p t b * w := by
    refine iterate_compare (fun u => slack D p u b * w)
      (fun u => slack S (p.map ψ) u (ψ b))
      (fun u => mul_nonneg (slack_nonneg d _ _ hb) e.nonneg) ?_ l lh t ?_
    · refine ((d.continuous_P p).sub ?_).mul continuous_const
      unfold Deg.pObj
      fun_prop
    · filter_upwards [cond] with h hh
      exact ⟨fun u => step_compare e d g u h k hb (hh.2 u), hh.1⟩
  unfold slack at *
  linarith only [base, e.pObj_eq hp t hx hb]

end

lemma lower_tail (d : D.RelativeLaw) (hp : p.Nonneg) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => slack D p (t - n*h) x) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => -(t - n*h)) atTop atTop := by
    simpa only [neg_sub, ← sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-t) (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  simp only [slack, Deg.pObj_eq_score]
  exact ((d.penalize hp).H_tail_atTop hx lo).comp H

lemma upper_tail (d : D.RelativeLaw) (hp : p.Nonneg) (hx : D.Reg x)
    (hi : ∀ ⦃y⦄, D.Reg y → y ≤ x) (t : ℝ) {h : ℝ} (hh : h < 0) :
    Tendsto (fun n : ℕ => slack D p (t - n*h) x) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => t - n*h) atTop atTop := by
    simpa only [sub_eq_add_neg, mul_neg] using tendsto_atTop_add_const_left _ t
      (tendsto_natCast_atTop_atTop.atTop_mul_const (neg_pos.mpr hh))
  simp only [slack, Deg.pObj_eq_score]
  exact ((d.penalize hp).H_tail_atBot hx hi).comp (tendsto_neg_atTop_atBot.comp H)

public lemma Stable.lower (s : Stable D G φ k) {c b : L}
    (e : Exact D (G.restrict (· ≤ c)) ψ w)
    (meet : ∀ x, D.Reg x → ψ x = φ x ⊓ c)
    (hb : D.Reg b)
    (lo : ∀ ⦃y⦄, (G.restrict (· ≤ c)).Reg y → ψ b ≤ y) :
    Stable D (G.restrict (· ≤ c)) ψ w := by
  have rt := s.target.restrict_le ⟨_, e.reg hb⟩
  refine ⟨e, s.source, rt, ?_⟩
  intro ι _ p hp ht t x hx
  refine eq_compare e s.source.toFeasible rt.toFeasible ht t k hb
    (𝓝[>] 0) nhdsWithin_le_nhds ?_ hx
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  refine ⟨lower_tail rt (hp.map ψ) (e.reg hb) lo t hh, ?_⟩
  intro u x hx y hy
  have lt : y ⊓ φ x ≤ c := inf_le_left.trans hy.2
  refine ⟨_, ⟨s.target.inf hy.1 (s.reg hx), lt⟩, ?_, ?_⟩
  · rw [meet x hx]
    exact mul_le_mul_of_nonneg_left (len_mono (le_inf inf_le_right lt)) hh.le
  have mp : p.map ψ = (p.map φ).map (· ⊓ c) :=
    Pens.ext rfl (funext fun i => meet _ (ht i))
  rw [Deg.pObj_restrict, Deg.pObj_restrict, ← s.slack_eq hp ht u hx]
  have map_eq (z : L) (hz : z ≤ c) : G.pObj (p.map ψ) u z = G.pObj (p.map φ) u z := by
    rw [mp, Deg.pObj, Pens.loss_map_inf _ hz]
    rfl
  rw [map_eq y hy.2, map_eq _ lt, slack]
  linear_combination s.target.supermod_pObj (hp.map φ) u hy.1 (s.reg hx) +
    s.target.pObj_le_P (p.map φ) u (s.target.sup hy.1 (s.reg hx))

public lemma Stable.upper (s : Stable D G φ k) {c b : L}
    (e : Exact D (G.restrict (c ≤ ·)) ψ w)
    (join : ∀ x, D.Reg x → ψ x = φ x ⊔ c)
    (hb : D.Reg b)
    (hi : ∀ ⦃y⦄, (G.restrict (c ≤ ·)).Reg y → y ≤ ψ b) :
    Stable D (G.restrict (c ≤ ·)) ψ w := by
  have rt := s.target.restrict_ge ⟨_, e.reg hb⟩
  refine ⟨e, s.source, rt, ?_⟩
  intro ι _ p hp ht t x hx
  refine eq_compare e s.source.toFeasible rt.toFeasible ht t k hb
    (𝓝[<] 0) nhdsWithin_le_nhds ?_ hx
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h < 0 at hh
  refine ⟨upper_tail rt (hp.map ψ) (e.reg hb) hi t hh, ?_⟩
  intro u x hx y hy
  have lt : c ≤ y ⊔ φ x := hy.2.trans le_sup_left
  refine ⟨_, ⟨s.target.sup hy.1 (s.reg hx), lt⟩, ?_, ?_⟩
  · rw [join x hx]
    exact mul_le_mul_of_nonpos_left (len_mono (sup_le le_sup_right lt)) hh.le
  have mp : p.map ψ = (p.map φ).map (· ⊔ c) :=
    Pens.ext rfl (funext fun i => join _ (ht i))
  rw [Deg.pObj_restrict, Deg.pObj_restrict, ← s.slack_eq hp ht u hx]
  have map_eq (z : L) (hz : c ≤ z) : G.pObj (p.map ψ) u z =
      G.pObj (p.map φ) u z + (p.map φ).loss c := by
    rw [mp, Deg.pObj, Pens.loss_map_sup _ hz]
    unfold Deg.pObj
    ring
  rw [map_eq y hy.2, map_eq _ lt, slack]
  linear_combination s.target.supermod_pObj (hp.map φ) u hy.1 (s.reg hx) +
    s.target.pObj_le_P (p.map φ) u (s.target.inf hy.1 (s.reg hx))

end
end OAI.NumberTheory.BSD.RADCOM.C10.Transfer
