module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Gibbs

/-!
# Far-hub limit with arbitrary fixed spectator sites
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

open Gen

variable {C : Tariff K} {r : ℝ} {g : Gen K R}

namespace Price

variable (P : Price Site C) (r)

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

variable {V : View Site X} {u : X → ℝ}

/-- Deck net of rent. -/
def due (V : View Site X) (u : X → ℝ) (T : Matrix R X K) (w : R → ℝ) (J : ℝ) :=
  P.deck V u T (hub J) w + ↑(-rent C R J)

lemma due_anti (hu : V.Score u) (T : Matrix R X K) (w : R → ℝ) :
    Antitone (P.due V u T w) := by
  intro i j hij
  have h : P.deck V u T (hub j) w ≤
      P.deck V u T (hub i) w + ↑(dist (hub i) (hub j) * Real.log (Nat.card R)) :=
    ((P.flux_atom (hub i) (hub j)).prod_right _).score
      ((Ctx.slotScore ..).prod hu) _
  unfold due
  refine (add_le_add h le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, dist_hub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hij)]
  unfold rent
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_of_eq (by ring)))

/-- Deck limit net of rent, allowing minus infinity. -/
def balance (V : View Site X) (u : X → ℝ) (T : Matrix R X K) (w : R → ℝ) :=
  ⨅ J, P.due V u T w J

lemma balance_limit (hu : V.Score u) (T : Matrix R X K) (w : R → ℝ) :
    Tendsto (P.due V u T w) atTop (𝓝 (P.balance V u T w)) :=
  tendsto_atTop_ciInf (P.due_anti hu T w) ⟨⊥, fun _ _ => bot_le⟩

lemma balance_mid (hv : V.Separates) (hu : V.Score u) (T : Matrix R X K)
    (x y : R → ℝ) :
    P.balance V u T x + P.balance V u T x ≤ P.balance V u T y + P.balance V u T (x + x - y) := by
  refine le_of_tendsto_of_tendsto'
    ((P.balance_limit hu T x).add (P.balance_limit hu T x))
    ((P.balance_limit hu T y).add (P.balance_limit hu T (x + x - y))) fun J => ?_
  unfold due deck
  by_cases hz : Function.uncurry T = 0
  · simp [hz, P.sc_zero]
  let z := x + x - y
  have hsep := (View.separates_atom (hub J) R).prod hv
  have sc (w) : ((View.atom (hub J) R).prod V).Score (pairScore w u) :=
    (Ctx.slotScore ..).prod hu
  have h := P.real_convex hsep (sc y) (sc z) (Function.uncurry T)
    (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 : ℝ)⁻¹ • pairScore y u + (2 : ℝ)⁻¹ • pairScore z u = pairScore x u by
    ext; simp [pairScore, z]; ring] at h
  simp_rw [← P.coe_sc hsep _ hz, ← WithBot.coe_add, WithBot.coe_le_coe]
  unfold z at h; linarith

open Gibbs

variable [Fintype R] [Nonempty R]

omit [Finite R] [Nonempty R] in
lemma uniform_mean (w : R → ℝ) :
    ∑ i, uniform R i * w i = (∑ i, w i) / Nat.card R := by
  rw [div_eq_inv_mul, Finset.mul_sum]; rfl

lemma wire_due (w : R → ℝ) :
    Tendsto (fun J => P.band (0 : ℝ) (wire K R 0) (hub J) w + ↑(-rent C R J))
      atTop (𝓝 (↑((∑ i, w i) / Nat.card R) : WithBot ℝ)) := by
  rw [← uniform_mean]
  refine ((WithBot.continuous_coe.tendsto _).comp ((prob_uniform.limit w).comp
    (tendsto_atTop_add_const_right _ C.c tendsto_id))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [band_wire, dist0, abs_of_pos hJ,
    soft_uniform (add_pos_of_pos_of_nonneg hJ C.c_nonneg), ← WithBot.coe_add,
    rent, add_neg_cancel_right]
  rfl

lemma balance_bound (hv : V.Separates) (hu : V.Score u) (T : Matrix R X K) :
    ∃ c : ℝ, ∀ w, P.balance V u T w ≤ ↑((∑ i, w i) / Nat.card R) + ↑c := by
  let g := wire K R 0
  have eh : ∀ i x, T i x = mv T.transpose (g.T i) x := by
    intro i x; rw [mv_apply]; simp [g, Gen.wire, Matrix.one_apply]
  obtain ⟨c, h⟩ := deck_transport (C := C) (sep_map g.sep (cloud 0)) hv
    (g.hs.map _) hu T.transpose eh
  refine ⟨c, fun w => le_of_tendsto_of_tendsto'
    (P.balance_limit hu T w) ((P.wire_due w).add_const _) fun J => ?_⟩
  rw [add_right_comm]
  exact add_le_add (h P (hub J) w) le_rfl

private lemma rigid {A : Type} [AddCommGroup A] (f : A → WithBot ℝ)
    (hb : BddAbove (Set.range f))
    (hm : ∀ x y, f x + f x ≤ f y + f (x + x - y)) (y) :
    f y = ⨆ x, f x := by
  let m := ⨆ x, f x
  refine le_antisymm (le_ciSup hb _) ?_
  change m ≤ f y
  rcases eq_or_ne m ⊥ with h | h
  · rw [h]; exact bot_le
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp h
  by_contra! hy
  obtain ⟨s, hs, hs'⟩ := exists_between hy
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt hs).ne'
  rw [← hr, WithBot.coe_lt_coe] at hs'
  have lt : ↑((a + r) / 2) < m := by rw [← hr, WithBot.coe_lt_coe]; linarith
  obtain ⟨x, hx⟩ := (lt_ciSup_iff hb).mp lt
  have h := (add_le_add hx.le hx.le).trans (hm x y)
  exact (show f y + m < ↑a + ↑r from
      hr ▸ (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mpr hs).not_ge
    (by rw [← WithBot.coe_add, show a + r = _ from (add_halves _).symm, WithBot.coe_add]
        exact h.trans (add_le_add le_rfl (le_ciSup hb _)))

lemma balance_fee (hv : V.Separates) (hu : V.Score u) (T : Matrix R X K) (w : R → ℝ) :
    P.balance V u T w = P.balance V u T 0 + ↑((∑ i, w i) / Nat.card R) := by
  let m (w : R → ℝ) := (∑ i, w i) / Nat.card R
  let f x := P.balance V u T x + ↑(-m x)
  have h : ∀ y, f y = ⨆ x, f x := by
    refine rigid f ?_ (fun x y => ?_)
    · obtain ⟨c, h⟩ := P.balance_bound hv hu T
      refine ⟨↑c, Set.forall_mem_range.mpr fun x =>
        (add_le_add (h x) le_rfl).trans ?_⟩
      rw [add_right_comm, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, zero_add]
    · unfold f
      rw [add_add_add_comm, ← WithBot.coe_add,
        add_add_add_comm (P.balance V u T y), ← WithBot.coe_add]
      refine add_le_add (P.balance_mid hv hu T x y) (WithBot.coe_le_coe.mpr ?_)
      exact le_of_eq (by simp [m, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring)
  have hh := congrArg (· + (↑(m w) : WithBot ℝ)) ((h w).trans (h 0).symm)
  have hm : m 0 = 0 := by simp [m]
  dsimp only [f] at hh
  rwa [add_assoc, ← WithBot.coe_add, neg_add_cancel, hm, neg_zero, WithBot.coe_zero,
    add_zero, add_zero] at hh

omit [Fintype R] in
lemma balance_vol (hg : g.Full) :
    P.balance (g.view.map (cloud r)) g.s g.T 0 = ↑(P.vol r g) := by
  refine tendsto_nhds_unique (P.balance_limit (g.hs.map _) g.T 0)
    (((WithBot.continuous_coe.tendsto _).comp (P.net_lim r hg)).congr fun J => ?_)
  change ↑(P.hubReal r g J - rent C R J) = P.band r g (hub J) 0 + _
  rw [sub_eq_add_neg, WithBot.coe_add, P.hub_coe r hg.tensor_ne_zero, P.hub_band]

lemma fee_lim (hg : g.Full) (w : R → ℝ) :
    Tendsto (fun J => P.feeReal r g J w - rent C R J)
      atTop (𝓝 (P.vol r g + ∑ i, uniform R i * w i)) := by
  rw [uniform_mean, WithBot.isEmbedding_coe.tendsto_nhds_iff, WithBot.coe_add, ← P.balance_vol r hg,
    ← P.balance_fee (sep_map g.sep _) (g.hs.map _)]
  refine (P.balance_limit (g.hs.map _) g.T w).congr fun J => ?_
  change P.band r g (hub J) w + _ = ↑(P.feeReal r g J w - _)
  rw [sub_eq_add_neg, WithBot.coe_add, P.fee_coe r hg.tensor_ne_zero]

end Price

end OAI.NumberTheory.HeckeWeil.T
