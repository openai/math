module
public import OAI.NumberTheory.BSD.C02.Spray.Dispatch
public import OAI.NumberTheory.BSD.C02.Mark.Basic
public import OAI.NumberTheory.BSD.C02.Spray.API

/-!
Completes the construction of the Sprayer API, using the ink lemmas
and finite motion convexity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Filter Topology Format
open scoped Classical SprayWeather

private lemma mix_right {a b : ℝ} (hb : 0 ≤ b) (x : WithBot ℝ) {y z : WithBot ℝ}
    (h : y ≤ z) :
    Cost.mixB a b x y ≤ Cost.mixB a b x z := by
  cases x with
  | bot => rw [Cost.mixB_left_bot, Cost.mixB_left_bot]
  | coe x =>
    cases y with
    | bot => rw [Cost.mixB_right_bot]; exact bot_le
    | coe y =>
      cases z with
      | bot => exact (WithBot.bot_lt_coe _).not_ge h |>.elim
      | coe z =>
        rw [Cost.mixB_coe, Cost.mixB_coe, WithBot.coe_le_coe]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp h) hb)

private theorem linearBound {f : ℝ → WithBot ℝ} {m : ℝ} {c : WithBot ℝ}
    (cv : ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 → ∀ s t : ℝ,
      f (a*s+b*t) ≤ Cost.mixB a b (f s) (f t))
    (bd : ∀ t : ℝ, 0 ≤ t → f t ≤ c + ↑(t*m))
    {j k : ℝ} (hj : 0 < j) (hle : j ≤ k) :
    f k ≤ f j + ↑((k-j)*m) := by
  cases hfk : f k with
  | bot => exact bot_le
  | coe fk =>
    have h (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
        (fk : WithBot ℝ) ≤ Cost.mixB (1-a) a (f j)
          (c + ↑((j+(k-j)/a)*m)) := by
      let t := j+(k-j)/a
      have ht : 0 ≤ t := add_nonneg hj.le (div_nonneg (by linarith) ha.le)
      have h := cv (1-a) a (sub_pos.mpr ha') ha (sub_add_cancel ..) j t
      rw [show (1-a)*j+a*t=k by dsimp [t]; field_simp; ring, hfk] at h
      refine h.trans ?_
      exact mix_right ha.le _ (bd _ ht)
    have one := h (1/2) (by norm_num) (by norm_num)
    cases hj' : f j with
    | bot =>
      rw [hj', Cost.mixB_left_bot] at one
      exact (WithBot.bot_lt_coe _).not_ge one |>.elim
    | coe fj =>
      cases c with
      | bot =>
        rw [WithBot.bot_add, Cost.mixB_right_bot] at one
        exact (WithBot.bot_lt_coe _).not_ge one |>.elim
      | coe c =>
        rw [← WithBot.coe_add, WithBot.coe_le_coe]
        let v (a : ℝ) := (1-a)*fj + a*(c+j*m) + (k-j)*m
        have vz : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
          apply Continuous.continuousWithinAt
          unfold v
          fun_prop
        rw [show v 0 = fj + (k-j)*m by simp [v]] at vz
        refine ge_of_tendsto vz ?_
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
          with a (ha : 0 < a) (ha' : a < 1)
        have e := h a ha ha'
        rw [hj', ← WithBot.coe_add, Cost.mixB_coe, WithBot.coe_le_coe,
          smul_eq_mul, smul_eq_mul] at e
        refine e.trans_eq ?_
        dsimp [v]
        field_simp
        ring

variable {K : Type} [Field K]

theorem fare_antitone {c : HeckeWeil.T.Tariff K} (P : HeckeWeil.T.Price Arena2 c) (hna : ¬c.arch)
    {j k : ℝ} (hj : 0 < j) (hle : j ≤ k) {A : Slot} (x y : Spit K A) :
    fare P k x y ≤ fare P j x y + ↑((k-j)*Real.log (Fintype.card A)) := by
  have := c.full_of_nonarch hna
  let o := Spray.origin K 1 A
  refine linearBound (f := fun d => fare P d x y)
    (c := fare P 0 x o + fare P 0 o y) ?_ ?_ hj hle
  · intro a b ha hb hab s t
    let p (d : ℝ) := fun z => z + wall d
    have e : a • p s + b • p t = p (a*s+b*t) := by
      funext z
      simp only [p,Pi.add_apply,Pi.smul_apply]
      rw [smul_add,smul_add,add_add_add_comm,← add_smul a b z,hab,one_smul,
        map_add,← smul_eq_mul,← smul_eq_mul b,map_smul,map_smul]
    apply Eq.trans_le _ (cost_map_mix P hna x.fmt (p s) (p t) ha.le hb.le hab
      y.fmt (Spit.contract 0 x y))
    rw [e]
    rfl
  · intro t ht
    rw [add_assoc]
    have h := fare_split P hna 0 t x y
    rw [zero_add] at h
    refine h.trans (add_le_add le_rfl ?_)
    unfold o
    rw [fare_left,fare_left]
    exact (cost_move_atom P (wall t) (wall 0) _ _ _ _).trans_eq
      (by rw [LinearIsometry.dist_map, dist_zero_right, Real.norm_of_nonneg ht]; rfl)

theorem judge {I : Type*} {c : Canvas I K} {D : Catalog Arena2} {p : Ink c D}
    (hp : p.Sound) : Judge p where
  toSound := hp
  test_le := hp.test_le
  val_wire := hp.val_wire
  matchLE_le := hp.matchLE_le
  face := hp.face
  shift := hp.shift
  fee_mul := hp.fee_mul
  fee_one := hp.fee_one
  fee_via := hp.fee_via
  norm i j hj A := by
    rw [fare_shared, cost_shared_ones _ (c.na i), HeckeWeil.T.width_pair,
      dist_zero_right, LinearIsometry.norm_map, Real.norm_of_nonneg hj.le]
  anti i := fare_antitone _ (c.na i)

theorem fill [PairAPI] [ShearAPI] : SprayerAPI where
  sprayer g :=
    (Gauge.mk g (judge g.sound)
      (fun hj => judge (g.shorten _ hj).sharp.toSound)).setup
  shear hp _ _ _ hj hle hb r _ _ hy := shear_prize (judge hp) hj hle hb r hy
  anti hp _ _ hj hle r _ x y := prize_anti (judge hp) hj hle r x y

end SprayRoom
end OAI.NumberTheory.BSD.C02
