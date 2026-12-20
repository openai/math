module

public import OAI.NumberTheory.BSD.C02.Pair.Mixed

import OAI.NumberTheory.RankCircuits.Cash

/-!
# Safety by ordinary alignment

Mild tensors sandwiched by ordinary bounds. Their prices are admissible.
And the gains from joining a shifted tensor decay exponentially with
the amount of downward shift, uniformly in separation ≥ 2.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Bilateral

open Filter Topology

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
variable {A A' : Row I} {w w' : Rack C} {r r' : Rack D}
variable {x : L.T w A} {y : R.T r A} {j : ℝ}

variable [CharZero K] [a.Air] [B.Sound]

/-! ## Ordinary alignment -/

lemma ten_q_zero (hj : 0 < j) {x' : L.T w' A'} {y' : R.T r' A'}
    (h : B.q j x y = 0) (h' : B.q j x' y' = 0) :
    B.q j (L.ten x x') (R.ten y y') = 0 := by
  rw [Sound.ten hj, h, h', zero_add]
  all_goals left; simp [h]

lemma sum_q_zero (hj : 0 < j) (m : Row.Match a.U A A')
    {x' : L.T w A'} {y' : R.T r A'}
    (h : B.q j x y = 0) (h' : B.q j x' y' = 0) :
    B.q j (L.sum x x') (R.sum y y') = 0 := by
  rw [← B.origin hj w r (A+A'), ← L.sum_o, ← R.sum_o, ← P_eq_iff hj rfl,
    Sound.sum hj m, Sound.sum hj m]
  exact congrArg₂ (· + ·)
    ((P_eq_iff hj rfl).mpr (h.trans (B.origin hj ..).symm))
    ((P_eq_iff hj rfl).mpr (h'.trans (B.origin hj ..).symm))

lemma pair_o (A) : B.Pair (L.o 1 A) (R.o 1 A) :=
  ⟨(B.op.good_o ..).proper, (B.good_o ..).proper, fun _ hj => B.origin hj ..⟩

variable {B}

namespace Pair

variable {x : L.T 1 A} {y : R.T 1 A} {x' : L.T 1 A'} {y' : R.T 1 A'}

lemma act (h : B.Pair x y) (g : Change a A A') :
    B.Pair (L.act g.symm.transpose x) (R.act g y) :=
  ⟨h.left.act _, h.right.act _, fun _ hj => (B.q_act_act hj ..).trans (h.q_zero _ hj)⟩

lemma sum (m : Row.Match a.U A A') (h : B.Pair x y) (h' : B.Pair x' y') :
    B.Pair (L.sum x x') (R.sum y y') :=
  ⟨h.left.sum m h'.left, h.right.sum m h'.right,
    fun _ hj => B.sum_q_zero hj m (h.q_zero _ hj) (h'.q_zero _ hj)⟩

lemma ten (h : B.Pair x y) (h' : B.Pair x' y') :
    B.Pair (L.via (.rightUnit 1) (L.ten x x')) (R.via (.rightUnit 1) (R.ten y y')) := by
  refine ⟨(h.left.ten h'.left).via _, (h.right.ten h'.right).via _, fun _ hj => ?_⟩
  rw [B.q_via_left hj, B.right.via hj]
  exact B.ten_q_zero hj (h.q_zero _ hj) (h'.q_zero _ hj)

lemma safe (h : B.Pair x y) : B.Safe y :=
  ⟨B.right.mild_one y, ⟨_, _, h, (R.pad_one y).le⟩,
    y, h.right, (R.pad_one y).ge⟩

end Pair

/-! ## Safety -/

namespace Safe

lemma via (h : B.Safe y) (e : Rack.Iso r r') : B.Safe (R.via e y) := by
  refine ⟨B.right.mild_via e h.mild, ?_, ?_⟩
  · obtain ⟨_, z, hp, hz⟩ := h.lower
    exact ⟨_, _, hp, (R.via_pad e z).ge.trans (R.via_mono e hz)⟩
  · obtain ⟨z, hp, hz⟩ := h.upper
    exact ⟨_, hp, (R.via_mono e hz).trans (R.via_pad e z).le⟩

lemma pad {y : R.T 1 A} (h : B.Safe y) (r) : B.Safe (R.pad r y) := by
  refine ⟨B.mild_pad .., ?_, ?_⟩
  · obtain ⟨_, z, hp, hz⟩ := h.lower
    rw [Panel.pad_one] at hz
    exact ⟨_, _, hp, R.pad_mono r hz⟩
  · obtain ⟨z, hp, hz⟩ := h.upper
    rw [Panel.pad_one] at hz
    exact ⟨_, hp, R.pad_mono r hz⟩

lemma act (h : B.Safe y) (g : Change a A A') : B.Safe (R.act g y) := by
  refine ⟨B.mild_act g h.mild, ?_, ?_⟩
  · obtain ⟨_, z, hp, hz⟩ := h.lower
    exact ⟨_, _, hp.act g, (R.pad_act ..).le.trans (R.act_mono g hz)⟩
  · obtain ⟨z, hp, hz⟩ := h.upper
    exact ⟨_, hp.act g, (R.act_mono g hz).trans (R.pad_act ..).ge⟩

lemma shift (h : B.Safe y) (s : ℝ) : B.Safe (R.shift y s) :=
  h.act _

lemma sum (m : Row.Match a.U A A')
    {y' : R.T r A'} (h : B.Safe y) (h' : B.Safe y') :
    B.Safe (R.sum y y') := by
  refine ⟨B.right.mild_sum h.mild h'.mild, ?_, ?_⟩
  · obtain ⟨_, _, hp, hz⟩ := h.lower
    obtain ⟨_, _, hp', hz'⟩ := h'.lower
    exact ⟨_, _, hp.sum m hp', (R.pad_sum ..).le.trans (R.sum_mono hz hz')⟩
  · obtain ⟨_, hp, hz⟩ := h.upper
    obtain ⟨_, hp', hz'⟩ := h'.upper
    exact ⟨_, hp.sum m hp', (R.sum_mono hz hz').trans (R.pad_sum ..).ge⟩

lemma ten {y' : R.T r' A'} (h : B.Safe y) (h' : B.Safe y') :
    B.Safe (R.ten y y') := by
  refine ⟨B.right.mild_ten h.mild h'.mild, ?_, ?_⟩
  · obtain ⟨_, _, hp, hz⟩ := h.lower
    obtain ⟨_, _, hp', hz'⟩ := h'.lower
    exact ⟨_, _, hp.ten hp', (R.ten_pad ..).ge.trans (R.ten_mono hz hz')⟩
  · obtain ⟨_, hp, hz⟩ := h.upper
    obtain ⟨_, hp', hz'⟩ := h'.upper
    exact ⟨_, (hp.ten hp').via _, (R.ten_mono hz hz').trans (R.ten_pad ..).le⟩

lemma sup {y' : R.T r A} (h : B.Safe y) (h' : B.Safe y') :
    B.Safe (y ⊔ y') := by
  refine ⟨mild_sup h.mild h'.mild, ?_, ?_⟩
  · obtain ⟨_, _, hp, hz⟩ := h.lower
    exact ⟨_, _, hp, hz.trans le_sup_left⟩
  · obtain ⟨_, hp, hz⟩ := h.upper
    obtain ⟨_, hp', hz'⟩ := h'.upper
    exact ⟨_, hp.sup hp', (sup_le_sup hz hz').trans (R.pad_sup ..).ge⟩

end Safe

variable (B)

lemma safe_o (r A) : B.Safe (R.o r A) := by
  rw [← R.pad_o]
  exact (B.pair_o A).safe.pad r

lemma safe_of_between {s t : ℝ} (hy : B.Mild y)
    (hs : R.shift (R.o r A) s ≤ y) (ht : y ≤ R.shift (R.o r A) t) :
    B.Safe y := by
  obtain ⟨_, _, hp, hz⟩ := ((B.safe_o r A).shift s).lower
  obtain ⟨_, hp', hz'⟩ := ((B.safe_o r A).shift t).upper
  exact ⟨hy, ⟨_, _, hp, hz.trans hs⟩, _, hp', ht.trans hz'⟩

/-! ## Admissibility -/

lemma aff (hx : B.op.Safe x) (hy : B.Safe y) : B.Affordable x y := by
  obtain ⟨_, hp, hz⟩ := hx.upper
  obtain ⟨_, hp', hz'⟩ := hy.upper
  exact Affordable.mono (Affordable.congr (Sound.cross _ _ hp hp')
    (fun hj => B.q_pad_both hj ..)) hz hz'

lemma adm_pairs {x x' : L.T 1 A} {y y' : R.T 1 A} (hx : B.Pair x y') (hy : B.Pair x' y) :
    B.Admissible x y := by
  have sx := hx.op.safe
  have sy := hy.safe
  refine ⟨sx.mild, sy.mild, B.aff sx sy, ?_⟩
  have sx' := sx.sup hy.op.safe
  have sy' := sy.sup hx.safe
  have h := B.aff sx' sy'
  obtain ⟨b, hb⟩ := h.upper sx'.mild sy'.mild
  refine ⟨-b, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hb] with j hj hb
  have hx0 : 0 ≤ B.exposure j x (y ⊔ y') :=
    (exposure_zero (hx.q_zero _ hj)).ge.trans
      (B.exposure_mono hj le_rfl le_sup_right (B.aff sx sy'))
  have hy0 : 0 ≤ B.exposure j (x ⊔ x') y :=
    (exposure_zero (hy.q_zero _ hj)).ge.trans
      (B.exposure_mono hj le_sup_right le_rfl (B.aff sx' sy))
  cash only [hb, hx0, hy0, B.mixed hj le_sup_left le_sup_left h]

lemma adm (hx : B.op.Safe x) (hy : B.Safe y) : B.Admissible x y := by
  obtain ⟨_, _, px, lx⟩ := hx.lower
  obtain ⟨_, _, py, ly⟩ := hy.lower
  exact (B.adm_pairs px.op py).of_le hx.mild hy.mild (B.aff hx hy)
    (fun hj => (B.q_pad_both hj ..).ge.trans (B.mono hj lx ly))

lemma safe_good (hy : B.Safe y) : B.Good y :=
  (B.adm (B.op.safe_o ..) hy).good

lemma D_mono (hj : 0 < j) {x' : L.T w A} {y' : R.T r A} (ex : x ≤ x') (ey : y ≤ y')
    (hx : B.op.Safe x') (hy : B.Safe y') :
    B.exposure j x y ≤ B.exposure j x' y' :=
  B.exposure_mono hj ex ey (B.aff hx hy)

/-! ## Uniform decay -/

lemma exists_safe_upper (hy : B.Safe y) :
    ∃ y' : R.T 1 A, B.Safe y' ∧ y ≤ R.pad r y' := by
  obtain ⟨y', p, e⟩ := hy.upper
  refine ⟨y' ⊔ R.o 1 A, ?_, e.trans (R.pad_mono r le_sup_left)⟩
  have ho := B.pair_o A
  exact ⟨B.right.mild_one _, ⟨_, _, ho, (R.pad_one _).le.trans le_sup_right⟩,
    _, p.sup ho.right, (R.pad_one _).ge⟩

lemma exp_tangent (a b : ℝ) :
    Real.exp a * ((b - a) + 1) ≤ Real.exp b := by
  cash only [Real.exp_sub b a, Real.exp_pos a, Real.add_one_le_exp (b - a)]

lemma exp_chord (hj : 1 ≤ j) (b : ℝ) :
    j * (Real.exp (b / j) - 1) ≤ Real.exp b - 1 := by
  have h := exp_tangent (b / j) 0
  rw [Real.exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hj)
  cash only [hj, h', exp_tangent (b / j) b]

lemma ordinary_le_one (hj : 1 ≤ j) {x : L.T 1 A} {y : R.T 1 A}
    (hx : B.op.Safe x) (hy : B.Safe y) :
    B.exposure j x y ≤ B.exposure 1 x y := by
  have t := (B.adm hx hy).trend
  have h := (Sound.anti one_pos hj x y).trans (t.coe_charge one_pos).ge
  conv_rhs => rw [exposure, one_mul, t.Qr_eq one_pos, div_one]
  exact (exposure_le_exp (one_pos.trans_le hj) h).trans (exp_chord hj _)

lemma Qr_shift_left (hj : 0 < j) (x : L.T w A) (t : ℝ) (y : R.T r A) :
    B.Qr j (L.shift x t) y = B.Qr j x y * Real.exp (t / j) :=
  B.op.Qr_shift hj y x t

lemma exposure_fold_left {x' : L.T w A} (hj : 0 < j)
    (h : B.Affordable x y) (h' : B.Affordable x' y) :
    B.exposure j (x ⊔ x') y ≤ B.exposure j x y + j * B.Qr j x' y :=
  B.op.exposure_fold hj h.op h'.op

lemma Qr_mono_right {z : R.T r A} (hj : 0 < j) (hy : y ≤ z) (h : B.Affordable x z) :
    B.Qr j x y ≤ B.Qr j x z :=
  ENNReal.toReal_mono (h.Q hj) ((Q_le_iff hj).mpr (B.right.mono hj x hy))

/-- Path used in mixed estimates. -/
def trail (y z : R.T r A) (t : ℝ) : R.T r A :=
  y ⊔ R.shift z (-t)

lemma trail_zero (y z : R.T r A) :
    trail y z 0 = y ⊔ z := by
  rw [trail, neg_zero, Panel.shift_zero]

lemma le_trail (y z : R.T r A) (t : ℝ) : y ≤ trail y z t :=
  le_sup_left

lemma trail_anti (y z : R.T r A) : Antitone (trail y z) :=
  fun _ _ h => sup_le_sup le_rfl (R.shift_mono_right _ (neg_le_neg h))

lemma trail_shift (y z : R.T r A) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    trail y z t ≤ R.shift (trail y z (t+h)) h := by
  rw [trail, trail, Panel.shift_sup, Panel.shift_shift]
  exact sup_le_sup ((R.shift_zero y).ge.trans (R.shift_mono_right y hh))
    (R.shift_mono_right z (by cash))

lemma pad_trail (r) (y z : R.T 1 A) (t : ℝ) :
    R.pad r (trail y z t) = trail (R.pad r y) (R.pad r z) t := by
  rw [trail, Panel.pad_sup, Panel.pad_shift, trail]

variable {B} in
lemma Safe.trail {z : R.T r A} (hy : B.Safe y) (hz : B.Safe z) (t : ℝ) :
    B.Safe (trail y z t) :=
  hy.sup (hz.shift _)

section Ordinary

variable {b x : L.T 1 A} {y z : R.T 1 A}

lemma decay_fold (hp : B.Pair b y) (hx : B.op.Safe x) (hz : B.Safe z)
    {t : ℝ} (ht : 0 ≤ t) :
    B.exposure 1 (trail b x t) (trail y z t) ≤
      (B.Qr 1 b z + B.Qr 1 x (trail y z 0)) * Real.exp (-t) := by
  have hb := hp.op.safe
  have hy := hp.safe
  have hyz := hy.trail hz
  have h₁ := B.exposure_fold one_pos (B.aff hb hy) (B.aff hb (hz.shift (-t)))
  rw [exposure_zero (hp.q_zero _ one_pos), zero_add, one_mul, B.Qr_shift one_pos, div_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (B.Qr_mono_right one_pos (trail_anti y z ht) (B.aff hx (hyz 0))) (Real.exp_pos (-t)).le
  apply (B.exposure_fold_left one_pos (B.aff hb (hyz t))
    (B.aff (hx.shift _) (hyz t))).trans
  rw [one_mul, B.Qr_shift_left one_pos, div_one, add_mul]
  exact add_le_add h₁ h₂

lemma decay_mixed (hp : B.Pair b y) (hx : B.op.Safe x) (hz : B.Safe z)
    (hj : 0 < j) (t : ℝ) :
    Real.exp (-t / j) * (B.exposure j x (trail y z t) - B.exposure j x y) ≤
      B.exposure j (trail b x t) (trail y z t) := by
  have hb := hp.op.safe
  have hy := hp.safe
  have hbx := hb.trail hx t
  have hyz := hy.trail hz t
  have hxle : L.shift x (-t) ≤ trail b x t := le_sup_right
  have h := B.mixed hj hxle (le_trail y z t) (B.aff hbx hyz)
  rw [B.exposure_shift_left hj, B.exposure_shift_left hj,
    add_sub_add_right_eq_sub, ← mul_sub] at h
  exact h.trans (sub_le_self _
    ((exposure_zero (hp.q_zero _ hj)).ge.trans (B.D_mono hj (le_trail b x t) le_rfl hbx hy)))

lemma decay_weaken {t k d : ℝ} (ht : 0 ≤ t) (hj : 2 ≤ j) (hk : 0 ≤ k)
    (h : Real.exp (-t / j) * d ≤ k * Real.exp (-t)) :
    d ≤ k * Real.exp (-t / 2) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t / j))
  apply h.trans
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by cash)) hk

lemma decay_ordinary (hp : B.Pair b y) (hx : B.op.Safe x) (hz : B.Safe z) :
    ∃ k : ℝ, 0 < k ∧ ∀ {j t : ℝ}, 2 ≤ j → 0 ≤ t →
      B.exposure j x (trail y z t) - B.exposure j x y ≤ k * Real.exp (-t / 2) := by
  have hb := hp.op.safe
  have hy := hp.safe
  have hk : 0 < B.Qr 1 b z + B.Qr 1 x (trail y z 0) :=
    add_pos ((B.adm hb hz).trend.Qr_pos one_pos)
      ((B.adm hx (hy.trail hz 0)).trend.Qr_pos one_pos)
  refine ⟨_, hk, fun {j t} hj ht => decay_weaken ht hj hk.le ?_⟩
  exact (B.decay_mixed hp hx hz (by cash) t).trans
    ((B.ordinary_le_one (by cash) (hb.trail hx t) (hy.trail hz t)).trans
      (B.decay_fold hp hx hz ht))

end Ordinary

lemma decay {z : R.T r A} (hx : B.op.Safe x) (hy : B.Safe y) (hz : B.Safe z) :
    ∃ k : ℝ, 0 < k ∧ ∀ {j t : ℝ}, 2 ≤ j → 0 ≤ t →
      B.exposure j x (trail y z t) - B.exposure j x y ≤ k * Real.exp (-t / 2) := by
  obtain ⟨x', sx, ex⟩ := B.op.exists_safe_upper hx
  obtain ⟨z', sz, ez⟩ := B.exists_safe_upper hz
  obtain ⟨_, y', hp, ey⟩ := hy.lower
  obtain ⟨k, hk, h⟩ := B.decay_ordinary hp sx sz
  refine ⟨k, hk, fun {j t} hj ht => ?_⟩
  have hj0 : 0 < j := by cash
  have s := (hp.safe.pad r).trail (sz.pad r) t
  have hs := B.exposure_shear hj0 ex (le_trail ..) ey (B.aff (sx.pad w) s) (B.aff hx hy)
  refine (sub_le_sub_right (B.D_mono hj0 le_rfl ?_ hx (s.sup hy)) _).trans (hs.trans ?_)
  · exact sup_le le_sup_right ((R.shift_mono (-t) ez).trans (le_sup_right.trans le_sup_left))
  · rw [← pad_trail, exposure_congr (B.q_pad_both hj0 ..),
      exposure_congr (B.q_pad_both hj0 ..)]
    exact h hj ht

end OAI.NumberTheory.BSD.C02.Bilateral
