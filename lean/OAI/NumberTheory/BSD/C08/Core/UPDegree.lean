module

public import OAI.NumberTheory.BSD.C08.Core.UP
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C09.Relax.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD

variable {A : AC} (B : A.Bundle)

def AC.Bundle.upD : Degree B.UP := B.upLim.relax (fun _ => B.D)

class UPRelax : Prop where
  spec {A : AC} (B : A.Bundle) : B.upLim.Relax (fun _ => B.D) B.upD

namespace AC.Bundle

variable {B}

namespace UP

def Good (x : B.UP) := B.upD.reg x
def price (x : B.UP) := B.upD.d x
def deg (x : B.UP) := B.upD.extd x
def Cheap (x : B.UP) := x.deg = 0

@[simp] theorem reg_upD : B.upD.reg = Good := rfl
@[simp] theorem d_upD : B.upD.d = price := rfl
@[simp] theorem extd_upD : B.upD.extd = deg := rfl

variable {x y : B.UP}

@[simp] theorem good_bot : (⊥ : B.UP).Good := B.upD.reg_bot
@[simp] theorem good_top : (⊤ : B.UP).Good := B.upD.reg_top

theorem Good.inf (hx : x.Good) (hy : y.Good) : (x ⊓ y).Good :=
  B.upD.reg_inf hx hy
theorem Good.sup (hx : x.Good) (hy : y.Good) : (x ⊔ y).Good :=
  B.upD.reg_sup hx hy

theorem Good.supermod (hx : x.Good) (hy : y.Good) :
    x.price + y.price ≤ (x ⊓ y).price + (x ⊔ y).price :=
  B.upD.supermod hx hy

theorem Good.deg_eq (hx : x.Good) : x.deg = x.price :=
  B.upD.extd_eq hx

@[simp] theorem deg_ne_bot : x.deg ≠ ⊥ ↔ x.Good := B.upD.extd_ne_bot
@[simp] theorem deg_eq_bot : x.deg = ⊥ ↔ ¬ x.Good := B.upD.extd_eq_bot

theorem price_of_not_good (h : ¬ x.Good) : x.price = 0 :=
  B.upD.d_eq_zero h

theorem coe_le_deg {c : ℝ} : ↑c ≤ x.deg ↔ x.Good ∧ c ≤ x.price :=
  B.upD.coe_le_extd

@[simp] theorem price_bot : (⊥ : B.UP).price = 0 := B.upD.d_bot
@[simp] theorem deg_bot : (⊥ : B.UP).deg = 0 := B.upD.extd_bot
@[simp] theorem cheap_bot : (⊥ : B.UP).Cheap := deg_bot

theorem Cheap.good (h : x.Cheap) : x.Good :=
  (coe_le_deg (c := 0) |>.mp (ge_of_eq h)).1

theorem Cheap.price_eq (h : x.Cheap) : x.price = 0 :=
  WithBot.coe_eq_coe.mp (h.good.deg_eq.symm.trans h)

theorem cheap_iff : x.Cheap ↔ x.Good ∧ x.price = 0 :=
  ⟨fun h => ⟨h.good, h.price_eq⟩, fun h => h.1.deg_eq.trans (WithBot.coe_eq_coe.mpr h.2)⟩

end UP

variable {x y : B.UP} {X Y : ℝ → B.Cut}

/-- Recovery representatives. For convenience we take them good everywhere. -/
structure UP.Recovery (x : B.UP) (X : ℝ → B.Cut) : Prop where
  up : B.up X = x
  good : x.Good
  all_good (n) : B.Good (X n)
  tends : Tendsto (fun n => B.price (X n)) Rot.up (𝓝 x.price)

variable [UPRelax]

theorem UP.Good.recover (hx : x.Good) : ∃ X, x.Recovery X := by
  obtain ⟨X, rfl, h, hX⟩ := (UPRelax.spec B).recover_all hx
  exact ⟨X, rfl, hx, hX, by simpa only [one_mul, d_D, UP.d_upD] using h.tendsto⟩

variable (B)

theorem closed_upD : B.upD.Closed := (UPRelax.spec B).closed

theorem le_deg_up {c : ℝ}
    (h : ∀ t < c, ∀ᶠ n in Rot.up, ↑t ≤ B.deg (X n)) : ↑c ≤ (B.up X).deg :=
  (UPRelax.spec B).upper fun t ht => (h t ht).mono fun n hn => by
    rw [one_mul]
    exact B.coe_le_deg.mp hn

theorem price_limit {f : ℝ → ℝ} {c : ℝ} (ht : Tendsto f Rot.up (𝓝 c))
    (h : ∀ᶠ n in Rot.up, B.Good (X n) ∧ f n ≤ B.price (X n)) :
    (B.up X).Good ∧ c ≤ (B.up X).price := by
  apply UP.coe_le_deg.mp
  refine B.le_deg_up fun t ht' => ?_
  filter_upwards [h, ht.eventually (le_mem_nhds ht')] with n hn h'
  exact B.coe_le_deg.mpr ⟨hn.1, le_trans h' hn.2⟩

theorem price_upper (h : ∀ᶠ n in Rot.up, B.Good (X n)) {c : ℝ}
    (hc : (B.up X).price < c) : ∀ᶠ n in Rot.up, B.price (X n) < c := by
  by_contra h'
  have h'' : ∀ᶠ n in Rot.up, c ≤ B.price (X n) := by
    simpa only [not_lt] using Ultrafilter.eventually_not.mpr h'
  exact hc.not_ge (B.price_limit tendsto_const_nhds (h.and h'')).2

@[simp] theorem deg_fix (U : B.Cut) : (B.fix U).deg = B.deg U := by
  apply le_antisymm
  · by_cases hx : (B.fix U).Good
    · obtain ⟨X, h⟩ := hx.recover
      have ht : Tendsto X Rot.up (𝓝 U) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact B.up_eq_iff.mp h.up
      rw [hx.deg_eq]
      exact B.coe_le_deg.mpr (B.closed_D.limit ht h.tends
        (.of_forall fun n => ⟨h.all_good n, le_rfl⟩))
    · rw [UP.deg_eq_bot.mpr hx]; exact bot_le
  · by_cases h : B.Good U
    · rw [B.deg_eq h]
      exact B.le_deg_up fun _ ht => .of_forall fun _ => B.coe_le_deg.mpr ⟨h, ht.le⟩
    · rw [(B.deg_eq_bot _).mpr h]; exact bot_le

@[simp] theorem good_fix (U : B.Cut) : (B.fix U).Good ↔ B.Good U := by
  rw [← UP.deg_ne_bot, deg_fix, deg_ne_bot]

@[simp] theorem price_fix (U : B.Cut) : (B.fix U).price = B.price U := by
  by_cases h : B.Good U
  · rw [← WithBot.coe_eq_coe, ← ((B.good_fix U).mpr h).deg_eq, deg_fix, B.deg_eq h]
  · rw [UP.price_of_not_good (mt (B.good_fix U).mp h), B.price_of_not_good h]

theorem recovery_fix {U : B.Cut} (h : B.Good U) : (B.fix U).Recovery (fun _ => U) :=
  ⟨rfl, (B.good_fix _).mpr h, fun _ => h, by rw [price_fix]; exact tendsto_const_nhds⟩

@[simp] theorem price_up_top : (⊤ : B.UP).price = B.mass := by
  rw [← B.fix_top, price_fix, price_top]

namespace UP
variable {B}

theorem price_nonpos (x : B.UP) (h : B.Neutral) : x.price ≤ 0 := by
  by_cases hx : x.Good
  · obtain ⟨X, hX⟩ := hx.recover
    refine le_of_tendsto hX.tends (.of_forall fun n => ?_)
    simpa only [zero_mul] using h.slopesLE.price_le (hX.all_good n)
  · exact (price_of_not_good hx).le

theorem cheap_top (h : B.Neutral) : (⊤ : B.UP).Cheap :=
  cheap_iff.mpr ⟨good_top, by simp [h.1]⟩

theorem cheap_iff' (h : B.Neutral) : x.Cheap ↔ x.Good ∧ 0 ≤ x.price := by
  rw [cheap_iff, le_antisymm_iff, and_iff_right (price_nonpos x h)]

theorem isClosed_cheap (h : B.Neutral) : IsClosed {x : B.UP | x.Cheap} := by
  simp only [cheap_iff' h]
  exact B.closed_upD.level 0

theorem Cheap.price_le_inf (hx : x.Cheap) (hy : y.Good) (h : B.Neutral) :
    y.price ≤ (x ⊓ y).price := by
  have hs := hx.good.supermod hy
  rw [hx.price_eq, zero_add] at hs
  exact hs.trans (add_le_of_nonpos_right (price_nonpos _ h))

theorem Cheap.price_le_sup (hx : x.Cheap) (hy : y.Good) (h : B.Neutral) :
    y.price ≤ (x ⊔ y).price := by
  have hs := hx.good.supermod hy
  rw [hx.price_eq, zero_add] at hs
  exact hs.trans (add_le_of_nonpos_left (price_nonpos _ h))

theorem Cheap.inf (hx : x.Cheap) (hy : y.Cheap) (h : B.Neutral) :
    (x ⊓ y).Cheap :=
  (cheap_iff' h).mpr ⟨hx.good.inf hy.good, hy.price_eq.ge.trans (hx.price_le_inf hy.good h)⟩

theorem Cheap.sup (hx : x.Cheap) (hy : y.Cheap) (h : B.Neutral) :
    (x ⊔ y).Cheap :=
  (cheap_iff' h).mpr ⟨hx.good.sup hy.good, hy.price_eq.ge.trans (hx.price_le_sup hy.good h)⟩

end UP

theorem cheap_up (h : B.Neutral) : (B.up X).Cheap ↔ B.Cheap X := by
  constructor
  · intro hx
    obtain ⟨Y, hY⟩ := hx.good.recover
    refine Cheap.of_dist ?_ (B.up_eq_iff.mp hY.up.symm)
    refine Cheap.of_price fun ε hε => ?_
    have he : -ε < (B.up X).price := hx.price_eq.symm ▸ neg_lt_zero.mpr hε
    exact (Filter.Eventually.of_forall hY.all_good).and
      (hY.tends.eventually (le_mem_nhds he))
  · intro hx
    obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have ha (i) : ∃ y : B.UP, dist y (B.up X) ≤ ε i ∧ y.Good ∧ -ε i ≤ y.price := by
      classical
      let Y n := Classical.epsilon fun y =>
        B.Good y ∧ dist (X n) y < ε i ∧ -ε i < B.price y
      have hY : ∀ᶠ n in Rot.up, B.Good (Y n) ∧ dist (X n) (Y n) < ε i ∧ -ε i < B.price (Y n) :=
        (hx _ (hε i)).mono fun _ hn => Classical.epsilon_spec hn
      exact ⟨B.up Y, (dist_comm ..).trans_le
          (le_of_tendsto (B.up_dist X Y) (hY.mono fun _ hn => hn.2.1.le)),
        B.price_limit tendsto_const_nhds (hY.mono fun _ hn => ⟨hn.1, hn.2.2.le⟩)⟩
    choose y hd hy using ha
    have ht : Tendsto y atTop (𝓝 (B.up X)) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) hd hε')
    have ht' := hε'.neg
    rw [neg_zero] at ht'
    exact (UP.cheap_iff' h).mpr (B.closed_upD.limit ht ht' (.of_forall hy))

end AC.Bundle
end OAI.NumberTheory.BSD
