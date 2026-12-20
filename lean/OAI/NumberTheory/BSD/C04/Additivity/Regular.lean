module
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.WithTop
public import Mathlib.Order.Filter.AtTopBot.Archimedean

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.C04

variable {L K : Type*} [RankLat L] [RankLat K]

structure BasicCost (h : L → WithTop ℝ) : Prop where
  nonneg (x) : 0 ≤ h x
  bot : h ⊥ = 0

/-- Greatest n-Lipschitz minorant (of a basic cost). -/
def regCost (h : L → WithTop ℝ) (n : ℕ) (x : L) : ℝ :=
  sInf {a | ∃ (y : L) (c : ℝ), h y ≤ c ∧ a = c + n * dist x y}

namespace BasicCost

variable {h : L → WithTop ℝ} (hh : BasicCost h)
include hh

lemma le_reg {a : ℝ} {n : ℕ} {x : L}
    (b : ∀ y (c : ℝ), h y ≤ c → a ≤ c + n * dist x y) : a ≤ regCost h n x := by
  refine le_csInf ⟨_, ⊥, 0, hh.bot.le, rfl⟩ ?_
  rintro _ ⟨y, c, h, rfl⟩
  exact b y c h

lemma reg_le (n : ℕ) (x : L) {y : L} {c : ℝ}
    (hy : h y ≤ c) : regCost h n x ≤ c + n * dist x y := by
  refine csInf_le ⟨0, ?_⟩ ⟨y, c, hy, rfl⟩
  rintro _ ⟨z, b, hb, rfl⟩
  exact add_nonneg (WithTop.coe_nonneg.mp ((hh.nonneg z).trans hb)) (by positivity)

lemma approx {a : ℝ} {n : ℕ} {x : L} (ha : regCost h n x < a) :
    ∃ (y : L) (c : ℝ), h y ≤ c ∧ c + n * dist x y < a := by
  by_contra! hn
  exact ha.not_ge (hh.le_reg hn)

lemma reg_le' (n : ℕ) (x y : L) :
    ↑(regCost h n x) ≤ h y + ↑((n : ℝ) * dist x y) := by
  cases e : h y
  · simp
  exact WithTop.coe_le_coe.mpr (hh.reg_le n x e.le)

lemma reg_nonneg (n : ℕ) (x : L) : 0 ≤ regCost h n x :=
  hh.le_reg fun y _ hy => add_nonneg
    (WithTop.coe_nonneg.mp ((hh.nonneg y).trans hy)) (by positivity)

lemma reg_le_self (n : ℕ) (x : L) : ↑(regCost h n x) ≤ h x := by
  simpa using hh.reg_le' n x x

lemma reg_zero (n : ℕ) {x : L} (hx : h x = 0) : regCost h n x = 0 :=
  le_antisymm (WithTop.coe_le_coe.mp ((hh.reg_le_self n x).trans hx.le)) (hh.reg_nonneg n x)

lemma reg_bot (n : ℕ) : regCost h n ⊥ = 0 := hh.reg_zero n hh.bot

lemma reg_mono : Monotone (regCost h) :=
  fun _ _ h x => hh.le_reg fun _ _ hy =>
    (hh.reg_le _ x hy).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) dist_nonneg))

lemma reg_lip (n : ℕ) : LipschitzWith ↑n (regCost h n) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  rw [NNReal.coe_natCast, ← sub_le_iff_le_add]
  refine hh.le_reg fun z b hz => ?_
  rw [sub_le_iff_le_add, add_assoc, ← mul_add, add_comm (dist y z)]
  exact (hh.reg_le n x hz).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (dist_triangle x y z) (by positivity)))

lemma tendsto_reg (lsc : LowerSemicontinuous h) (x : L) :
    Tendsto (fun n => (regCost h n x : WithTop ℝ)) atTop (𝓝 (h x)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    .of_forall fun n => (hh.reg_le_self n x).trans_lt hb⟩
  obtain ⟨b, hab, hb⟩ := WT.between ha
  obtain ⟨ε, hε, hl⟩ := Metric.eventually_nhds_iff.mp (lsc x _ hb)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b/ε))]
    with n hn
  refine hab.trans_le (WithTop.coe_le_coe.mpr (hh.le_reg fun y c hy => ?_))
  rw [dist_comm]
  rcases lt_or_ge (dist y x) ε with e | e
  · exact (WithTop.coe_le_coe.mp ((hl e).le.trans hy)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact ((div_le_iff₀ hε).mp hn).trans
      ((mul_le_mul_of_nonneg_left e (by positivity)).trans
        (le_add_of_nonneg_left (WithTop.coe_nonneg.mp ((hh.nonneg y).trans hy))))

lemma tendsto_reg_real (lsc : LowerSemicontinuous h) {x : L} (hx : h x ≠ ⊤) :
    Tendsto (fun n => regCost h n x) atTop (𝓝 ((h x).untopD 0)) :=
  (WithTop.tendsto_untopD 0 hx).comp (hh.tendsto_reg lsc x)

lemma le_sum_reg {g : K → WithTop ℝ} (hg : BasicCost g)
    {a : ℝ} {n : ℕ} {x : L} {y : K}
    (hb : ∀ x' y', ↑a ≤ h x' + g y' + ↑(n * (dist x x' + dist y y'))) :
    a ≤ regCost h n x + regCost g n y := by
  rw [← sub_le_iff_le_add]
  refine hh.le_reg fun x' b hx => ?_
  rw [sub_le_comm]
  refine hg.le_reg fun y' c hy => ?_
  rw [sub_le_iff_le_add, add_comm, add_add_add_comm b, ← mul_add]
  rw [← WithTop.coe_le_coe, WithTop.coe_add, WithTop.coe_add]
  exact (hb x' y').trans (add_le_add (add_le_add hx hy) le_rfl)

omit hh in
lemma contraction (s : L → K → L) (t : L → K → K)
    (hs : Monotone (Function.uncurry s)) (ht : Monotone (Function.uncurry t))
    (len_eq : ∀ x y, len (s x y) + len (t x y) = len x + len y)
    (x x' : L) (y y' : K) :
    dist (s x y) (s x' y') + dist (t x y) (t x' y') ≤ dist x x' + dist y y' := by
  simp only [dist_eq_d1, d1_eq_sub]
  have l : (x ⊓ x', y ⊓ y') ≤ (x,y) := ⟨inf_le_left, inf_le_left⟩
  have l' : (x ⊓ x', y ⊓ y') ≤ (x',y') := ⟨inf_le_right, inf_le_right⟩
  have r : (x,y) ≤ (x ⊔ x', y ⊔ y') := ⟨le_sup_left, le_sup_left⟩
  have r' : (x',y') ≤ (x ⊔ x', y ⊔ y') := ⟨le_sup_right, le_sup_right⟩
  rw [sub_add_sub_comm, sub_add_sub_comm (len (x ⊔ x')), ← len_eq (x ⊓ x'), ← len_eq (x ⊔ x')]
  exact sub_le_sub
    (add_le_add (len_mono (sup_le (hs r) (hs r'))) (len_mono (sup_le (ht r) (ht r'))))
    (add_le_add (len_mono (le_inf (hs l) (hs l'))) (len_mono (le_inf (ht l) (ht l'))))

variable {g : K → WithTop ℝ} {s : L → K → L} {t : L → K → K}

/-- Transfer arrow inequality with a surcharge: pay extra regularization parameter
for lack of continuity of surcharge. -/
lemma exchange_shift (hg : BasicCost g)
    (hs : Monotone (Function.uncurry s)) (ht : Monotone (Function.uncurry t))
    (len_eq : ∀ x y, len (s x y) + len (t x y) = len x + len y)
    (n k : ℕ) (x : L) (y : K) (w : ℝ)
    (cost : ∀ u v, h (s u v) + g (t u v) + ↑w ≤
        h u + g v + ↑(k * (dist x u + dist y v))) :
    regCost h n (s x y) + regCost g n (t x y) + w ≤
      regCost h (n+k) x + regCost g (n+k) y := by
  refine hh.le_sum_reg hg fun u v => ?_
  rw [WithTop.coe_add, WithTop.coe_add]
  refine le_trans (add_le_add (add_le_add (hh.reg_le' _ _ (s u v))
    (hg.reg_le' _ _ (t u v))) le_rfl) ?_
  rw [add_add_add_comm, add_right_comm, ← WithTop.coe_add, ← mul_add]
  refine le_trans (add_le_add (cost u v) le_rfl) ?_
  rw [add_assoc, ← WithTop.coe_add, Nat.cast_add, add_comm (n:ℝ), add_mul]
  exact add_le_add le_rfl (WithTop.coe_le_coe.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (contraction s t hs ht len_eq ..) (by positivity))))

lemma exchange (hg : BasicCost g)
    (hs : Monotone (Function.uncurry s)) (ht : Monotone (Function.uncurry t))
    (len_eq : ∀ x y, len (s x y) + len (t x y) = len x + len y)
    (cost : ∀ u v, h (s u v) + g (t u v) ≤ h u + g v)
    (n : ℕ) (x : L) (y : K) :
    regCost h n (s x y) + regCost g n (t x y) ≤ regCost h n x + regCost g n y := by
  simpa only [add_zero] using hh.exchange_shift hg hs ht len_eq n 0 x y 0 (by simpa using cost)

lemma reg_submod (hm : ∀ x y, h (x ⊓ y) + h (x ⊔ y) ≤ h x + h y)
    (n : ℕ) (x y : L) :
    regCost h n (x ⊓ y) + regCost h n (x ⊔ y) ≤ regCost h n x + regCost h n y :=
  hh.exchange (s := (· ⊓ ·)) (t := (· ⊔ ·)) hh
    (fun _ _ l => inf_le_inf l.1 l.2)
    (fun _ _ l => sup_le_sup l.1 l.2)
    len_val hm n x y

end BasicCost

end OAI.NumberTheory.BSD.C04
