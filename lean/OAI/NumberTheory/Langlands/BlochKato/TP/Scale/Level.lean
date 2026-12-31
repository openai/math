module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer

/-!
# Matching prime power precisions
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter
open scoped ENNReal Topology

def height (p i : ℕ) : ℕ := ⌈unit i / Real.log p⌉₊

def level (p i : ℕ) : ℕ := p ^ height p i

abbrev Level (p : ℕ) : HZ := uf.cls fun i => (level p i : ℤ)

lemma tendsto_of_approx {x : ℕ → ℝ} {a : ℝ} (h : uf.cls x ≈ₙ uf.std a) :
    Tendsto x uf.f (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp_rw [Real.dist_eq]
  growth [he, h]

lemma weight_tendsto_of_approx {x : ℕ → ℝ} {a : ℝ}
    (h : uf.cls x / uf.cls unit ≈ₙ uf.std a) :
    Tendsto (fun i => weight i * ENNReal.ofReal (x i)) uf.f (𝓝 (ENNReal.ofReal a)) := by
  have e : uf.cls (fun i => (unit i)⁻¹ * x i) = uf.cls x / uf.cls unit := by
    ultra with i
    rw [div_eq_mul_inv, mul_comm]
  rw [← e] at h
  refine (ENNReal.tendsto_ofReal (tendsto_of_approx h)).congr' (Eventually.of_forall fun i => ?_)
  exact ENNReal.ofReal_mul (inv_nonneg.mpr (unit_pos i).le)

lemma huge_unit : Huge (uf.cls unit) := by growth unfold [unit, q] [huge_N]

variable {p : ℕ}

lemma height_pos (hp : 1 < p) (i : ℕ) : 0 < height p i :=
  Nat.ceil_pos.mpr (div_pos (unit_pos i) (Real.log_pos (by exact_mod_cast hp)))

lemma level_pos (hp : 1 < p) (i : ℕ) : 0 < level p i := pow_pos (by omega) _

lemma height_tendsto (hp : 1 < p) : Tendsto (height p) uf.f atTop := by
  refine tendsto_atTop.2 fun k => ?_
  growth unfold [height] [hp, huge_unit]

lemma height_le (hp : 1 < p) (i : ℕ) : height p i ≤ i + 1 := by
  apply Nat.ceil_le.mpr
  rw [unit_eq, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ (Real.log_pos (by exact_mod_cast hp))]
  gcongr
  exact_mod_cast hp

lemma log_level_bounds (hp : 1 < p) (i : ℕ) :
    unit i ≤ Real.log (level p i) ∧ Real.log (level p i) < unit i + Real.log p := by
  rw [level, Nat.cast_pow, Real.log_pow, height]
  have hp' := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  refine ⟨(div_le_iff₀ hp').mp (Nat.le_ceil _), ?_⟩
  rw [← lt_div_iff₀ hp', add_div, div_self hp'.ne']
  exact Nat.ceil_lt_add_one (div_nonneg (unit_pos i).le hp'.le)

lemma level_bounds (hp : 1 < p) (i : ℕ) :
    q i ≤ level p i ∧ level p i < q i * p := by
  obtain ⟨a,b⟩ := log_level_bounds hp i
  have q' : (0:ℝ) < q i := by exact_mod_cast Nat.zero_lt_of_lt (q_gt_one i)
  have p' : (0:ℝ) < p := by exact_mod_cast Nat.zero_lt_of_lt hp
  have l' : (0:ℝ) < level p i := by exact_mod_cast level_pos hp i
  rw [unit, ← Real.log_mul q'.ne' p'.ne'] at b
  constructor
  · exact_mod_cast (Real.log_le_log_iff q' l').mp a
  · exact_mod_cast (Real.log_lt_log_iff l' (mul_pos q' p')).mp b

lemma Q_le_Level (hp : 1 < p) : Q.intReal ≤ (Level p).intReal := by
  unfold Q Level
  ultra with i
  exact_mod_cast (level_bounds hp i).1

lemma Level_lt (hp : 1 < p) : (Level p).intReal < Q.intReal * uf.std (p:ℝ) := by
  unfold Q Level
  ultra with i
  exact_mod_cast (level_bounds hp i).2

lemma approx_log_level (hp : 1 < p) :
    uf.cls (fun i => Real.log (level p i)) / uf.cls unit ≈ₙ 1 := by
  growth [Eventually.of_forall (f := uf.f) (log_level_bounds hp), huge_unit]

lemma level_dvd_dg (hp : 1 < p) : ∀ᶠ i in uf.f, level p i ∣ dg i := by
  filter_upwards [uf_le (eventually_ge_atTop p)] with i hi
  have := le_roof i
  exact pow_dvd_dg i (by omega) (by omega) ((height_le hp i).trans (by omega))

lemma level_dvd_mg (hp : 1 < p) : ∀ᶠ i in uf.f, level p i ∣ mg i :=
  (level_dvd_dg hp).mono fun _ e => e.trans (dvd_pow_self _ (by omega))

lemma den_Level (hp : 1 < p) : Den (Level p) := by
  apply den_D.of_dvd
  · unfold Level
    ultra with i
    exact_mod_cast level_pos hp i
  · exact (cls_dvd _ _).mpr ((level_dvd_dg hp).mono fun _ => Int.ofNat_dvd.mpr)

/-- A little factor a (larger than any QP) which knocks the precision b
below the top cutoff. -/
lemma Level_split (hp : 1 < p) :
    ∃ a b : HZ, Den a ∧ Den b ∧ Level p = b*a ∧
      (∀ c, QP c → c < a.intReal) ∧ a.intReal.log ≺ₙ uf.cls unit ∧ b.intReal ≤ topCut := by
  let k := fun i : ℕ => ⌈(i:ℝ) ^ (3/4 : ℝ)⌉₊
  let a := uf.cls fun i => (p : ℤ) ^ k i
  let b := uf.cls fun i => (p : ℤ) ^ (height p i - k i)
  have h : ∀ᶠ i in uf.f, k i ≤ height p i := by
    growth unfold [height, unit, q] [hp, huge_N]
  have e : Level p = b*a := by
    unfold Level b a; ultra
    filter_upwards [h] with i hi
    rw [← pow_add, Nat.sub_add_cancel hi, level, Nat.cast_pow]
  have ha : 0 < a := by unfold a; ultra with i; positivity
  have hb : 0 < b := by unfold b; ultra with i; positivity
  have den := den_Level hp
  rw [e] at den
  refine ⟨a, b, den.of_dvd ha (dvd_mul_left ..), den.of_dvd hb (dvd_mul_right ..), e, ?_, ?_, ?_⟩
  · intro c hc
    growth +allPairs [hp, huge_N, hc]
  · growth unfold [unit, q] [hp, huge_N]
  · have h₁ : uf.std (p:ℝ) ≤ (-N.sqrt).exp * a.intReal := by growth [hp, huge_N]
    have h₂ : b.intReal * a.intReal = (Level p).intReal := by rw [e]; ultra; simp
    have ha' : 0 < a.intReal := by growth [hp]
    apply le_of_mul_le_mul_right _ ha'
    rw [h₂, topCut, mul_assoc]
    exact (Level_lt hp).le.trans (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans den_Q.one_le))

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
