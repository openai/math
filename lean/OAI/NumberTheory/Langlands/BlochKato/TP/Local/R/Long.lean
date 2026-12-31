module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mesh parameters

Use resolution index m=L², and auxiliary losses linear in L.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Filter Topology

def ticks (L : ℕ) := L^2

lemma ticks_cast (L : ℕ) : (ticks L : ℝ) = (L:ℝ)^2 := Nat.cast_pow ..

lemma ticks_lim : Tendsto ticks atTop atTop :=
  tendsto_pow_atTop (by decide)

lemma ticks_lim' : Tendsto (fun L => (ticks L : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ticks_lim

variable {p : ℕ} {a b c : ℝ}

lemma ticks_div (hp : 1 < p) :
    Tendsto (fun L => ticks L / (p:ℝ)^L) atTop (𝓝 0) := by
  simp_rw [ticks_cast]
  exact tendsto_pow_const_div_const_pow_of_one_lt _ (by exact_mod_cast hp)

/-- Asymptotically, count divided by the denominator beats a fixed height. -/
def Long (p : ℕ) (a : ℝ) (N : ℕ → ℕ) : Prop :=
  ∃ d : ℝ, a < d ∧ ∀ᶠ L in atTop, d * (p:ℝ) ^ ticks L ≤ N L

lemma long_nat {n : ℕ} (h : a < n) : Long p a (fun L => p ^ ticks L * n) :=
  ⟨n,h,Eventually.of_forall fun L => by rw [mul_comm,Nat.cast_mul,Nat.cast_pow]⟩

lemma long_floor (hp : 1 < p) (h : a < b) :
    Long p a (fun L => ⌊b * (p:ℝ) ^ ticks L⌋₊) := by
  obtain ⟨d,had,hdb⟩ := exists_between h
  refine ⟨d,had,?_⟩
  have ht : Tendsto (fun L => (p:ℝ)^ticks L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp : 1 < (p:ℝ))).comp ticks_lim
  filter_upwards [ht.eventually (eventually_ge_atTop (1 / (b-d)))] with L hL
  have he := (div_le_iff₀' (sub_pos.mpr hdb)).mp hL
  linarith [Nat.lt_floor_add_one (b * (p:ℝ)^ticks L)]

def legTick (i : ℤ) (L : ℕ) := (i + (ticks L:ℤ)).toNat

lemma eventual_legTick (i : ℤ) :
    ∀ᶠ L in atTop, i = legTick i L - (ticks L : ℤ) := by
  filter_upwards [ticks_lim.eventually (eventually_ge_atTop (-i).toNat)] with L hL
  unfold legTick
  omega

lemma long_leg (hp : 1 < p) {i : ℤ} (h : a < (p:ℝ)^i) :
    Long p a (fun L => p ^ legTick i L) := by
  refine ⟨_,h,?_⟩
  filter_upwards [eventual_legTick i] with L hL
  have hp' : (p:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < p by omega))
  rw [← zpow_natCast, ← zpow_add₀ hp', sub_eq_iff_eq_add.mp hL.symm |>.symm,
    zpow_natCast, Nat.cast_pow]

variable {N : ℕ → ℕ}

lemma Long.tile (h : Long p a N) (hp : 1 < p) (ha : 0 ≤ a) (k : ℕ) :
    ∃ (s : ℕ) (M : ℕ → ℕ), 0 < s ∧ Long p (a/s) M ∧
      ∀ᶠ L in atTop, M L * (s+k) ≤ N L := by
  obtain ⟨d,had,hN⟩ := h
  obtain ⟨s,hs⟩ := exists_nat_gt (a*k / (d-a))
  rw [div_lt_iff₀ (sub_pos.mpr had)] at hs
  have hs' : 0 < (s:ℝ) := pos_of_mul_pos_left
    (lt_of_le_of_lt (by positivity) hs) (sub_pos.mpr had).le
  have hd := ha.trans_lt had
  have he : a/s < d/(s+k : ℝ) := by
    rw [div_lt_div_iff₀ hs' (by positivity)]
    linarith
  refine ⟨s,_,by exact_mod_cast hs',long_floor hp he,?_⟩
  filter_upwards [hN] with L hL
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul,Nat.cast_add, ← le_div_iff₀ (by positivity)]
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  gcongr

/-- Scaled separation-depth and product-depth margins.
Physical speed α, height b. Guard slope `g` and product depth beat L-linear losses. -/
lemma Long.margins {α : ℝ} (h : Long p (b/α) N) (hp : 1 < p) (hα : 0 < α) :
    ∃ (g : ℝ) (r : ℕ), b < g ∧ 0 < r ∧
      ∀ C T : ℝ, ∀ᶠ L in atTop,
        ((r:ℝ)⁻¹*b+b) * (ticks L + 2*(L:ℝ) + C + r*2) ≤ g*ticks L ∧
        T + g*ticks L < α * (ticks L * (N L:ℝ) / (p:ℝ)^ticks L - 1) := by
  obtain ⟨d,hd,hN⟩ := h
  obtain ⟨g,hg,hg'⟩ := exists_between ((div_lt_iff₀' hα).mp hd)
  have ht : Tendsto (fun r : ℕ => (r:ℝ)⁻¹*b+b) atTop (𝓝 b) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const b).add_const b
  obtain ⟨r,hr,h₀⟩ := ((ht.eventually (gt_mem_nhds hg)).and (eventually_gt_atTop 0)).exists
  let x := (r:ℝ)⁻¹*b+b
  change x < g at hr
  refine ⟨g,r,hg,h₀,fun C T => ?_⟩
  have hp' : 0 < (p:ℝ) := by exact_mod_cast show 0 < p by omega
  have t₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4*x / (g-x)))
  have t₂ := ticks_lim'.eventually (eventually_ge_atTop (2*x*(C+r*2)/(g-x)))
  have t₃ := ticks_lim'.eventually (eventually_gt_atTop ((T+α)/(α*d-g)))
  filter_upwards [hN,t₁,t₂,t₃] with L hL h₁ h₂ h₃
  constructor
  · change x * _ ≤ _
    change 2*x*(C+r*2)/(g-x) ≤ ticks L at h₂
    rw [ticks_cast] at h₂ ⊢
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hr)).mp h₁)
      (show 0 ≤ (L:ℝ) by positivity)
    have h₂ := (div_le_iff₀ (sub_pos.mpr hr)).mp h₂
    linarith only [h₁,h₂]
  · calc
      _ < α * (ticks L * d - 1) := by
        linarith only [(div_lt_iff₀ (sub_pos.mpr hg')).mp h₃]
      _ ≤ _ := by
        rw [mul_div_assoc]
        gcongr
        exact (le_div_iff₀ (by positivity)).mpr hL

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
