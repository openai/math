module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Numerical lemmas for three-point estimate

All depths below are normalized by the span. `lo` and `hi` in
this file are band frequency endpoints *multiplied by the span*.

An implementation simplification: in a depth step of size s, take
age grades of normalized thickness ≤ s². Also we coordinate the
band and depth subdivisions by one natural number n, taking
η = 1/n, n depth steps and hi−lo at most C·η².
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Filter Topology

/-- A depth step of size s, ending at y. Simultaneously, use an
auxiliary packet of complementary depth z at a point whose velocity
is −k relative to that of the tested packet. -/
structure Step where
  y : ℝ
  z : ℝ
  s : ℝ
  k : ℚ
  spos : 0 < s
  sy : s ≤ y
  zpos : 0 < z
  yz : y + z = 1
  kz : (k : ℝ) * z = y

/-- Upper bound in the limit. -/
def Upper {ι : Type*} (f : ι → ℝ) (l : Filter ι) (C : ℝ) : Prop :=
  ∀ b, C < b → ∀ᶠ i in l, f i < b

namespace Upper

variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {C D : ℝ}

theorem of_tendsto (h : Tendsto f l (𝓝 C)) : Upper f l C :=
  fun _ hb => h.eventually (gt_mem_nhds hb)

theorem bound (h : Upper g l C) (hle : ∀ᶠ i in l, f i ≤ g i) : Upper f l C :=
  fun b hb => (hle.and (h b hb)).mono fun _ h => lt_of_le_of_lt h.1 h.2

theorem mono (h : Upper f l C) (hle : C ≤ D) : Upper f l D :=
  fun b hb => h b (hle.trans_lt hb)

theorem add (hf : Upper f l C) (hg : Upper g l D) : Upper (fun i => f i + g i) l (C + D) := by
  intro b hb
  obtain ⟨c, h1, h2⟩ := exists_between (show C < b - D by linarith)
  filter_upwards [hf c h1, hg (b-c) (by linarith)] with _ hf' hg'
  linarith

theorem zero_limit (h : ∀ n : ℕ, 0 < n → Upper f l (C * (n:ℝ)⁻¹))
    (hn : ∀ᶠ i in l, 0 ≤ f i) : Tendsto f l (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => hn.mono (fun _ hi => hb.trans_le hi), ?_⟩
  intro b hb
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C/b))
  obtain ⟨hn, hb'⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀' hb] at hb'
  exact h n (by exact_mod_cast hn) b ((mul_inv_lt_iff₀ hn).mpr hb')

end Upper

namespace Step
variable (t : Step)

theorem ypos : 0 < t.y := t.spos.trans_le t.sy
theorem y_lt : t.y < 1 := by rw [← t.yz]; exact lt_add_of_pos_right _ t.zpos
theorem z_lt : t.z < 1 := by rw [← t.yz]; exact lt_add_of_pos_left _ t.ypos
theorem kpos : 0 < (t.k : ℝ) :=
  pos_of_mul_pos_left (t.kz.symm ▸ t.ypos) t.zpos.le
theorem sq_le : t.s^2 ≤ t.s :=
  pow_two t.s ▸ mul_le_of_le_one_right t.spos.le (t.sy.trans t.y_lt.le)

/-- Total gain lower bound: `b1`, `b2`, `b3` are `lo` times contact bills,
`R` the ambient rank, `x` rank (dual) of the tested cut D. -/
def gain (b1 b2 b3 R x : ℝ) : ℝ :=
  (t.z * x - 2 * t.s^2 * R) * b1 +
    (t.y * R - x) * ((t.y - 3*t.s)*b2 + (t.z - 3*t.s)*b3)

theorem gain_add (b1 b2 b3 R S x x' : ℝ) :
    t.gain b1 b2 b3 (R + S) (x + x') =
      t.gain b1 b2 b3 R x + t.gain b1 b2 b3 S x' := by
  unfold gain; ring

def coeff (T b1 b2 b3 : ℝ) : ℝ :=
  t.z*b1 - ((t.y - 3*t.s)*b2 + (t.z - 3*t.s)*b3) - T

/-- Error in a quota increment per ambient rank after bounding
the effect of the partial packet by an endpoint maximum.
`p`, `q` are `hi` times heights. -/
def error (T p q b1 b2 b3 : ℝ) : ℝ :=
  t.y*p + t.z*q - (t.z*t.y - 2*t.s^2)*b1 +
    t.s * max (t.coeff T b1 b2 b3) 0

theorem error_bound {R x : ℝ} (hlo : (t.y - t.s)*R ≤ x) (hhi : x ≤ t.y*R)
    (T p q b1 b2 b3 : ℝ) :
    t.y * R * p + t.z * R * q - t.gain b1 b2 b3 R x - T * (t.y*R - x) ≤
      R * t.error T p q b1 b2 b3 := by
  have hm : t.coeff T b1 b2 b3 * (t.y*R - x) ≤
      max (t.coeff T b1 b2 b3) 0 * (t.s*R) :=
    mul_le_mul (le_max_left ..) (by linear_combination hlo)
      (sub_nonneg.mpr hhi) (le_max_right ..)
  unfold gain error
  unfold coeff at *
  linear_combination hm

private theorem error_scale (T p q b1 b2 b3 : ℝ) {H : ℝ} (hH : 0 < H) :
    t.error T p q b1 b2 b3 / H =
    t.error (T/H) (p/H) (q/H) (b1/H) (b2/H) (b3/H) := by
  unfold error
  have hc : t.coeff (T/H) (b1/H) (b2/H) (b3/H) = t.coeff T b1 b2 b3 / H := by
    unfold coeff; ring
  rw [hc, show max (t.coeff T b1 b2 b3 / H) 0 = max (t.coeff T b1 b2 b3) 0 / H by
      rw [← max_div_div_right hH.le, zero_div]]
  ring

private theorem identities :
    (1+(t.k : ℝ))^2 * t.z = 1 + (t.k : ℝ) ∧
    t.y * (1 + (t.k : ℝ)) = t.k ∧
    t.y + t.z * (t.k : ℝ)^2 = t.k := by
  have h : t.y * (1 + (t.k : ℝ)) = t.k := by
    linear_combination (t.k : ℝ) * t.yz - t.kz
  refine ⟨?_, h, ?_⟩
  · linear_combination (1+(t.k : ℝ)) * t.yz + (1+(t.k : ℝ)) * t.kz
  · linear_combination h + (t.k : ℝ) * t.kz

private theorem coeff_bound {lo T : ℝ} (hl : 0 ≤ lo) (hT : lo ≤ T) :
    max (t.coeff T (lo*(1+(t.k : ℝ))^2) lo (lo*(t.k : ℝ)^2)) 0 ≤
      3*t.s*lo*(1+(t.k : ℝ)^2) := by
  have hs := t.spos
  refine max_le ?_ (by positivity)
  obtain ⟨e, -, e'⟩ := t.identities
  unfold coeff
  linear_combination lo * e - lo * e' + hT

def poly (x : ℝ) : ℝ := 2*(1+x)^2 + 3*(1+x^2)

private theorem error_at {lo T : ℝ} (hl : 0 ≤ lo) (hT : lo ≤ T) (hi : ℝ) :
    t.error T hi (hi*(t.k : ℝ)^2) (lo*(1+(t.k : ℝ))^2) lo (lo*(t.k : ℝ)^2) ≤
    (t.k : ℝ) * (hi-lo) + poly t.k * lo * t.s^2 := by
  have he := t.coeff_bound hl hT
  have hs := t.spos
  obtain ⟨e, e', e''⟩ := t.identities
  unfold error poly
  linear_combination t.s * he + hi * e'' - t.y * lo * e - lo * e'

/-- Cost constant for depth steps through α. -/
def cap (α : ℝ) : ℝ := (1-α)⁻¹ + poly ((1-α)⁻¹)

private theorem error_limit {lo hi C η α : ℝ}
    (hl : 0 ≤ lo) (hlC : lo ≤ C) (hw : hi - lo ≤ C * η^2)
    (hy : t.y ≤ α) (hα : α < 1) (hs : t.s ≤ η) :
    t.error C hi (hi*(t.k : ℝ)^2) (lo*(1+(t.k : ℝ))^2) lo (lo*(t.k : ℝ)^2) ≤
      cap α * C * η^2 := by
  let K := (1-α)⁻¹
  have hK : (t.k : ℝ) ≤ K := by
    rw [show K = 1/(1-α) by rw [one_div]]
    apply (le_div_iff₀ (by linarith)).mpr
    calc
      _ ≤ (t.k : ℝ)*t.z := mul_le_mul_of_nonneg_left (by linarith [t.yz]) t.kpos.le
      _ ≤ 1 := t.kz.trans_le t.y_lt.le
  have hC := hl.trans hlC
  have hk := t.kpos
  have hA : (t.k : ℝ) * (hi-lo) ≤ K * (C * η^2) :=
    (mul_le_mul_of_nonneg_left hw hk.le).trans
      (mul_le_mul_of_nonneg_right hK (by positivity))
  have hB : poly t.k * lo * t.s^2 ≤ poly K * C * η^2 := by
    have := t.spos
    unfold poly
    gcongr
  exact (t.error_at hl hlC hi).trans ((add_le_add hA hB).trans
    (le_of_eq (by unfold cap; dsimp only [K]; ring)))

/-- Asymptotic step bound, given an exact error inequality in terms
of heights and contacts having known leading terms. -/
theorem asymptotic {ι : Type*} {l : Filter ι} {H p q b1 b2 b3 g : ι → ℝ}
    {lo hi C η α R : ℝ}
    (hl : 0 ≤ lo) (hlC : lo ≤ C) (hw : hi - lo ≤ C * η^2)
    (hy : t.y ≤ α) (hα : α < 1) (hs : t.s ≤ η) (hR : 0 ≤ R)
    (hH : Tendsto H l atTop)
    (hp : Tendsto (fun i => p i / H i) l (𝓝 hi))
    (hq : Tendsto (fun i => q i / H i) l (𝓝 (hi*(t.k : ℝ)^2)))
    (h1 : Tendsto (fun i => b1 i / H i) l (𝓝 (lo*(1+(t.k : ℝ))^2)))
    (h2 : Tendsto (fun i => b2 i / H i) l (𝓝 lo))
    (h3 : Tendsto (fun i => b3 i / H i) l (𝓝 (lo*(t.k : ℝ)^2)))
    (hg : ∃ K : ℝ, ∀ᶠ i in l, g i ≤ K + R * t.error (C * H i)
      (p i) (q i) (b1 i) (b2 i) (b3 i)) :
    Upper (fun i => g i / H i) l (R * (cap α * C * η^2)) := by
  have hc := (((h1.const_mul t.z).sub
      ((h2.const_mul (t.y - 3*t.s)).add (h3.const_mul (t.z - 3*t.s)))).sub
      (tendsto_const_nhds (x := C))).max (tendsto_const_nhds (x := 0))
  have he : Tendsto (fun i => t.error C (p i/H i) (q i/H i) (b1 i/H i) (b2 i/H i) (b3 i/H i)) l
      (𝓝 (t.error C hi (hi*(t.k : ℝ)^2) (lo*(1+(t.k : ℝ))^2) lo (lo*(t.k : ℝ)^2))) :=
    (((hp.const_mul _).add (hq.const_mul _)).sub (h1.const_mul _)).add (hc.const_mul _)
  obtain ⟨K, hK⟩ := hg
  have he' := (tendsto_const_nhds (x := K)).div_atTop hH
  have hm := he'.add (he.const_mul R)
  rw [zero_add] at hm
  apply Upper.bound ((Upper.of_tendsto hm).mono (mul_le_mul_of_nonneg_left
    (t.error_limit hl hlC hw hy hα hs) hR))
  filter_upwards [hK, hH.eventually (eventually_gt_atTop 0)] with i hi hpos
  have h := div_le_div_of_nonneg_right hi hpos.le
  rwa [add_div, mul_div_assoc R, t.error_scale _ _ _ _ _ _ hpos,
    mul_div_cancel_right₀ _ hpos.ne'] at h

/-- Telescoping of step bounds, taking n steps. -/
theorem iterate {ι : Type*} {l : Filter ι} (g : ℝ → ι → ℝ) (H : ι → ℝ)
    {R C : ℝ} (n : ℕ) (hn : 0 < n) (a : ℚ) (ha : 0 < (a : ℝ)) (ha' : (a : ℝ) < 1)
    (zero : Upper (fun i => g 0 i / H i) l 0)
    (step : ∀ t : Step, t.y ≤ (a : ℝ) → t.s ≤ (n:ℝ)⁻¹ →
      Upper (fun i => (g t.y i - g (t.y-t.s) i) / H i)
        l (R * (cap a * C * ((n:ℝ)⁻¹)^2))) :
    Upper (fun i => g a i / H i) l (R * (cap a * C * (n:ℝ)⁻¹)) := by
  let s := (a:ℝ) / n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < s := div_pos ha hn'
  have hs' : s ≤ (n:ℝ)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right ha'.le hn'.le
  have hend : n*s = (a:ℝ) := mul_div_cancel₀ _ hn'.ne'
  have ih (j : ℕ) (hj : j ≤ n) : Upper (fun i => g (j*s) i / H i)
      l (j * (R * (cap a * C * ((n:ℝ)⁻¹)^2))) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      let y := (j.succ:ℝ)*s
      have sy : s ≤ y := le_mul_of_one_le_left hs.le (by exact_mod_cast j.succ_pos)
      have hy : y ≤ (a:ℝ) := by
        rw [← hend]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs.le
      have hz : 0 < 1-y := by linarith
      let u := (j.succ:ℚ)*(a/n)
      have hu : (u:ℝ) = y := by simp [u, y, s]
      let t : Step := ⟨y, 1-y, s, u/(1-u), hs, sy, hz, by ring, by
        rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, hu, div_mul_cancel₀ _ hz.ne']⟩
      have h := step t hy hs'
      have he : t.y - t.s = j*s := by simp [t, y, add_mul]
      rw [he] at h
      have h' := (ih (Nat.le_of_succ_le hj)).add h
      simpa only [← add_div, add_sub_cancel, add_mul, one_mul, Nat.cast_succ, t, y] using h'
  have h := ih n le_rfl
  rw [hend] at h
  exact h.mono (le_of_eq (by field_simp))

end Step
end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
