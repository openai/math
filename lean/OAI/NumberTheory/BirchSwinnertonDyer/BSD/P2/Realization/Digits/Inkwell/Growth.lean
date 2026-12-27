module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell
open _root_.CategoryTheory CategoryTheory Limits
open Probe Probe.RAb
open scoped ENNReal

/-- Truncated log. -/
def lg (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.log t)

theorem lg_fin (t : ℝ) : lg t ≠ ∞ := ENNReal.ofReal_ne_top

theorem lg_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    lg (s*t) ≤ lg s + lg t := by
  unfold lg
  rw [Real.log_mul hs.ne' ht.ne']
  exact ENNReal.ofReal_add_le

theorem lg_third {s : ℝ} (hs : 0 < s) : lg s ≤ lg (s/3) + lg 3 :=
  (congrArg lg (div_mul_cancel₀ s (show (3:ℝ) ≠ 0 by norm_num)).symm).le.trans
    (lg_mul (by positivity) (by norm_num))

theorem lg_pow (q k : ℕ) : lg ((q : ℝ)^k) = k * lg q := by
  simp [lg, Real.log_pow, ENNReal.ofReal_mul]

variable {P : Probe} {L M : P.RAb}

structure Slab (L : P.RAb) where
  B : ℝ → L.Part
  mono : Monotone B
  tiny {t} : t < 1 → B t ≤ 0
  add {s t} : 0 ≤ s → 0 ≤ t → B s + B t ≤ B (s+t)
  scale {n : ℕ} (hn : 0 < n) (t) : (B (n*t)).preimage (n • 𝟙 L) = B t
  H : L.Part
  group : H.IsGroup
  sat {n : ℕ} (hn : 0 < n) : H.preimage (n • 𝟙 L) = H
  bill : ℝ≥0∞
  fin : bill ≠ ∞
  grow (t : ℝ) (ht : 0 < t) : lg t ≤ h (H ⊓ B t) 0 + bill

/-- A reduction map. -/
structure Window (S : Slab L) (M : P.RAb) (m : ℕ) where
  pos : 0 < m
  π : L ⟶ M
  exact : (0 : M.Part).preimage π = (⊤ : L.Part).image (m • 𝟙 L)
  size : h (S.H.image π) 0 = lg m

/-- The error allowed in the growth estimates and both digit estimates. -/
def Slab.extra (S : Slab L) := S.bill + lg 3

theorem Slab.extra_fin (S : Slab L) : S.extra ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨S.fin,lg_fin _⟩

variable {S : Slab L} {m : ℕ}

/-- A trial, comparing the reduced H with an arbitrary J. -/
structure Attempt (S : Slab L) (M : P.RAb) (m : ℕ) extends Window S M m where
  J : M.Part
  group : J.IsGroup

namespace Attempt

variable (A : Attempt S M m)

def a := h (S.H.image A.π) A.J
def b := h A.J (S.H.image A.π)
def Y := A.J.preimage A.π
def X (t : ℝ) := A.Y ⊓ S.B t
def core (t : ℝ) := S.H ⊓ A.X t

theorem groupY : A.Y.IsGroup := A.group.preimage _

theorem monoX : Monotone A.X := fun _ _ ht => inf_le_inf_left _ (S.mono ht)

theorem monoCore : Monotone A.core := fun _ _ ht => inf_le_inf_left _ (A.monoX ht)

theorem addX {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    A.X s + A.X t ≤ A.X (s+t) :=
  le_inf ((add_le_add inf_le_left inf_le_left).trans A.groupY.add_self.le)
    ((add_le_add inf_le_right inf_le_right).trans (S.add hs ht))

private theorem split {D E : M.Part} (hd : D.IsGroup) (he : E.IsGroup) :
    h D 0 = h D E + h (D ⊓ E) 0 :=
  (h_trans_group ((add_le_add_right inf_le_left _).trans hd.add_self.le)
    (hd.inf he) (Part.nonneg _)).trans (by rw [h_inf_self])

theorem gap : h A.J 0 + A.a = A.b + lg m := by
  let Hm := S.H.image A.π
  have hg : Hm.IsGroup := S.group.image _
  rw [← A.size, split A.group hg, split hg A.group, inf_comm A.J]
  exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))

/-- Growth inside the graph. -/
theorem inside (t : ℝ) (ht : 0 < t) :
    lg t ≤ h (A.core t) 0 + A.a + S.bill := by
  refine (S.grow t ht).trans (add_le_add_left ?_ _)
  rw [add_comm, a, h_image]
  refine (h_triangle_inf _ A.Y _).trans
    (add_le_add (h_mono_left inf_le_left A.Y) ?_)
  rw [inf_assoc, inf_comm _ A.Y]
  exact le_rfl

end Attempt

/-- Reduction fiber bound; no injectivity needed on multiplication. -/
theorem Window.reduce (W : Window S M m) (T : L.Part) :
    h T 0 ≤ h (T.image W.π) 0 + h (T.preimage (m • 𝟙 L)) 0 := by
  rw [h_image, W.exact]
  refine (h_triangle_inf ..).trans (add_le_add le_rfl ?_)
  rw [inf_comm, ← Part.image_preimage]
  simpa only [Part.image_zero] using h_image_le _ 0 (m • 𝟙 L)

namespace Attempt

variable (A : Attempt S M m)

/-- Reduction on a small ball has zero fiber. -/
theorem small (t : ℝ) (ht : t < 1) : h (A.X (m*t)) 0 ≤ h A.J 0 := by
  refine (A.reduce _).trans ?_
  have zero : h ((A.X (m*t)).preimage (m • 𝟙 L)) 0 = 0 := by
    rw [h_eq_zero, X, Part.preimage_inf, S.scale A.pos]
    exact inf_le_right.trans (S.tiny ht)
  rw [zero, add_zero]
  exact h_mono_left ((Part.gc ..).mpr inf_le_left) _

theorem pad :
    h (A.X (m/3)) S.H + h (A.core (m/3)) 0 ≤ h A.J 0 := by
  let r : ℝ := m/3
  have hr : 0 ≤ r := by unfold r; positivity
  have eq : (m : ℝ) * (2/3) = r+r := by unfold r; ring
  calc
    _ ≤ h (A.X r) (0 - A.core r) + h (A.core r) 0 := add_le_add_left (h_anti_right _
      ((Part.sub_mono (Part.nonneg _) inf_le_left).trans S.group.sub_self.le)) _
    _ ≤ h (A.X r + A.core r) 0 := h_shear ..
    _ ≤ h (A.X (r+r)) 0 := h_mono_left
      ((add_le_add le_rfl inf_le_right).trans (A.addX hr hr)) _
    _ ≤ _ := eq ▸ A.small (2/3) (by norm_num)

/-- Growth outside the graph, bounded in terms of the other half of the gap. -/
theorem outside : h (A.X (m/3)) S.H ≤ A.b + S.extra := by
  have hm : (0 : ℝ) < m := by exact_mod_cast A.pos
  have hh : lg m ≤ h (A.core (m/3)) 0 + (A.a + S.extra) := by
    unfold Slab.extra
    simp only [← add_assoc]
    exact (lg_third hm).trans (add_le_add_left (A.inside _ (by positivity)) _)
  apply (ENNReal.add_le_add_iff_left (lg_fin m)).mp
  rw [add_comm (lg m)]
  refine (add_le_add_right hh _).trans ?_
  rw [← add_assoc]
  refine (add_le_add_left A.pad _).trans ?_
  rw [← add_assoc, A.gap, add_comm A.b, add_assoc]

/-! ## The two digit estimates -/

variable {q : ℕ}

theorem scaleX (hq : 0 < q) (t : ℝ) :
    (A.X t).image (q • 𝟙 L) ≤ A.X (q*t) := by
  rw [Part.gc]
  beta_reduce
  rw [X, X, Part.preimage_inf, S.scale hq]
  refine inf_le_inf_right _ fun {U x} hx => ?_
  exact (A.groupY.subgroup U).nsmul_mem hx q

/-- Divide in the preimage Y by a modulus coprime to m. -/
theorem preimageY (hp : m.Coprime q) : A.Y.preimage (q • 𝟙 L) ≤ A.Y := by
  have contain : ⊤ ≤ A.Y.preimage (m • 𝟙 L) := by
    rw [← Part.gc]
    beta_reduce
    rw [← A.exact]
    exact Part.preimage_mono _ (Part.nonneg _)
  obtain ⟨a,b,eq⟩ := hp.isCoprime
  intro U x hx
  let g := A.groupY.subgroup U
  have hq : q • x ∈ g := hx
  have hm : m • x ∈ g := contain (x := x) trivial
  change x ∈ g
  rw [← one_smul ℤ x, ← eq, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  exact g.add_mem (g.zsmul_mem hm _) (g.zsmul_mem hq _)

theorem divideCore (hq : 0 < q) (hp : m.Coprime q) (t : ℝ) :
    (A.core (q*t)).preimage (q • 𝟙 L) ≤ A.core t := by
  simp only [core, X, Part.preimage_inf, S.sat hq, S.scale hq]
  exact inf_le_inf_left _ (inf_le_inf_right _ (A.preimageY hp))

variable {N : P.RAb} (W : Window S N q)

theorem digit_step (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    h ((A.X r).image W.π) (S.H.image W.π) + h (A.X s) S.H ≤
      h (A.X (r+q*s)) S.H := by
  let T := (A.X s).image (q • 𝟙 L)
  have add : A.X r + T ≤ A.X (r+q*s) :=
    (add_le_add le_rfl (A.scaleX W.pos s)).trans (A.addX hr (by positivity))
  have cost : h T S.H = h (A.X s) S.H := by rw [h_image, S.sat W.pos]
  rw [h_image, Part.preimage_image, W.exact, ← cost]
  refine le_trans (add_le_add_left (h_anti_right _ ?_) _)
    ((h_shear _ T _).trans (h_mono_left add _))
  rw [sub_eq_add_neg, ← Part.image_neg]
  exact add_le_add le_rfl (Part.image_mono _ le_top)

/-- Outer estimate, padding digits to k places. -/
theorem digit_sum (hq : 2 ≤ q) (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    k * h ((A.X r).image W.π) (S.H.image W.π) ≤
      h (A.X (r*((q:ℝ)^k-1))) S.H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm _ 1, add_mul, one_mul]
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    refine (add_le_add_right ih _).trans ((A.digit_step W _ _ hr
      (mul_nonneg hr (sub_nonneg.mpr (one_le_pow₀ (by linarith))))).trans ?_)
    refine h_mono_left (A.monoX ?_) _
    rw [pow_succ]
    nlinarith

/-- First cost as stated with separate half-gap b. -/
theorem outer (hq : 2 ≤ q) (k : ℕ) (hk : q^(k+k) ≤ m) :
    k * h ((A.X ((q:ℝ)^k/3)).image W.π) (S.H.image W.π) ≤ A.b + S.extra := by
  refine (A.digit_sum W hq _ (by positivity) k).trans
    ((h_mono_left (A.monoX ?_) _).trans A.outside)
  have hk' : (q:ℝ)^(k+k) ≤ m := by exact_mod_cast hk
  rw [pow_add] at hk'
  linarith [show 0 ≤ (q:ℝ)^k by positivity]

/-- Inner estimate, dividing by q through k fibers. -/
theorem digit_count (hp : m.Coprime q) (k : ℕ) :
    h (A.core ((q:ℝ)^k/3)) 0 ≤ k * h ((A.core ((q:ℝ)^k/3)).image W.π) 0 := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact (h_eq_zero.mpr
      (inf_le_right.trans (inf_le_right.trans (S.tiny (by norm_num))))).le
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k:ℝ≥0∞) 1, add_mul, one_mul]
    refine (W.reduce _).trans (add_le_add le_rfl ?_)
    rw [pow_succ', mul_div_assoc]
    refine (h_mono_left (A.divideCore W.pos hp _) _).trans
      (ih.trans (mul_le_mul_right
        (h_mono_left (Part.image_mono _ (A.monoCore ?_)) _) _))
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast W.pos)

theorem digit_credit (t : ℝ) :
    h (S.H.image W.π) ((A.X t).image W.π) +
      h ((A.core t).image W.π) 0 ≤ lg q := by
  refine (add_le_add_left (h_anti_right _ (Part.image_mono _ inf_le_right)) _).trans
    ((h_add_le_sub _ ((A.core t).image W.π)).trans ?_)
  rw [← Part.image_sub, ← W.size]
  exact h_mono_left
    (Part.image_mono _ ((Part.sub_mono le_rfl inf_le_left).trans S.group.sub_self.le)) _

/-- Second cost with the other half-gap a. -/
theorem inner (hp : m.Coprime q) (k : ℕ) :
    k * h (S.H.image W.π) ((A.X ((q:ℝ)^k/3)).image W.π) ≤ A.a + S.extra := by
  have hq := W.pos
  let r := (q:ℝ)^k/3
  have hi : lg ((q:ℝ)^k) ≤ k * h ((A.core r).image W.π) 0 + (A.a + S.extra) := by
    refine (lg_third (by positivity)).trans ?_
    unfold Slab.extra
    simp only [← add_assoc]
    exact add_le_add_left ((A.inside _ (by positivity)).trans
      (add_le_add_left (add_le_add_left (A.digit_count W hp _) _) _)) _
  apply (ENNReal.add_le_add_iff_left (lg_fin ((q:ℝ)^k))).mp
  rw [add_comm (lg _)]
  refine (add_le_add_right hi _).trans ?_
  rw [← add_assoc, ← mul_add, lg_pow]
  exact add_le_add_left (mul_le_mul_right (A.digit_credit W r) _) _

end Attempt

/-! ## Asymptotics -/

open Filter Topology

theorem eventually_long {q : ℕ} (hq : 1 < q) {μ : ℕ → ℕ} (hm : Tendsto μ atTop atTop)
    {g : ℕ → ℝ≥0∞} (hg : Tendsto (fun i => g i / lg (μ i)) atTop (𝓝 0))
    {K ε : ℝ≥0∞} (hK : K ≠ ∞) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ k : ℕ, 0 < k ∧ q^(k+k) ≤ μ i ∧ g i + K ≤ k * ε := by
  have hl : Tendsto (fun i => lg (μ i)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hg' : Tendsto (fun i => (g i + K) / lg (μ i)) atTop (𝓝 0) := by
    simpa [ENNReal.add_div] using hg.add
      (ENNReal.Tendsto.div tendsto_const_nhds (Or.inr ENNReal.top_ne_zero) hl (Or.inr hK))
  have hg'' : Tendsto (fun i => (g i + K) / lg (μ i) * (4 * lg q)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hg'
      (Or.inr (ENNReal.mul_ne_top (by norm_num : (4:ℝ≥0∞) ≠ ∞) (lg_fin q)))
  filter_upwards [hg''.eventually (ge_mem_nhds he), hl.eventually
      (lt_mem_nhds ENNReal.zero_lt_top), hm.eventually (eventually_ge_atTop (q^2))] with i h hlm hm'
  let k := Nat.log q (μ i) / 2
  have hlog := Nat.le_log_of_pow_le hq hm'
  have hp : 0 < μ i := lt_of_lt_of_le (by positivity) hm'
  refine ⟨k, by unfold k; omega, ?_, ?_⟩
  · refine le_trans ?_ (Nat.pow_log_le_self q hp.ne')
    exact pow_le_pow_right₀ hq.le (by unfold k; omega)
  have hp' : (μ i:ℝ) ≤ (q:ℝ)^(k*4) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self hq (μ i)).le.trans
      (pow_le_pow_right₀ hq.le (by unfold k; omega))
  have hcr : lg (μ i) ≤ lg ((q:ℝ)^(k*4)) :=
    ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) hp')
  rw [← ENNReal.div_mul_cancel (b := g i + K) hlm.ne' (lg_fin _)]
  refine (mul_le_mul_right hcr _).trans ?_
  rw [lg_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (k:ℝ≥0∞), mul_left_comm]
  exact mul_le_mul_right h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell
