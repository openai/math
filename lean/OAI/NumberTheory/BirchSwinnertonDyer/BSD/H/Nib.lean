module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Beta

/-!
# Conversion of branch tests to digit tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField

namespace Ink

section
variable (p : Nat.Primes) {R S : Type*} [CommRing R] [CommRing S]
  [Algebra (Ink p) R] [Algebra (Ink p) S]
  {k : ℕ} {b : ℝ} {x : R}

lemma mem_panelOn' :
    x ∈ panelOn p R k b ↔
      ∃ y, algebraMap _ _ (shade p b) ∣ x - (p : R)^k * y := by
  rw [mem_panelOn]; simp only [Algebra.smul_def]
  constructor <;> rintro ⟨y,z,h⟩ <;> exact ⟨z,y,by rw [← h]; abel⟩

lemma panelOn_map (f : R →ₗ[Ink p] S) (hx : x ∈ panelOn p R k b) :
    f x ∈ panelOn p S k b := by
  obtain ⟨y,z,h⟩ := mem_panelOn.mp hx
  refine mem_panelOn.mpr ⟨f y,f z,?_⟩
  rw [← map_smul, ← map_sub, h, ← map_natCast (algebraMap (Ink p) R),
    ← map_pow, ← Algebra.smul_def, map_smul, Algebra.smul_def, map_pow, map_natCast]

lemma panelOn_mono {l : ℕ} {a : ℝ} (h : l ≤ k) (h' : a ≤ b) :
    panelOn p R k b ≤ panelOn p R l a := Ideal.map_mono (panel_mono h h')

end

end Ink

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
variable {j : ℤ} {σ : K →+* CPlus p} {m k : ℕ} {a b : ℝ}


namespace Twist

open Ink Font
variable {x y : Twist (Font p A) K}
variable {ι : Type*} (B : Module.Basis ι ℤ (𝓞 K))

omit [NumberField K] in
lemma coeff_ink_smul (i : ι) (c : Ink p) (x : Twist (Font p A) K) :
    coeff B i (c • x) = c • coeff B i x := LinearMap.map_smul_of_tower ..

lemma mem_panel :
    x ∈ panelOn p _ k b ↔ ∀ i, Depth k b (coeff B i x) := by
  simp only [Depth.iff_panel]
  constructor
  · exact fun h i => panelOn_map p ((coeff B i).restrictScalars (Ink p)) h
  · intro h
    let := Module.Finite.finite_basis B
    let := Fintype.ofFinite ι
    rw [← sum_coeff B x]
    exact sum_mem fun i _ => panelOn_map p
      ((LinearMap.toSpanSingleton (Font p A) _ (inc (Font p A) (B i))).restrictScalars (Ink p)) (h i)

lemma shade_dvd :
    algebraMap _ _ (shade p b) ∣ x ↔ ∀ k, x ∈ panelOn p _ k b := by
  constructor
  · rintro ⟨y,rfl⟩ k
    rw [← smul_eq]
    exact shade_smul_mem_panelOn _
  · intro h
    let B := RingOfIntegers.basis K
    choose y hy using fun i => Depth.all_count.mp (fun k => (mem_panel B).mp (h k) i)
    refine ⟨∑ i, y i • inc _ (B i), ?_⟩
    symm
    rw [← smul_eq, Finset.smul_sum]
    simpa only [← smul_assoc, hy] using sum_coeff B x

lemma panel_p_mul :
    (p : Twist (Font p A) K) * x ∈ panelOn p _ (k+1) b ↔ x ∈ panelOn p _ k b := by
  rw [← map_natCast (algebraMap (Font p A) _), ← smul_eq]
  simp only [mem_panel (RingOfIntegers.basis K), map_smul, smul_eq_mul, Depth.p_mul]

lemma panel_shade_shift (ha : 0 ≤ a) :
    shade p a • x ∈ panelOn p _ k (a+b) ↔ x ∈ panelOn p _ k b := by
  simp only [mem_panel (RingOfIntegers.basis K), coeff_ink_smul, Depth.shift ha]

lemma shade_dvd_pow_mul :
    algebraMap _ _ (shade p b) ∣ (p : Twist (Font p A) K)^k * x ↔
      algebraMap _ _ (shade p b) ∣ x := by
  refine ⟨?_,fun h => dvd_mul_of_dvd_right h _⟩
  induction k with
  | zero => simp
  | succ k ih =>
    intro h; apply ih
    rw [shade_dvd]
    intro n
    apply panel_p_mul.mp
    rw [← mul_assoc, ← pow_succ']
    exact shade_dvd.mp h _

lemma tint_iff :
    Tint j σ m b x ↔
    ∃ y, algebraMap _ _ (shade p b) ∣ x - base _ (beta j σ)^m * y := by
  simp only [Tint, Tag, smul_eq]
  constructor <;> rintro ⟨y,z,h⟩ <;> exact ⟨z,y,by rw [← h]; abel⟩


lemma tag_p :
    Tag j σ 1
      ((p : Twist (Font p A) K) - algebraMap _ _ (shade p (Real.log p / (p:ℝ)^j))) := by
  have hw := pz_pos p j
  rw [Tag.one_order, map_sub, map_natCast,
    IsScalarTower.algebraMap_apply (Ink p) (Font p A), eval_left, Font.ghost_algebraMap,
    ghost_shade, posPart_of_nonneg (div_pos (logp_pos p) hw).le, mul_div_cancel₀ _ hw.ne',
    hue_log, map_natCast, sub_self]

lemma tint_pow (hb : b ≤ ((k:ℝ) - m + 1) * (Real.log p / (p:ℝ)^j)) :
    Tint j σ m b ((p : Twist (Font p A) K)^k) := by
  let v := Real.log p / (p:ℝ)^j
  have hv : 0 < v := div_pos (logp_pos p) (pz_pos p j)
  change b ≤ _ * v at hb
  induction k generalizing m b with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      apply Tint.nonpos (hb.trans (mul_nonpos_of_nonpos_of_nonneg _ hv.le))
      push_cast; linarith
  | succ k ih =>
    cases m with
    | zero => simp
    | succ m =>
      push_cast at hb
      let s := algebraMap _ (Twist (Font p A) K) (Ink.shade p v)
      rw [pow_succ]
      nth_rw 2 [← sub_add_cancel (p : Twist (Font p A) K) s]
      rw [mul_add]
      apply Tint.add
      · apply Tint.mul_order (ih (by linarith)) tag_p.tint

      · rw [← sub_add_cancel b v]
        exact Tint.mul (ih (by push_cast; linarith)) (by
          convert Tint.shade_smul (p := p) (j := j) (σ := σ) (m := m+1) (b := v)
            (1 : Twist (Font p A) K) using 1
          rw [smul_eq, mul_one])

end Twist

namespace Ink

open Twist

/-- Scalar converting an order-m branch test at depth up to b
into k-digit coordinate tests. -/
def Nib (j : ℤ) (σ : K →+* CPlus p) (m : ℕ) (b : ℝ) (k : ℕ)
    (c : Twist (Ink p) K) : Prop :=
  algebraMap _ _ (shade p b) ∣ (p : Twist (Ink p) K)^k - (beta j σ)^m * c

lemma exists_nib_iff : (∃ c, Nib j σ m b k c) ↔ Tint j σ m b ((p : Twist (Ink p) K)^k) := by
  simp [tint_iff, Nib]

lemma exists_nib (hb : b ≤ ((k:ℝ) - m + 1) * (Real.log p / (p:ℝ)^j)) :
    ∃ c, Nib j σ m b k c := exists_nib_iff.mpr (tint_pow hb)

lemma exists_some_nib (j : ℤ) (σ : K →+* CPlus p) (m : ℕ) (b : ℝ) :
    ∃ k c, Nib j σ m b k c := by
  have hv := div_pos (logp_pos p) (pz_pos p j)
  obtain ⟨k,h⟩ := exists_nat_gt (b / (Real.log p / (p:ℝ)^j) + m)
  exact ⟨k, exists_nib ((div_le_iff₀ hv).mp (by linarith))⟩


namespace Nib

variable {c : Twist (Ink p) K} {x : Twist (Font p A) K}

lemma mono (h : Nib j σ m b k c) (hab : a ≤ b) : Nib j σ m a k c :=
  dvd_trans (map_dvd _ (Ink.shade_dvd _ hab)) h

lemma phi (h : Nib j σ m b k c) (i : ℤ) :
    Nib (j-i) σ m ((p:ℝ)^i * b) k (phi i c) := by
  have h' := map_dvd (Twist.phi i) h
  rwa [phi_left, phi_shade, map_sub, map_pow, map_natCast, map_mul, map_pow, phi_beta] at h'

lemma base_dvd (h : Nib j σ m b k c) :
    algebraMap _ _ (shade p b) ∣ (p : Twist (Font p A) K)^k - base _ (beta j σ)^m * base _ c := by
  have h' := map_dvd (base (Font p A)) h
  rwa [base_left, map_sub, map_pow, map_natCast, map_mul, map_pow] at h'

lemma tint (h : Nib j σ m b k c) :
    Tint j σ m b x ↔ base _ c * x ∈ panelOn p _ k b := by
  let d := base (Font p A) (beta j σ)^m
  let s := (p : Twist (Font p A) K)^k
  have hd : algebraMap _ _ (shade p b) ∣ s - d * base _ c := h.base_dvd
  rw [tint_iff, mem_panelOn']
  change (∃ y, _ ∣ x - d * y) ↔ ∃ y, _ ∣ base _ c * x - s * y
  constructor
  · rintro ⟨y,hx⟩
    refine ⟨y,?_⟩
    rw [show base _ c * x - s * y = base _ c * (x-d*y) - (s-d*base _ c)*y by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hd _)
  · rintro ⟨y,hx⟩
    refine ⟨y,(shade_dvd_pow_mul (k := k)).mp ?_⟩
    change _ ∣ s * _
    rw [show s * (x-d*y) = (s-d*base _ c)*x + d*(base _ c*x-s*y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hx _)

lemma coeff_tint {ι : Type*} (h : Nib j σ m b k c) (B : Module.Basis ι ℤ (𝓞 K)) :
    Tint j σ m b x ↔ ∀ i, Font.Depth k b (coeff B i (base _ c * x)) := by
  rw [h.tint, Twist.mem_panel B]

lemma panel_le (h : Nib j σ m b k c) :
    panelOn p (Twist (Font p A) K) k b ≤ tintIdeal j σ A m b :=
  fun _ hx => mem_tintIdeal.mpr (h.tint.mpr (Ideal.mul_mem_left _ _ hx))

end Nib
end Ink

namespace Twist
open Ink
variable {x : Twist (Font p A) K}

lemma Tint.shift (ha : 0 ≤ a) :
    Tint j σ m (a+b) (shade p a • x) ↔ Tint j σ m b x := by
  obtain ⟨k,c,h⟩ := exists_some_nib j σ m (a+b)
  rw [h.tint, (h.mono (show b ≤ a+b by linarith)).tint, mul_smul_comm, panel_shade_shift ha]

lemma Tint.of_forall_lt (h : ∀ a < b, Tint j σ m a x) : Tint j σ m b x := by
  obtain ⟨k,c,hc⟩ := exists_some_nib j σ m b
  exact (hc.coeff_tint (RingOfIntegers.basis K)).mpr fun i =>
    Font.Depth.of_forall_lt fun a ha =>
      ((hc.mono ha.le).coeff_tint _).mp (h a ha) i

lemma tint_beta_mul :
    Tint j σ (m+1) b (base _ (beta j σ) * x) ↔ Tint j σ m b x := by
  obtain ⟨k,c,h⟩ := exists_some_nib j σ (m+1) b
  have h' : Nib j σ m b k (beta j σ * c) :=
    by simpa [Nib, pow_succ, mul_assoc] using h
  rw [h.tint, h'.tint, map_mul, ← mul_assoc, mul_comm (base _ c)]

lemma tint_base {x : Twist (Ink p) K} :
    Tint j σ m b (base (Font p A) x) ↔ Tint j σ m b x := by
  obtain ⟨k,c,h⟩ := exists_some_nib j σ m b
  simp only [h.coeff_tint (RingOfIntegers.basis K), ← map_mul, coeff_base,
    Font.Depth.algebraMap_iff, base_self]


omit [FontFrame p A] in
lemma eval_norm_le (j : ℤ) (σ : K →+* CPlus p) (x : Twist (Font p A) K) :
    ‖eval j σ x‖ ≤ 1 := by
  let B := RingOfIntegers.basis K
  have bound (y : Twist (Font p A) K) :
      ‖eval j σ y‖ ≤ ∑ i, ‖σ (B i)‖ := by
    rw [← sum_coeff B y, map_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eval_smul, eval_inc]
    refine (norm_mul_le ..).trans ?_
    rw [norm_algebraMap']
    exact mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)
  by_contra! hn
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (∑ i, ‖σ (B i)‖) hn
  apply h.not_ge
  rw [← WNice.power_norm, ← map_pow]
  exact bound _

lemma sigma_norm_le (σ : K →+* CPlus p) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  simpa [eval_inc] using eval_norm_le 0 σ (inc (Ink p) x)

lemma Tint.deep_eval (h : Tint j σ m b x) (hm : 0 < m) :
    Deep ((p:ℝ)^j*b) (eval j σ x) := by
  obtain ⟨y,h⟩ := h
  have he := h.eval_zero hm
  rw [map_sub, sub_eq_zero] at he
  rw [he, eval_ink_smul, Deep, norm_smul, norm_ghost_shade]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le (eval_norm_le ..)).trans
  gcongr
  exact le_sup_left

lemma tag_iff_tint : Tag j σ m x ↔ ∀ b, Tint j σ m b x := by
  refine ⟨fun h _ => h.tint, ?_⟩
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    intro h
    have he : eval j σ x = 0 :=
      Deep.eq_zero fun b => by
        simpa only [mul_div_cancel₀ _ (pz_pos ..).ne'] using
          (h (b / (p:ℝ)^j)).deep_eval (by omega)
    obtain ⟨y,rfl⟩ := (base_beta_dvd ..).mpr he
    have hy := ih (x := y) (fun b => tint_beta_mul.mp (h b))
    rw [Tag, pow_succ']
    exact mul_dvd_mul_left _ hy

lemma tag_beta_mul :
    Tag j σ (m+1) (base _ (beta j σ) * x) ↔ Tag j σ m x := by
  simp [tag_iff_tint, tint_beta_mul]

lemma tag_base {x : Twist (Ink p) K} :
    Tag j σ m (base (Font p A) x) ↔ Tag j σ m x := by simp [tag_iff_tint, tint_base]

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
