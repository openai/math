module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Col

/-!
# Ghost kernel and its valuation length
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink
open Font

variable (p : Nat.Primes)

/-- Primitive kernel generator, with sign chosen as p minus the Teichmüller lift. -/
def xi (j : ℤ) : Ink p := (p : Ink p) - shade p (Real.log p / (p:ℝ)^j)

@[simp] lemma ghost_xi (j : ℤ) : ghost j (xi p j) = 0 := by
  have h := div_pos (logp_pos p) (pz_pos p j)
  rw [xi, map_sub, map_natCast, ghost_shade, posPart_of_nonneg h.le,
    mul_div_cancel₀ _ (pz_pos p j).ne', hue_log, sub_self]

lemma lead_xi (j : ℤ) : lead (xi p j) = -veil p (Real.log p / (p:ℝ)^j) := by
  rw [xi, map_sub, (lead_zero _).mpr dvd_rfl, lead_shade, zero_sub]

lemma xi_ne_zero (j : ℤ) : xi p j ≠ 0 :=
  fun h => (neg_ne_zero.mpr (veil_ne_zero _ _)) ((lead_xi p j).symm.trans (by rw [h, map_zero]))

lemma phi_xi (i j : ℤ) : phi i (xi p j) = xi p (j-i) := by
  rw [xi, map_sub, map_natCast, phi_shade, xi, zpow_sub₀ (p_pos p).ne', div_div_eq_mul_div]
  rw [mul_comm (Real.log p), mul_div_assoc]

variable {p}

/-- To generate the kernel of an evaluation, enough to do so mod p. -/
lemma ker_dvd_of_adic {R S : Type*} [CommRing R] [CommRing S] (p : R)
    [IsAdicComplete (Ideal.span {p}) R] (e : R →+* S)
    (hp : IsLeftRegular (e p)) (g : R) (hg : e g = 0)
    (h : ∀ x, e x = 0 → ∃ y, p ∣ x - g*y) (x : R) :
    g ∣ x ↔ e x = 0 := by
  let f : R →ₗ[R] RingHom.ker e :=
    (LinearMap.mulLeft R g).codRestrict _ (fun y => RingHom.mem_ker.mpr (by
      rw [LinearMap.mulLeft_apply,map_mul,hg,zero_mul]))
  have surj : Function.Surjective f := by
    have : IsHausdorff (Ideal.span {p}) (RingHom.ker e) := by
      refine AdicCompletion.of_injective_iff.mp fun a b hab => ?_
      apply (RingHom.ker e).subtype_injective
      apply AdicCompletion.of_injective (Ideal.span {p}) R
      rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {p})
    intro x
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y,z,he⟩ := h x x.property
    have hz : e z = 0 := hp (by
      beta_reduce; rw [mul_zero, ← map_mul, ← he, map_sub,map_mul,hg,zero_mul,sub_zero]
      exact x.property)
    have he' : x - f y = p • (⟨z,hz⟩ : RingHom.ker e) := Subtype.ext he
    exact ⟨y, ((Submodule.Quotient.eq _).mpr (he'.symm ▸
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr dvd_rfl) trivial)).symm⟩
  constructor
  · rintro ⟨y,rfl⟩; simp [hg]
  · intro hx; obtain ⟨y,hy⟩ := surj ⟨x,hx⟩; exact ⟨y,congrArg Subtype.val hy.symm⟩

lemma algebraMap_xi_dvd {A : Type*} [NormedCommRing A] [WNice A]
    [NormedAlgebra (CPlus p) A] [FontFrame p A] (j : ℤ) (x : Font p A) :
    algebraMap _ _ (xi p j) ∣ x ↔ ghost j x = 0 := by
  refine ker_dvd_of_adic (p : Font p A) _ ?_ _ ?_ ?_ x
  · rw [map_natCast, ← map_natCast (algebraMap (CPlus p) A)]
    exact ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).map _).isRegular.1
  · rw [ghost_algebraMap, ghost_xi, map_zero]
  · intro y hy
    have hd : lead (algebraMap _ _ (xi p j)) ∣ lead y := by
      rw [lead_algebraMap, lead_xi, map_neg, neg_dvd, algebraMap_veil_dvd, ← deep_ghost y j, hy]
      · simp
      · rw [mul_div_cancel₀ _ (pz_pos p j).ne']
    obtain ⟨z,hz⟩ := hd
    obtain ⟨z,rfl⟩ := lead_surjective z
    exact ⟨z, by rw [← lead_zero,map_sub,map_mul,hz,sub_self]⟩

lemma xi_dvd (j : ℤ) (x : Ink p) :
    xi p j ∣ x ↔ ghost j x = 0 := algebraMap_xi_dvd ..

section Kernel
open scoped ENNReal

variable {R : Type*} [CommRing R] [Algebra (Ink p) R]

/-- Common data for a ghost and a twisted branch. -/
structure Die (j : ℤ) (e : R →+* CPlus p) (g : R) : Prop where
  ink (x : Ink p) : e (algebraMap _ _ x) = ghost j x
  bound (x : R) : ‖e x‖ ≤ 1
  ker (x : R) : g ∣ x ↔ e x = 0
  reg : IsRegular g

lemma xi_die (p : Nat.Primes) (j : ℤ) :
    Die j (ghost j) (xi p j) :=
  ⟨fun _ => rfl, fun _ => norm_ghost_le .., xi_dvd j,
    isRegular_iff_ne_zero.mpr (xi_ne_zero _ _)⟩

variable {j : ℤ} {e : R →+* CPlus p} {g : R}
  (h : Die j e g)

namespace Die
include h

lemma eval_zero : e g = 0 := (h.ker g).mp dvd_rfl

lemma surj {x : CPlus p} (hx : ‖x‖ ≤ 1) : ∃ y, e y = x := by
  obtain ⟨z,rfl⟩ := ghost_surj j x hx
  exact ⟨_,h.ink z⟩

lemma norm_shade (b : ℝ) :
    ‖e (algebraMap _ _ (shade p b))‖ = Real.exp (-((p:ℝ)^j * b⁺)) := by
  rw [h.ink,norm_ghost_shade]

lemma mem (x y : R) : x ∈ pair p g y ↔ ‖e x‖ ≤ ‖e y‖ := by
  rw [pair_comm, mem_pair]
  simp only [h.ker, map_sub, map_mul, sub_eq_zero]
  constructor
  · rintro ⟨z,hz⟩
    rw [hz, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.bound z)
  · intro hx
    by_cases hy : e y = 0
    · rw [hy,norm_zero, norm_le_zero_iff] at hx
      exact ⟨0,by simp [hx]⟩
    obtain ⟨z,hz⟩ := h.surj (x := e x / e y) (by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hy)]; exact hx)
    exact ⟨z, by rw [hz,mul_div_cancel₀ _ hy]⟩

lemma regular_l {y : R} (hy : e y ≠ 0) (x) (hx : g ∣ y*x) : g ∣ x := by
  rw [h.ker, map_mul] at hx
  exact (h.ker _).mpr ((mul_eq_zero.mp hx).resolve_left hy)

lemma regular_r {y : R} (hy : e y ≠ 0) (x) (hx : y ∣ g*x) : y ∣ x := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨z,rfl⟩ := h.regular_l hy z (by rw [← hz]; exact dvd_mul_right ..)
  exact ⟨z,h.reg.1 (hz.trans (mul_left_comm ..))⟩

lemma col_small (y : R) (b : ℝ) (hy : ‖e y‖ = Real.exp (-((p:ℝ)^j * b)))
    (hb : (p:ℝ)^j * b ≤ Real.log p) :
    col ⊤ (pair p g y) = ENNReal.ofReal b := by
  let f := Algebra.linearMap (Ink p) R
  have hf : f.range ⊔ pair p g y = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z,hz⟩ := ghost_surj j _ (h.bound x)
    exact Submodule.mem_sup.mpr ⟨_,⟨z,rfl⟩, x - algebraMap _ _ z,
      left_mem_pair ((h.ker _).mpr (by rw [map_sub,h.ink,hz,sub_self])),
      by rw [Algebra.linearMap_apply,add_sub_cancel]⟩
  have hk : (pair p g y).comap f = panel p 1 b := by
    ext x
    rw [Submodule.mem_comap,h.mem,hy,Algebra.linearMap_apply,h.ink,mem_panel,
      ← Depth.ghost j hb]
    rfl
  rw [← col_top_exact f, hf, hk, col_self, zero_add, col_panel_one]

lemma col_root (y : R) (b : ℝ) (hy : ‖e y‖ = Real.exp (-((p:ℝ)^j * b))) :
    col ⊤ (pair p g y) = ENNReal.ofReal b := by
  have hb : 0 ≤ b := by
    have hh := h.bound y
    rw [hy, Real.exp_le_one_iff, neg_nonpos, mul_nonneg_iff_of_pos_left (pz_pos ..)] at hh
    exact hh
  obtain ⟨n,hn⟩ := exists_nat_gt ((p:ℝ)^j * b / Real.log p)
  have hp := logp_pos p
  have hpj := pz_pos p j
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let x := algebraMap _ R (shade p (b/n))
  have hx : ‖e x‖ = Real.exp (-((p:ℝ)^j * (b/n))) := by
    rw [h.norm_shade, posPart_of_nonneg (div_nonneg hb hn0.le)]
  have hn' : (p:ℝ)^j * (b/n) ≤ Real.log p := by
    rw [← mul_div_assoc, div_le_iff₀' hn0, ← div_le_iff₀ hp]
    exact hn.le
  have he : pair p g y = pair p g (x^n) := by
    ext
    rw [h.mem,h.mem,map_pow,norm_pow,hy,hx,← Real.exp_nat_mul,
      mul_neg,mul_left_comm (n:ℝ),mul_div_cancel₀ _ hn0.ne']
  have hx0 : e x ≠ 0 := norm_pos_iff.mp (by rw [hx]; positivity)
  rw [he,pair_comm,col_pair_pow _ _ _ (h.regular_l hx0),pair_comm,
    h.col_small x (b/n) hx hn', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le,
    mul_div_cancel₀ _ hn0.ne']

lemma formula (m : ℕ) (y : R) (b : ℝ) (hy : ‖e y‖ = Real.exp (-((p:ℝ)^j * b))) :
    col ⊤ (pair p (g^m) y) = m * ENNReal.ofReal b := by
  have hy0 : e y ≠ 0 := norm_pos_iff.mp (by rw [hy]; positivity)
  rw [col_pair_pow p _ _ (h.regular_r hy0), h.col_root y b hy]

lemma col_shade (m : ℕ) (b : ℝ) :
    col ⊤ (pair p (g^m) (algebraMap _ _ (shade p b))) = m * ENNReal.ofReal b := by
  rw [h.formula _ _ _ (h.norm_shade b)]
  simp [posPart_def]

lemma col_p (m k : ℕ) :
    col ⊤ (pair p (g^m) ((p:R)^k)) = m * ENNReal.ofReal (k*(Real.log p / (p:ℝ)^j)) := by
  apply h.formula
  rw [map_pow, map_natCast, norm_pow, CPlus.norm_p, mul_left_comm,
    mul_div_cancel₀ _ (pz_pos ..).ne', ← mul_neg, Real.exp_nat_mul, exp_neg_logp]

end Die
end Kernel

lemma col_xi (p : Nat.Primes) (m : ℕ) (y : Ink p) (b : ℝ)
    (hy : ‖ghost 0 y‖ = Real.exp (-b)) :
    col ⊤ (pair p ((xi p 0)^m) y) = m * ENNReal.ofReal b :=
  (xi_die p 0).formula _ _ _ (by simpa)

lemma ghost_xi_ne (p : Nat.Primes) {i j : ℤ} (hne : i ≠ j) :
    ghost i (xi p j) ≠ 0 := by
  rw [xi,map_sub,map_natCast,Ne,sub_eq_zero]
  intro h
  have hp := logp_pos p
  have hv := div_pos hp (pz_pos p j)
  have := congrArg norm h
  rw [CPlus.norm_p,← exp_neg_logp,norm_ghost_shade,posPart_of_nonneg hv.le,
    Real.exp_injective.eq_iff, neg_inj, ← mul_div_assoc, eq_div_iff (pz_pos ..).ne',
    mul_comm, mul_left_inj' hp.ne'] at this
  exact hne ((zpow_right_strictMono₀ (p_one_lt p)).injective this.symm)

lemma norm_ghost_xi (p : Nat.Primes) {i j : ℤ} (h : j < i) :
    ‖ghost i (xi p j)‖ = Real.exp (-Real.log p) := by
  have hp := logp_pos p
  have hv := div_pos hp (pz_pos p j)
  have ht : ‖-ghost i (shade p (Real.log p / (p:ℝ)^j))‖ < ‖(p:CPlus p)‖ := by
    rw [norm_neg,norm_ghost_shade,posPart_of_nonneg hv.le,CPlus.norm_p,← exp_neg_logp,
      Real.exp_lt_exp, neg_lt_neg_iff, ← mul_div_assoc, lt_div_iff₀ (pz_pos ..),
      mul_comm,mul_lt_mul_iff_left₀ hp]
    exact zpow_right_strictMono₀ (p_one_lt p) h
  rw [xi,map_sub,map_natCast,sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne', max_eq_left ht.le,
    CPlus.norm_p, exp_neg_logp]

variable {A : Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

lemma xi_pow_dvd_of_mul {i : ℤ} (m : ℕ) {y : Ink p} (hy : ghost i y ≠ 0) {x : Font p A}
    (h : algebraMap _ _ (xi p i)^m ∣ algebraMap _ _ y * x) :
    algebraMap _ _ (xi p i)^m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at h ⊢
    have hx := (algebraMap_xi_dvd _ _).mp (dvd_trans (dvd_mul_right ..) h)
    rw [map_mul,ghost_algebraMap] at hx
    have hreg := ((isUnit_iff_ne_zero.mpr hy).map (algebraMap _ A)).isRegular.1
    obtain ⟨z,rfl⟩ := (algebraMap_xi_dvd i x).mpr (hreg (hx.trans (mul_zero _).symm))
    apply mul_dvd_mul_left _ (ih ?_)
    obtain ⟨t,ht⟩ := h
    rw [mul_left_comm,mul_assoc,← Algebra.smul_def,← Algebra.smul_def (xi p i)] at ht
    exact ⟨t,IsSMulRegular.of_ne_zero (xi_ne_zero p i) ht⟩

lemma xi_pow_pair {i j : ℤ} (hne : i ≠ j) {m n : ℕ} {x : Font p A}
    (hi : algebraMap _ _ ((xi p i)^m) ∣ x) (hj : algebraMap _ _ ((xi p j)^n) ∣ x) :
    algebraMap _ _ ((xi p i)^m * (xi p j)^n) ∣ x := by
  obtain ⟨z,rfl⟩ := hi
  rw [map_pow] at hj
  rw [map_mul, map_pow _ _ n]
  exact mul_dvd_mul_left _ (xi_pow_dvd_of_mul n (by
    rw [map_pow]; exact pow_ne_zero _ (ghost_xi_ne p (Ne.symm hne))) hj)

lemma pow_mem_pair {R : Type*} [CommRing R] [Algebra (Ink p) R] {a b x : R}
    (h : x ∈ pair p a b) (m : ℕ) : x^m ∈ pair p (a^m) b := by
  obtain ⟨y,hy⟩ := mem_pair.mp h
  exact mem_pair.mpr ⟨y^m, by rw [← mul_pow]; exact dvd_trans hy (sub_dvd_pow_sub_pow ..)⟩

lemma panel_le_xi (m n : ℕ) {y : Ink p}
    (hy : Real.exp (-(n * Real.log p)) ≤ ‖ghost 0 y‖) {k : ℕ} (hk : m*n ≤ k) :
    panel p k (k * Real.log p) ≤ pair p (xi p 0 ^ m) y := by
  apply (panel_mono hk (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (logp_pos p).le)).trans
  rw [panel_pair, Nat.cast_mul,mul_assoc,shade_nat_mul, mul_comm m n, pow_mul]
  apply pair_le <;> apply pow_mem_pair <;> rw [(xi_die p 0).mem] <;> apply le_trans _ hy
  · rw [map_pow,map_natCast,norm_pow,CPlus.norm_p,← mul_neg,Real.exp_nat_mul,exp_neg_logp]
  · rw [norm_ghost_shade,zpow_zero,one_mul,posPart_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (logp_pos p).le)]

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
