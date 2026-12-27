module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Decoding.Decode

/-! Gaussian grid and factorization of the weight-two Fourier expansion.
The grid coordinate `(a,b)` denotes `a + 2b i`. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Grid

open BSD.Common Decoding
open scoped Real
open Complex (I)

/-- Squared length. -/
@[expose] def size (p : ℤ × ℤ) := (p.1^2 + 4*p.2^2).toNat

theorem cast_size (p) : (size p : ℤ) = p.1^2 + 4*p.2^2 :=
  Int.toNat_of_nonneg (by positivity)

/-- Fundamental sign selector (`= 1` means primary). -/
@[expose] def hue (p : ℤ × ℤ) := (p.1 + 2*p.2) % 4

/-- Coefficients given by the primary Gaussian sum. -/
@[expose] def Primary (E : EC ℚ) : Prop :=
  ∀ n, HasSum (fun p : {p // hue p = 1 ∧ size p = n} ↦ (p.val.1 : ℂ)) (E.an n)

private theorem size_mod {p : ℤ × ℤ} (hp : hue p = 1) :
    size p % 4 = 1 ∧ (size p % 8 = 1 ↔ p.2 % 2 = 0) := by
  have ha : ∃ k : ℤ, p.1 = 1 - 2*p.2 + 4*k := by
    refine ⟨(p.1 + 2*p.2) / 4, ?_⟩
    unfold hue at hp
    omega
  obtain ⟨k,hk⟩ := ha
  have hh : (size p:ℤ) = 1 - 4*p.2 + 8*(p.2^2 + k*(1 - 2*p.2 + 2*k)) := by
    rw [cast_size, hk]
    ring
  omega

variable {E : EC ℚ}

theorem Primary.an_vanish (h : Primary E) (n : ℕ) (hn : n % 4 ≠ 1) : E.an n = 0 := by
  have : IsEmpty {p // hue p = 1 ∧ size p = n} := by
    constructor
    rintro ⟨p,hp,rfl⟩
    exact hn (size_mod hp).1
  have hh := (h n).tsum_eq
  simpa using hh.symm

private theorem small (h : Primary E) {a : ℤ} (ha : a = -1 ∨ a = 3) {n : ℕ}
    (hn : (n:ℤ) = a^2 + 4) :
    E.an n = a + a := by
  let S := {p // hue p = 1 ∧ size p = n}
  let point (b : ℤ) (hb : b = -1 ∨ b = 1) : S :=
    ⟨(a,b), by unfold hue; dsimp; omega, by
      rw [← Int.ofNat_inj, cast_size, hn]
      rcases hb with rfl|rfl <;> norm_num⟩
  let x := point (-1) (.inl rfl)
  let y := point 1 (.inr rfl)
  have all : ∀ p : S, p = x ∨ p = y := by
    rintro ⟨⟨c,b⟩,hp,hs⟩
    unfold hue at hp
    dsimp at hp
    have hcb : c^2 + 4*b^2 = n := (cast_size (c,b)).symm.trans (by rw [hs])
    have : n ≤ 13 := by rcases ha with ha|ha <;> rw [ha] at hn <;> omega
    have blo : -1 ≤ b := by by_contra! h; nlinarith
    have bhi : b ≤ 1 := by by_contra! h; nlinarith
    have hb0 : b ≠ 0 := by
      intro hb
      have := (size_mod (p := (c,b)) hp).2
      rw [hs] at this
      dsimp at this
      rcases ha with ha|ha <;> rw [ha] at hn <;> omega
    have hb : b = -1 ∨ b = 1 := by omega
    have hc : c = a := by
      have : c^2 = a^2 := by rcases hb with hb|hb <;> rw [hb] at hcb <;> omega
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with hca|hca <;> omega
    subst c
    rcases hb with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hxy : x ≠ y := by
    intro he
    have hh := congrArg (fun p : S ↦ p.val.2) he
    norm_num [x,y,point] at hh
  have he : (E.an n:ℂ) = (a:ℂ) + a := by
    rw [← (h n).tsum_eq, tsum_eq_sum (s := {x,y})]
    · rw [Finset.sum_pair hxy]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun p hp ↦ False.elim (hp (all p))
  exact_mod_cast he

theorem Primary.an_five (h : Primary E) : E.an 5 = -2 := small h (.inl rfl) (by norm_num)

theorem Primary.an_thirteen (h : Primary E) : E.an 13 = 6 := small h (.inr rfl) (by norm_num)

private def shift (δ : ℤ) : ℝ := (1-δ)/2

private def eta (δ b : ℤ) : ℂ := (-1)^((-δ*b)%2)

private def q (t : ℝ) : ℂ := Real.exp (-(2*π*t))

private def raw (δ : ℤ) (t : ℝ) (p : ℤ × ℤ) : ℂ :=
  jacobiTheta₂'_term p.1 (1/4) (2*t*I) *
    jacobiTheta₂_term p.2 (shift δ) (8*t*I) / (-4*π)

private theorem sum_raw (δ : ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (raw δ t) (product (shift δ) t) := by
  have ha := hasSum_jacobiTheta₂'_term (1/4) (τ := 2*t*I) (by simpa)
  have hb := hasSum_jacobiTheta₂_term (shift δ) (τ := 8*t*I) (by simpa)
  exact (ha.mul hb (ha.summable.norm.mul_norm hb.summable.norm).of_norm).div_const _

private theorem raw_eq (δ : ℤ) (t : ℝ) (p : ℤ × ℤ) :
    raw δ t p = -(I/2) * I^(hue p) * (p.1 * (eta δ p.2 * q t ^ size p)) := by
  let k := (-δ*p.2)%2
  let m := (p.1 + 2*p.2)/4 + (-δ*p.2)/2
  have he : p.1 + 2*p.2 - 2*(δ*p.2) = hue p + 2*k + 4*m := by
    unfold hue k m
    rw [neg_mul]
    omega
  have h :
      2*π*I*p.1*(1/4) + π*I*p.1^2*(2*t*I) +
        (2*π*I*p.2*(shift δ) + π*I*p.2^2*(8*t*I)) =
      hue p * (π/2*I) + k * (π*I) + m * (2*π*I) + size p * (-(2*π*t)) := by
    unfold shift
    replace he := congrArg (Int.cast (R := ℂ)) he
    have hs := congrArg (Int.cast (R := ℂ)) (cast_size p)
    push_cast at he hs ⊢
    linear_combination (π/2*I) * he + (2*π*t) * hs +
      (2*π*t*((p.1:ℂ)^2 + 4*p.2^2)) * Complex.I_sq
  rw [raw, jacobiTheta₂'_term, jacobiTheta₂_term, jacobiTheta₂_term, mul_assoc,
    ← Complex.exp_add, h, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul,
    Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I,
    Complex.exp_two_pi_mul_I, one_zpow, mul_one, Complex.exp_nat_mul,
    q, Complex.ofReal_exp, eta]
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  unfold k
  ring

private def mask (δ : ℤ) (t : ℝ) (p : ℤ × ℤ) : ℂ :=
  if hue p = 1 then p.1 * (eta δ p.2 * q t ^ size p) else 0

private theorem pair (δ : ℤ) (t : ℝ) (p : ℤ × ℤ) :
    raw δ t p + raw δ t (-p) = mask δ t p + mask δ t (-p) := by
  have hs : size (-p) = size p := by simp [size]
  have he : eta δ (-p).2 = eta δ p.2 := by
    unfold eta
    congr 1
    rw [Prod.snd_neg, mul_neg]
    omega
  rw [raw_eq, raw_eq, mask, mask, hs, he, Prod.fst_neg, Int.cast_neg, neg_mul (p.1:ℂ)]
  generalize (p.1:ℂ) * (eta δ p.2 * q t ^ size p) = w
  have hn : hue (-p) = (-hue p) % 4 := by
    unfold hue
    rw [Prod.fst_neg, Prod.snd_neg]
    omega
  have lo : 0 ≤ hue p := by unfold hue; omega
  have hi : hue p ≤ 3 := by unfold hue; omega
  rw [hn]
  have hi3 : I^(3:ℤ) = -I := Complex.I_pow_three
  interval_cases hue p <;> norm_num [hi3] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

private theorem sum_mask (δ : ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (mask δ t) (product (shift δ) t) := by
  have symm {f : ℤ × ℤ → ℂ} {z} (h : HasSum f z) :
      HasSum (fun p ↦ f p + f (-p)) (z + z) :=
    h.add ((Equiv.neg _).hasSum_iff.mpr h)
  have both : HasSum (fun p ↦ mask δ t p + mask δ t (-p))
      (product (shift δ) t + product (shift δ) t) :=
    (symm (sum_raw δ ht)).congr_fun fun p ↦ (pair δ t p).symm
  have summable : Summable (mask δ t) := by
    refine (both.summable.indicator {p | hue p = 1}).congr fun p ↦ ?_
    by_cases hp : hue p = 1
    · have hp' : hue (-p) ≠ 1 := by
        unfold hue at hp ⊢
        rw [Prod.fst_neg, Prod.snd_neg]
        omega
      simp [hp, mask, hp']
    · simp [hp, mask]
  obtain ⟨m, hm⟩ := summable
  have he := (symm hm).unique both
  have : m = product (shift δ) t := by linear_combination he / 2
  rwa [← this]

private def wt (δ : ℤ) (n : ℕ) : ℤ := if δ = 0 ∨ n % 8 = 1 then 1 else -1

private theorem eta_wt {δ : ℤ} (hd : δ = 0 ∨ δ = 1) {p : ℤ × ℤ} (hp : hue p = 1) :
    eta δ p.2 = wt δ (size p) := by
  unfold eta wt
  simp only [(size_mod hp).2]
  rcases hd with rfl|rfl
  · simp
  · have : (-1*p.2) % 2 = p.2 % 2 := by omega
    rw [this]
    rcases Int.emod_two_eq_zero_or_one p.2 with h|h <;> simp [h]

private theorem factor {δ : ℤ} (hd : δ = 0 ∨ δ = 1) (h : Primary E) (E' : EC ℚ)
    (ha : ∀ n, E'.an n = wt δ n * E.an n)
    (t : ℝ) (ht : 0 < t) :
    E'.form (axis t) = product (shift δ) t := by
  have agg := (Equiv.sigmaFiberEquiv size).hasSum_iff.mpr (sum_mask δ ht)
  refine (E'.qSeries_form _).unique (agg.sigma fun n ↦ ?_)
  dsimp only
  rw [q_axis ht, ha, Int.cast_mul, mul_comm (wt δ n : ℂ), mul_assoc]
  let s : Set (ℤ × ℤ) := {p | size p = n}
  let s' : Set (ℤ × ℤ) := {p | hue p = 1 ∧ size p = n}
  suffices HasSum (s.indicator (mask δ t))
      ((E.an n:ℂ) * ((wt δ n : ℂ) * q t ^ n)) from
    hasSum_subtype_iff_indicator.mpr this
  have hr : HasSum (s'.indicator fun p ↦ (p.1:ℂ)) (E.an n : ℂ) :=
    hasSum_subtype_iff_indicator.mp (h n)
  refine (hr.mul_right _).congr_fun fun p ↦ ?_
  by_cases hs : size p = n
  · by_cases hp : hue p = 1
    · simp [s, s', hs, hp, mask, eta_wt hd hp]
    · simp [s, s', hs, hp, mask]
  · simp [s, s', hs]

theorem Primary.level (h : Primary E) :
    E.conductor = 32 ∧ E.rootNumber = 1 :=
  theta_decode E (.inl ⟨by norm_num [shift], rfl⟩)
    (factor (.inl rfl) h E (by simp [wt]))

theorem Primary.level_twist (h : Primary E) (E' : EC ℚ)
    (ha : ∀ n, E'.an n = (if n % 8 = 1 then 1 else -1) * E.an n) :
    E'.conductor = 64 ∧ E'.rootNumber = 1 :=
  theta_decode E' (.inr ⟨by norm_num [shift], rfl⟩)
    (factor (.inr rfl) h E' (by simpa [wt] using ha))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Grid
