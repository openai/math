module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.CM
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density

/-!
# Detecting pairs of cohomology classes

For odd `p` and two elliptic curves with Gaussian CM, mod-`p` representations `V`
and cocycles in `V` representing nonzero classes, find a prime `ℓ`
such that both cocycles have nonzero value at the square of Frobenius.
We ask also that Frobenius acts like complex conjugation on
`(28 * p)`-th roots of unity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common Filter
/-- Additive Gaussian CM as needed here. -/
abbrev Gauss (E : EC ℚ) := CM E gaussChar (-1)

abbrev F (ℓ : Nat.Primes) := (ratPlace ℓ).arithFrob

/-- Our auxiliary Kolyvagin primes, in a progression. -/
def Admissible (p ℓ : Nat.Primes) : Prop := 28 * p.val ∣ ℓ.val + 1

variable {E E' : EC ℚ} {p ℓ : Nat.Primes}

lemma not_dvd {p ℓ : Nat.Primes} (h : ℓ ≠ p) : ¬ℓ.val ∣ p.val :=
  fun hh ↦ h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.prop p.prop).mp hh))

lemma cast_neg_one {a n : ℕ} (h : n ∣ a + 1) : (a : ZMod n) = -1 := by
  have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rwa [Nat.cast_add, Nat.cast_one, ← eq_neg_iff_add_eq_zero] at h'

namespace Admissible

lemma dvd (h : Admissible p ℓ) : p.val ∣ ℓ.val + 1 :=
  dvd_trans (dvd_mul_left _ _) h

lemma four (h : Admissible p ℓ) : 4 ∣ ℓ.val + 1 :=
  dvd_trans (dvd_mul_of_dvd_left (by decide : 4 ∣ 28) _) h

lemma seven (h : Admissible p ℓ) : 7 ∣ ℓ.val + 1 :=
  dvd_trans (dvd_mul_of_dvd_left (by decide : 7 ∣ 28) _) h

private lemma big (h : Admissible p ℓ) : 7 + p.val < ℓ.val := by
  have := p.prop.two_le
  have := Nat.le_of_dvd (Nat.succ_pos _) h
  omega

lemma ne_p (h : Admissible p ℓ) : ℓ ≠ p := by
  have := h.big
  rintro rfl; omega

lemma ne_two (h : Admissible p ℓ) : ℓ.val ≠ 2 := by have := h.big; omega
lemma gt_two (h : Admissible p ℓ) : 2 < ℓ.val := by have := h.big; omega
lemma ne_seven (h : Admissible p ℓ) : ℓ.val ≠ 7 := by have := h.big; omega

lemma mod_four (h : Admissible p ℓ) : ℓ.val % 4 ≠ 1 := by
  have := h.four
  omega

lemma gauss (h : Admissible p ℓ) : gaussChar (F ℓ) = -1 := by
  apply Units.ext
  refine (gaussChar_arithFrob (ratPlace ℓ) h.ne_two).trans ?_
  change ZMod.χ₄ ℓ.val = -1
  rw [cast_neg_one h.four]
  decide

lemma square (h : Admissible p ℓ) (D : Gauss E) :
    (V E p).ρ (F ℓ ^ 2) = 1 := by
  have hcy : (cycMod ℚ p (F ℓ)).val = -1 :=
    (cycMod_arithFrob (ratPlace ℓ) (not_dvd h.ne_p)).trans (cast_neg_one h.dvd)
  apply LinearMap.ext
  intro v
  rw [D.square_V _ h.gauss, hcy, neg_one_smul, neg_neg, Module.End.one_apply]

end Admissible

lemma exists_inertia_cyc (p : Nat.Primes) (a : (ZMod p)ˣ) :
    ∃ g ∈ (ratPlace p).inertia, cycMod ℚ p g = a := by
  have aux (m : ℕ) [NeZero m] (hm : m = p.val ^ 1) :
      (ratPlace p).inertia.map (cycMod ℚ m) = ⊤ := by
    subst m
    exact inertia_cycMod_prime_pow (ratPlace p) 1
  have h := aux _ (pow_one p.val).symm
  exact (show a ∈ (ratPlace p).inertia.map (cycMod ℚ p) from by rw [h]; trivial)

open CRep

/-- A negative-sign element squaring to nonsquare scalar on both representations. -/
private lemma nonsquare (hp : 2 < p.val) :
    ∃ r : Γ, gaussChar r = -1 ∧ ¬IsSquare (-(cycMod ℚ p r).val) := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ringChar.eq _ p.val]; exact hp.ne')
  obtain ⟨t, ht, hcy⟩ := exists_inertia_cyc p
    (Units.mk0 a (by rintro rfl; exact ha IsSquare.zero))
  refine ⟨t * qbarConj, ?_, ?_⟩
  · rw [map_mul, gaussChar_inertia (ratPlace p) hp.ne' ht, one_mul, gaussChar_qbarConj]
  · simpa [hcy] using ha

/-- Sah's argument in the form needed here. If `t` acts by a scalar `≠ 1`
and is central modulo `H`, restriction to `H` can't kill the cocycle. -/
private lemma sah {t : Γ} {a : ZMod p} (ha : a ≠ 1)
    (sc : ∀ v, (V E p).ρ t v = a • v)
    {H : Subgroup Γ} (ct : ∀ g, (g*t)⁻¹ * (t*g) ∈ H)
    {z : (V E p).Z1} (hz : H1.mk z ≠ 0) :
    ∃ h ∈ H, z h ≠ 0 := by
  by_contra! he
  apply hz
  refine (H1.mk_eq_zero_iff z).mpr ⟨(a-1)⁻¹ • z t, Z1.ext fun g ↦ ?_⟩
  have zz : z t + a • z g = z g + (V E p).ρ g (z t) := calc
    _ = z (t * g) := by rw [z.mul, sc]
    _ = z (g*t * ((g*t)⁻¹ * (t*g))) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [z.mul, he _ (ct g), map_zero, add_zero, z.mul]
  have h' : (V E p).ρ g (z t) - z t = (a-1) • z g := by
    rw [sub_smul, one_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans (zz.symm.trans (add_comm _ _)))
  rw [coboundary_apply, ZMod.map_smul, ← smul_sub, h', inv_smul_smul₀ (sub_ne_zero.mpr ha)]

/-- Plus projection up to factor `2`. -/
private def proj (E : EC ℚ) (p : Nat.Primes) : Module.End ℤ (V E p) :=
  (V E p).ρ qbarConj + 1

private lemma minus {v : V E p} (h : proj E p v = 0) :
    (V E p).ρ qbarConj v = (-1 : ZMod p) • v := by
  rw [neg_one_smul]
  exact eq_neg_iff_add_eq_zero.mpr h

private lemma plus_nonzero (D : Gauss E) (hp : 2 < p.val)
    {r : Γ} {a : ZMod p} (ha : ¬IsSquare a) (sc : ∀ v, (V E p).ρ (r ^ 2) v = a • v)
    {H : Subgroup Γ} (hN : H.Normal) (hH : H ≤ (V E p).ρ.ker)
    (ct : ∀ g, (g * r^2)⁻¹ * (r^2 * g) ∈ H)
    {z : (V E p).Z1} (hz : H1.mk z ≠ 0) :
    ∃ h ∈ H, proj E p (z h) ≠ 0 := by
  obtain ⟨h, hh, hx⟩ := sah (by rintro rfl; exact ha IsSquare.one) sc ct hz
  by_contra! he
  have hH' := hN.conj_mem h hh r
  have hc := z.conjugate r (show r * h = (r * h * r⁻¹) * r by group)
  rw [MonoidHom.mem_ker.mp (hH hH'), Module.End.one_apply, sub_self, add_zero] at hc
  obtain ⟨b, hb⟩ := D.line hp (by simp) gaussChar_qbarConj (neg_ne_zero.mpr one_ne_zero)
    hx (minus (he _ hh)) (minus (he _ hH'))
  rw [← hc] at hb
  refine ha ⟨b, smul_left_injective (ZMod p) hx ?_⟩
  beta_reduce
  rw [← sc, pow_two, map_mul, Module.End.mul_apply, ← hb, ZMod.map_smul, ← hb, mul_smul]

private lemma commKer {r : Γ} {a : ZMod p} (sc : ∀ v, (V E p).ρ r v = a • v)
    (g : Γ) : (g*r)⁻¹ * (r*g) ∈ (V E p).ρ.ker := by
  have h : (V E p).ρ (r*g) = (V E p).ρ (g*r) := by
    rw [map_mul, map_mul]
    exact LinearMap.ext fun v ↦ by rw [Module.End.mul_apply, Module.End.mul_apply, sc, sc,
      ZMod.map_smul]
  rw [MonoidHom.mem_ker, map_mul, h, ← map_mul, inv_mul_cancel, map_one]

private lemma square_eval (z : (V E p).Z1) {h : Γ} (hh : (V E p).ρ h = 1) :
    z ((h * qbarConj) ^ 2) = proj E p (z h) := by
  have h0 := z.mul qbarConj qbarConj
  rw [qbarConj_mul_qbarConj, z.one] at h0
  rw [sq, z.mul, z.mul, map_mul, hh, Module.End.one_apply, one_mul, map_add]
  change _ = (V E p).ρ qbarConj (z h) + z h
  rw [add_add_add_comm, ← h0, add_zero, add_comm]

private lemma together (D : Gauss E) (D' : Gauss E') (hp : 2 < p.val)
    {z : (V E p).Z1} {z' : (V E' p).Z1}
    (hz : H1.mk z ≠ 0) (hz' : H1.mk z' ≠ 0) (n : ℕ) [NeZero n] :
    ∃ g : Γ, cycMod ℚ n g = -1 ∧ z (g ^ 2) ≠ 0 ∧ z' (g ^ 2) ≠ 0 := by
  obtain ⟨r, hr, ha⟩ := nonsquare hp
  have sc (X : EC ℚ) (DX : Gauss X) (v : V X p) :
      (V X p).ρ (r ^ 2) v = (-(cycMod ℚ p r).val) • v := by
    rw [DX.square_V r hr, neg_smul]
  let H := (V E p).ρ.ker ⊓ (V E' p).ρ.ker ⊓ (cycMod ℚ n).ker
  have hN : H.Normal := by unfold H; infer_instance
  have ct (g : Γ) : (g*r^2)⁻¹ * (r^2*g) ∈ H := by
    refine ⟨⟨commKer (sc E D) g, commKer (sc E' D') g⟩, ?_⟩
    change _ ∈ (cycMod ℚ n).ker
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
      inv_mul_eq_one, mul_comm]
  obtain ⟨h, hh, h₁⟩ := plus_nonzero D hp ha (sc E D) hN (fun _ h ↦ h.1.1) ct hz
  obtain ⟨k, hk, k₂⟩ := plus_nonzero D' hp ha (sc E' D') hN (fun _ h ↦ h.1.2) ct hz'
  suffices ∃ t ∈ H, proj E p (z t) ≠ 0 ∧ proj E' p (z' t) ≠ 0 by
    obtain ⟨t, ht, t₁, t₂⟩ := this
    refine ⟨t * qbarConj, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.mp ht.2, one_mul, cycMod_qbarConj]
    rw [square_eval z ht.1.1, square_eval z' ht.1.2]
    exact ⟨t₁, t₂⟩
  by_cases h₂ : proj E' p (z' h) ≠ 0
  · exact ⟨h, hh, h₁, h₂⟩
  by_cases k₁ : proj E p (z k) ≠ 0
  · exact ⟨k, hk, k₁, k₂⟩
  refine ⟨h*k, H.mul_mem hh hk, ?_, ?_⟩
  · rwa [z.mul, MonoidHom.mem_ker.mp hh.1.1, Module.End.one_apply, map_add, not_ne_iff.mp k₁,
      add_zero]
  · rwa [z'.mul, MonoidHom.mem_ker.mp hh.1.2, Module.End.one_apply, map_add, not_ne_iff.mp h₂,
      zero_add]

private lemma of_conjugate (D : Gauss E) (h : Admissible p ℓ)
    {z : (V E p).Z1} (u : Γ)
    (hz : z ((u * F ℓ * u⁻¹)^2) ≠ 0) :
    z (F ℓ ^ 2) ≠ 0 := by
  intro he
  have hc := z.conjugate u⁻¹ (show u⁻¹ * ((u * F ℓ * u⁻¹)^2) = F ℓ ^ 2 * u⁻¹ by
    simp [sq, mul_assoc])
  rw [he, h.square D, Module.End.one_apply, sub_self, add_zero] at hc
  have hc' := congrArg ((V E p).ρ u) hc
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply] at hc'
  exact hz hc'

private lemma near {z : (V E p).Z1} {g : Γ} (hz : z (g ^ 2) ≠ 0) :
    ∀ᶠ t in nhds g, z (t ^ 2) ≠ 0 :=
  (z.continuous.comp (continuous_id.pow 2)).continuousAt.eventually_ne hz

/-- Detect a pair of classes simultaneously on Frobenius squares. -/
theorem detect (D : Gauss E) (D' : Gauss E') (hp : 2 < p.val)
    {z : (V E p).Z1} {z' : (V E' p).Z1}
    (hz : H1.mk z ≠ 0) (hz' : H1.mk z' ≠ 0) :
    ∃ᶠ ℓ in cofinite, Admissible p ℓ ∧ z (F ℓ ^ 2) ≠ 0 ∧ z' (F ℓ ^ 2) ≠ 0 := by
  obtain ⟨g, hc, h, h'⟩ := together D D' hp hz hz' (28 * p.val)
  refine (Modular.frequent_frob_mod (28 * p.val) ((near h).and (near h'))).mono ?_
  rintro ℓ ⟨hℓ, u, hz₁, hz₂⟩
  have ha : Admissible p ℓ := by
    rw [hc] at hℓ
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one]
    exact eq_neg_iff_add_eq_zero.mp hℓ
  exact ⟨ha, of_conjugate D ha u hz₁, of_conjugate D' ha u hz₂⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
