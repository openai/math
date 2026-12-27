module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.ValidAPI

/-!
# Primary elements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {d D : ℕ}

open Classical in
/-- A modulus sufficient to test primarity on integral elements. -/
def gConductor : ℕ := if Valid 4 then 4 else exists_valid.choose

theorem gConductor_four (h : Valid 4) : gConductor = 4 := _root_.ite_eq_left h

theorem valid_gConductor : Valid gConductor := by
  unfold gConductor
  split
  · assumption
  · exact exists_valid.choose_spec

scoped instance : NeZero gConductor := ⟨valid_gConductor.ne⟩

theorem gConductor_gt_one : 1 < gConductor := valid_gConductor.gt_one

variable {q : Primes}

theorem sound_iff : Sound q ↔ ¬ q.val ∣ gConductor := by
  rw [valid_gConductor.support, not_not]

theorem conductor_dvd_gt_one [NeZero d] (hd : gConductor ∣ d) : 1 < d :=
  gConductor_gt_one.trans_le (Nat.le_of_dvd (NeZero.pos d) hd)

abbrev IsMain := MainAt gConductor

variable {a b : Gauss ℤ}

@[simp] theorem isMain_one : IsMain 1 := mainAt_one

@[simp] theorem isMain_star : IsMain (star a) ↔ IsMain a :=
  ⟨fun h => by simpa using h.star, MainAt.star⟩

theorem IsMain.ne_zero (ha : IsMain a) : a ≠ 0 := by
  rintro rfl
  exact gConductor_gt_one.ne' (by simpa using ha.coprime)

theorem IsMain.eq_one (ha : IsMain a) : gNorm a = 1 → a = 1 :=
  valid_gConductor.units _ ha

theorem IsMain.mul (ha : IsMain a) (hb : IsMain b) : IsMain (a*b) := MainAt.mul ha hb

theorem IsMain.mul_iff (ha : IsMain a) : IsMain (a*b) ↔ IsMain b := MainAt.mul_iff ha

theorem IsMain.star (ha : IsMain a) : IsMain (star a) := MainAt.star ha

theorem IsMain.eq_of_dvd (ha : IsMain a) (hb : IsMain b) (hd : a ∣ b)
    (hn : gNorm a = gNorm b) : a = b := by
  obtain ⟨c, rfl⟩ := hd
  have h : gNorm c = 1 :=
    mul_left_cancel₀ (gNorm_eq_zero.not.mpr ha.ne_zero) (by rw [mul_one, ← map_mul, ← hn])
  rw [(ha.mul_iff.mp hb).eq_one h, mul_one]

structure IsSplit (q : Primes) (π : Gauss ℤ) : Prop where
  main : IsMain π
  norm : gNorm π = q.val

theorem IsMain.sound (ha : IsMain a) (hq : q.val ∣ gNorm a) : Sound q := by
  rw [sound_iff]
  exact q.prop.coprime_iff_not_dvd.mp (ha.coprime.of_dvd_left hq)

theorem IsInert.main (h : IsInert q) : IsMain (-(q.val : Gauss ℤ)) :=
  ⟨_, (h.chip (sound_iff.mp h.sound)).symm⟩

theorem SplitFrob.main (h : SplitFrob q a) : IsMain a :=
  ⟨_, (h.chip (sound_iff.mp h.sound)).symm⟩

theorem SplitFrob.split (h : SplitFrob q a) : IsSplit q a := ⟨h.main,h.norm⟩

theorem IsInert.dvd_gNorm (h : IsInert q) : q.val ∣ gNorm a ↔ -(q.val : Gauss ℤ) ∣ a := by
  rw [neg_dvd]
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [← gCast_mod_eq_zero]
    have hz : gCast (ZMod q) a * star (gCast (ZMod q) a) = 0 := by
      rw [← gN_in, norm_gCast_eq, (ZMod.natCast_eq_zero_iff ..).mpr hd, map_zero]
    -- Since Frobenius acts as conjugation, a nilpotent here is zero.
    let x := gCast (ZMod q) a
    have hx : x ^ (q.val*q.val) = x := by rw [pow_mul, pow_inert h, pow_inert h, star_star]
    have le : 1 + q.val ≤ q.val*q.val := by nlinarith [q.prop.one_lt]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
    rw [hk, pow_add, pow_add, pow_one, pow_inert h] at hx
    exact hx.symm.trans (mul_eq_zero_of_left hz _)
  · have := map_dvd gNorm hd
    rw [gNorm_natCast] at this
    exact (dvd_pow_self _ two_ne_zero).trans this

theorem not_dvd_gNorm : ¬ q.val ∣ gNorm a ↔ IsCoprime (q.val : Gauss ℤ) a := by
  rw [isCoprime_comm, isCoprime_natCast, Nat.coprime_comm, q.prop.coprime_iff_not_dvd]

theorem IsInert.coprime_iff (h : IsInert q) :
    IsCoprime (q.val : Gauss ℤ) a ↔ ¬ (q.val : Gauss ℤ) ∣ a := by
  rw [← not_dvd_gNorm, h.dvd_gNorm, neg_dvd]

private theorem prime_of_maximal {a : Gauss ℤ} (hne : a ≠ 0) (hu : ¬ IsUnit a)
    (h : ∀ {b}, IsCoprime a b ↔ ¬ a ∣ b) : Prime a := by
  refine ⟨hne,hu,fun b c hd => or_iff_not_imp_left.mpr fun hb => ?_⟩
  exact (h.mpr hb).dvd_of_dvd_mul_left hd

theorem IsInert.prime (h : IsInert q) : Prime (q.val : Gauss ℤ) := by
  refine prime_of_maximal (by exact_mod_cast q.prop.ne_zero) ?_ h.coprime_iff
  rw [isUnit_iff_gNorm, gNorm_natCast]
  exact (one_lt_pow₀ q.prop.one_lt two_ne_zero).ne'

variable {π : Gauss ℤ}

theorem IsSplit.mul_star (h : IsSplit q π) : π * star π = q.val := by
  rw [← gNorm_in,h.norm]

theorem IsSplit.star (h : IsSplit q π) : IsSplit q (star π) :=
  ⟨h.main.star, (gNorm_star _).trans h.norm⟩

theorem IsSplit.sound (h : IsSplit q π) : Sound q := h.main.sound (by rw [h.norm])

theorem IsSplit.nonunit (h : IsSplit q π) : ¬ IsUnit π := by
  rw [isUnit_iff_gNorm,h.norm]; exact q.prop.ne_one

theorem IsSplit.coprime_iff (h : IsSplit q π) : IsCoprime π a ↔ ¬ π ∣ a := by
  refine ⟨fun hc hd => h.nonunit (hc.isUnit_of_dvd hd), fun ha => ?_⟩
  have ne : gCast (ZMod q) (Star.star π * a) ≠ 0 := by
    rw [Ne, gCast_mod_eq_zero, ← h.mul_star, mul_comm, mul_dvd_mul_iff_left h.star.main.ne_zero]
    exact ha
  obtain ⟨c,hc⟩ : ∃ c : Gauss ℤ, ((Star.star π * (a*c)).im : ZMod q) ≠ 0 := by
    by_cases hi : ((Star.star π * a).im : ZMod q) = 0
    · refine ⟨gI,?_⟩
      rw [← mul_assoc]
      generalize Star.star π * a = x at *
      have hr : (x.re : ZMod q) ≠ 0 := fun hh => ne (QuadraticAlgebra.ext hh hi)
      simp [hr,hi]
    · exact ⟨1, by rwa [mul_one]⟩
  have hc' : IsCoprime π (↑(Star.star π * (a*c)).im) := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (show π ∣ (q.val : Gauss ℤ) from ⟨_,h.mul_star.symm⟩)
    rw [isCoprime_comm, ← isUnit_gCast_mod, map_intCast,
      ← map_intCast (algebraMap (ZMod q) (Gd q))]
    exact (isUnit_iff_ne_zero.mpr hc).map _
  have det (x : Gauss ℤ) : (↑(Star.star π * x).im : Gauss ℤ) = (x.im : Gauss ℤ) * π -
      (π.im : Gauss ℤ) * x := by ext <;> simp <;> ring
  rw [det] at hc'
  obtain ⟨r,s,e⟩ := hc'
  exact ⟨r + s * (a*c).im,-s*π.im*c,by linear_combination e⟩

theorem IsSplit.prime (h : IsSplit q π) : Prime π :=
  prime_of_maximal h.main.ne_zero h.nonunit h.coprime_iff

namespace IsSplit

theorem coprime (h : IsSplit q π) : IsCoprime π (Star.star π) := by
  rw [h.coprime_iff]
  intro hd
  have he := h.main.eq_of_dvd h.main.star hd (gNorm_star _).symm
  have hi : π.im = 0 := by
    have hx : π.im = -π.im := congrArg QuadraticAlgebra.im he
    omega
  have hn := gNorm_formula π
  rw [h.norm, hi] at hn
  simp at hn
  have hn' := congrArg Int.natAbs hn
  rw [Int.natAbs_natCast, Int.natAbs_pow, sq] at hn'
  have hx := (Nat.prime_iff.mp q.prop).irreducible.isUnit_or_isUnit hn'
  rw [or_self, Nat.isUnit_iff] at hx
  exact q.prop.ne_one (by simpa [hx] using hn')

theorem unique (h : IsSplit q π) (ha : IsMain a) (hna : gNorm a = q.val) :
    a = π ∨ a = Star.star π := by
  have h' : IsSplit q a := ⟨ha, hna⟩
  have hd : a ∣ π * Star.star π := h.mul_star ▸ ⟨_, h'.mul_star.symm⟩
  rcases h'.prime.dvd_or_dvd hd with hd | hd
  · left; exact ha.eq_of_dvd h.main hd (hna.trans h.norm.symm)
  right; exact ha.eq_of_dvd h.star.main hd (hna.trans h.star.norm.symm)

end IsSplit

theorem IsSplit.dvd_gNorm (h : IsSplit q π) :
    q.val ∣ gNorm a ↔ π ∣ a ∨ Star.star π ∣ a := by
  rw [← not_iff_not, not_dvd_gNorm, ← h.mul_star, IsCoprime.mul_left_iff,
    h.coprime_iff, h.star.coprime_iff, not_or]

theorem IsSplit.not_inert (h : IsSplit q π) : ¬ IsInert q := by
  intro hn
  have hd : -(q.val : Gauss ℤ) ∣ π := hn.dvd_gNorm.mp (dvd_of_eq h.norm.symm)
  rw [neg_dvd, ← h.mul_star] at hd
  exact h.star.prime.not_isUnit
    (h.coprime.symm.isUnit_of_dvd (dvd_trans (dvd_mul_left _ _) hd))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
