module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Quad
import Mathlib.NumberTheory.Primorial

/-!
# An auxiliary curve invisible at the initial primes
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

open BSD WeierstrassCurve
open P6.TwistMoment

private theorem omitPrime (B : ℕ) (r : ℕ) (hr : r.Prime) (hb : r ≤ B) :
    ∃ n : ℕ+, Squarefree n.val ∧
      ∀ p : ℕ, p.Prime → p ≤ B → (p ∣ n.val ↔ p ≠ r) := by
  obtain ⟨n,e⟩ := hr.dvd_primorial_iff.mpr hb
  have sf : Squarefree (r*n) := e ▸ squarefree_primorial _
  refine ⟨⟨n,Nat.pos_of_ne_zero (right_ne_zero_of_mul sf.ne_zero)⟩,
    fun d hd => sf d (dvd_mul_of_dvd_right hd _), ?_⟩
  intro p hp pb
  constructor
  · rintro hd rfl
    exact hp.not_isUnit (sf _ (mul_dvd_mul_left _ hd))
  · intro ne
    exact (hp.dvd_mul.mp (e ▸ hp.dvd_primorial_iff.mpr pb)).resolve_left
      (mt (Nat.prime_dvd_prime_iff_eq hp hr).mp ne)

private theorem seed (B : ℕ) (hb : 3 ≤ B) :
    ∃ W : WeierstrassCurve ℤ, ∀ p : Nat.Primes, p.val ≤ B → ¬ (p.val : ℤ) ∣ W.Δ := by
  obtain ⟨a,-,h⟩ := omitPrime B 3 (by decide) hb
  let W : WeierstrassCurve ℤ := ⟨0,0,1,-a,0⟩
  have d : W.Δ = (4*a.val)^3 - 3^3 := by
    simp [W, Δ, b₂, b₄, b₆, b₈]; ring
  refine ⟨W,fun p hp he => ?_⟩
  rw [d] at he
  by_cases h3 : p.val = 3
  · have g := (dvd_sub_left (by rw [h3]; norm_num)).mp he
    have t : p.val ∣ 4*a.val :=
      p.prop.dvd_of_dvd_pow (n:=3) (by exact_mod_cast g)
    exact (h _ p.prop hp).mp
      ((p.prop.dvd_mul.mp t).resolve_left (by rw [h3]; decide)) h3
  · have t : p.val ∣ (4*a.val)^3 :=
      dvd_pow (dvd_mul_of_dvd_right ((h _ p.prop hp).mpr h3) _) (by decide)
    have g := (dvd_sub_right (by exact_mod_cast t)).mp he
    exact h3 ((Nat.prime_dvd_prime_iff_eq p.prop (by decide)).mp
      (p.prop.dvd_of_dvd_pow (n:=3) (by exact_mod_cast g)))

private theorem fresh (B : ℕ) (hb : 3 ≤ B) :
    ∃ E : EC ℚ, ∀ p : Nat.Primes, p.val ≤ B → E.degree p = 2 := by
  obtain ⟨W,h⟩ := seed B hb
  have : (W.baseChange ℚ).IsElliptic := by
    constructor
    rw [baseChange, map_Δ, isUnit_iff_ne_zero, Ne, eq_intCast, Int.cast_eq_zero]
    exact fun e => h ⟨3,by decide⟩ hb (by rw [e]; exact dvd_zero _)
  let E := Cubic.ec (W.baseChange ℚ)
  refine ⟨E, fun p hp => ?_⟩
  have g : (W.baseChange ℤ_[p]).IsElliptic := by
    constructor
    rw [baseChange, map_Δ]
    exact of_not_not (fun hx =>
      h p hp ((PadicInt.norm_int_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hx)))
  have : E.GoodAt (ratPlace p) := by
    refine @Cubic.good_of_cubic ℚ_[p] _ _ (W.baseChange ℤ_[p]) g _ ?_
    exact CategoryTheory.Iso.refl _
  simpa only [EC.degree,E.dim_eq_one,mul_one] using (E.goodAt_iff_degree _).mp this

theorem blank (b : ℕ) :
    ∃ E : EC ℚ, ∀ p : Nat.Primes, p.val ≤ b → E.degree p = 0 := by
  let B := max 3 b
  obtain ⟨E,g⟩ := fresh B (le_max_left _ _)
  obtain ⟨T,h⟩ := E.exists_twist ZMod.χ₈'
  have hb : 2 ≤ B := (by decide : 2 ≤ 3).trans (le_max_left _ _)
  obtain ⟨n,sf,hn⟩ := omitPrime B 2 (by decide) hb
  have ho : Odd n.val := Nat.not_even_iff_odd.mp
    (fun he => (hn _ (by decide) hb).mp he.two_dvd rfl)
  obtain ⟨F,h'⟩ := T.exists_twist (nchi n)
  refine ⟨F,fun p hp => ?_⟩
  have hpB : p.val ≤ B := hp.trans (le_max_right ..)
  have eq := hn _ p.prop hpB
  by_cases he : p.val = 2
  · rw [(h'.away (mt eq.mp (not_not.mpr he))).1]
    exact h.ram P6.Three89.primitive₀ (by rw [he]; decide) (g p hpB)
  · have h8 : ¬ p.val ∣ 8 := fun hd =>
      he ((Nat.prime_dvd_prime_iff_eq p.prop (by decide)).mp (p.prop.dvd_of_dvd_pow (n:=3) hd))
    exact h'.ram (nchi_primitive ho sf) (eq.mpr he) ((h.away h8).1.trans (g p hpB))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
