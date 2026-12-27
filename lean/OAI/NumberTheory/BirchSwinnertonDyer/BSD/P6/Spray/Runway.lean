module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Comb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Puncture


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Common.EC Patch Esis.Param
open Nat (Primes)

variable {E : EC ℚ} {p : Primes} {t : Style} {B M D c d : ℕ}
  {R : Type} [CommRing R]

structure Job (E : EC ℚ) (p : Primes) (t : Style) (B M D c d : ℕ) : Prop where
  yard : Yard E.conductor t B M D
  dv : p.val ∣ M
  left : Suitable E.conductor D c
  right : Suitable E.conductor D d

namespace Job

theorem mul (j : Job E p t B M D c d) (k : ℕ) (hk : 0 < k)
    (hb : B.Coprime k) (hc : c.Coprime k) (hd : d.Coprime k) :
    Job E p t B (M*k) (D*k) c d where
  yard := j.yard.mul k hk hb
  dv := j.dv.trans (dvd_mul_right ..)
  left := j.left.mul hc
  right := j.right.mul hd

theorem extra [NeZero D] (j : Job E p t B M D c d) :
    ∃ ℓ : Primes, ¬ ℓ.val ∣ D ∧ Job E p t B (M*ℓ.val) (D*ℓ.val) c d := by
  have hc := Nat.zero_lt_of_lt j.left.gt
  have hd := Nat.zero_lt_of_lt j.right.gt
  obtain ⟨l,hl,hp⟩ := Nat.exists_infinite_primes (D*c*d+1)
  have hj := hp.coprime_iff_not_dvd.mpr (show ¬ l ∣ D*c*d from fun h =>
    (Nat.not_le_of_gt hl) (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (NeZero.pos D) hc) hd) h))
  obtain ⟨hj,hd'⟩ := Nat.coprime_mul_iff_right.mp hj
  obtain ⟨hj,hc'⟩ := Nat.coprime_mul_iff_right.mp hj
  exact ⟨⟨l,hp⟩, hp.coprime_iff_not_dvd.mp hj,
    j.mul l hp.pos (hj.symm.of_dvd_left j.yard.left) hc'.symm hd'.symm⟩

end Job

/-- Interpolation multiplier. -/
def four (C : Comb E) (B : ℕ) (t : Style) (c d : ℕ) (χ : Γ →* R) : R :=
  C.cross B t c d (χ ((knock c)⁻¹)) (χ ((knock d)⁻¹))

variable {C : Comb E} {χ : Γ →* R}

lemma four_clean (hc : c ≡ 1 [MOD t.level]) (hd : d ≡ 1 [MOD t.level]) :
    four C B t c d χ = -(knots B : R) * ↑(C.tip t 1 1) * vaneCost χ c d :=
  C.cross_clean _ _ _ _ hc hd _ _

lemma map_four {A : Type} [CommRing A] {ψ : Γ →* A} (f : R →+* A)
    (h : ∀ g, f (χ g) = ψ g) :
    f (four C B t c d χ) = four C B t c d ψ := by
  rw [four, Comb.map_cross, h, h, four]

lemma vaneCost_ne [TopologicalSpace R] [Algebra ℤ_[p] R]
    {w : Warp p} {f : R →+* ℂ} (hf : Test p χ w f) (hc : 1 < c) (hd : 1 < d) :
    f (vaneCost χ c d) ≠ 0 := by
  have hn (n : ℕ) (h : 1 < n) (g : Γ) : (n:ℂ)^2 - n*f (χ g) ≠ 0 := by
    have hn : (1:ℝ) < ‖(n:ℂ)‖ := by simpa using h
    rw [pow_two, ← mul_sub]
    exact mul_ne_zero (by exact_mod_cast Nat.ne_zero_of_lt h)
      (sub_ne_zero.mpr (ne_of_apply_ne _ ((hf.norm_le g).trans_lt hn).ne'))
  simp only [vaneCost, map_mul, map_sub, map_pow, map_natCast]
  exact mul_ne_zero (hn c hc _) (hn d hd _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
