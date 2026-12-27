module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Transvection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ResidualImageAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Residual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Heights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# The case of two via two axes

The argument with multiplicative inertia. We do not specialize p to 2
until the final assembly for F₁.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Function Module

namespace BSD.P8.Key

variable (A : EC ℚ) (p : Nat.Primes) (k : ℕ)

local notation "N" => p.val ^ (k + 1)

attribute [-instance] DivisionRing.toRatAlgebra
local notation "Ω" => AlgebraicClosure ℚ

variable (P : A.pts ℚ)

/-- If a p-th part is fixed by the determinant-one subgroup, it is rational:
the fixed p-th part must be unique since a commutator acts fixed-point-free
on differences. -/
private lemma finish (surj : Surjective (A.ρₙ p))
    (z) (hz : p.val • z = A.extend ℚ Ω P)
    (fix : ∀ σ, LinearEquiv.det (A.ρₙ N σ) = 1 → σ • z = z) :
    ∃ y, p.val • y = P := by
  obtain ⟨σ, hs, empty⟩ := eligible A p surj N
  rw [← A.det_ρₙ A.dim_eq_one N p (k + 1) rfl σ] at hs
  apply rational A p P z hz
  intro τ
  have det : LinearEquiv.det (A.ρₙ N (τ⁻¹ * σ * τ)) = 1 := by simp [hs]
  have fix' := fix _ det
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at fix'
  have e : A.bump p τ hz = 0 := empty _ (Subtype.ext <| by
    rw [GS.val_ρₙ, A.bump_eq, smul_sub, fix', fix σ hs])
  exact sub_eq_zero.mp (congrArg Subtype.val e)


private lemma primitive (surj : Surjective (A.ρₙ p)) (σ) (hn : A.ρₙ p σ ≠ 1)
    (a : ZMod N) (ha : ∀ x, a • A.ρₙ N σ x = a • x) :
    a = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, A.ρₙ p σ y ≠ y := by
    by_contra! h
    exact hn (LinearEquiv.ext h)
  obtain ⟨x, hx⟩ := A.surjective_nsmul _ (p.val ^ k) y.val
  dsimp only at hx
  let z : A.Short N := ⟨x, ntors.mem_iff.mpr <| by rw [pow_succ', mul_smul, hx,
    ntors.smul_val]⟩
  have hz : red A p k z = y := Subtype.ext (by rw [red_val]; exact hx)
  obtain ⟨_, B, _, hB, -⟩ := axes A p k surj (A.ρₙ N σ z - z)
    (by rw [map_sub, red_act, hz]; exact sub_ne_zero.mpr hy)
  have : a • B 0 = 0 := by rw [hB, smul_sub, ha, sub_self]
  simpa using B.ext_elem_iff.mp this 0


private lemma cross (surj : Surjective (A.ρₙ p))
    (h : Factors A p k P) (σ)
    (det : LinearEquiv.det (A.ρₙ N σ) = 1)
    (hn : A.ρₙ p σ ≠ 1)
    (x) (hx : red A p k x ≠ 0) (fx : A.ρₙ N σ x = x)
    (y) (hy : p.val • y = A.extend ℚ Ω P) (fy : σ • y = y) :
    ∃ w, p.val • w = P := by
  obtain ⟨τ, B, b, h0, h1, redB⟩ := axes A p k surj x hx
  let σ' := τ * σ * τ⁻¹
  have fx' : A.ρₙ N σ' (B 1) = B 1 := by simp [σ', h1, LinearEquiv.mul_apply, fx]
  -- Intersection of the two affine fixed lines.
  let d := A.bump p τ hy
  let u (i) := b.repr d i • b i
  have eq : u 0 + u 1 = d := by simpa only [Fin.sum_univ_two] using b.sum_repr d
  let z := y + (u 0).val
  have hz : p.val • z = A.extend ℚ Ω P := by
    unfold z
    rw [smul_add, ntors.smul_val, add_zero, hy]
  have fixu (g) (i) (hg : A.ρₙ N g (B i) = B i) : g • (u i).val = (u i).val := by
    have : A.ρₙ p g (u i) = u i := by
      unfold u
      rw [map_smul, ← redB, ← red_act, hg]
    exact congrArg Subtype.val this

  have f0 : σ • z = z := by
    unfold z
    rw [smul_add, fy, fixu σ 0 (by rw [h0, fx])]
  have f1 : σ' • z = z := by
    have zh : z = τ • y - (u 1).val := by
      unfold z
      rw [eq_sub_iff_add_eq, add_assoc]
      exact sub_eq_iff_eq_add'.mp (congrArg Subtype.val eq).symm |>.symm
    rw [zh, smul_sub, fixu σ' 1 fx']
    unfold σ'
    rw [mul_smul, inv_smul_smul, mul_smul, fy]
  have : Fact (1 < N) := ⟨one_lt_pow₀ p.prop.one_lt (by omega)⟩
  have : IsLocalRing (ZMod N) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow _) (ZMod.ringHom_surjective _)
  apply finish A p k P surj z hz
  intro g gd
  let Γ := (MulAction.stabilizer _ z).map (A.ρₙ N)
  have mem : A.ρₙ N g ∈ Γ := by
    refine ResidualImage.sl_of_basis B Γ ?_ _ gd
    intro i
    fin_cases i
    · exact ⟨_, ⟨σ, f0, rfl⟩, det, by change A.ρₙ N σ (B 0) = B 0; rw [h0, fx],
        primitive A p k surj σ hn⟩
    refine ⟨_, ⟨σ', f1, rfl⟩, by simp [σ', det], fx', primitive A p k surj σ' ?_⟩
    unfold σ'
    rw [map_mul, map_mul, map_inv]
    simpa [mul_inv_eq_one] using hn
  obtain ⟨t, ht, e⟩ := mem
  rw [h z hz _ _ e.symm]
  exact ht

public theorem multiplicative_case (surj : Surjective (A.ρₙ p))
    (q : Nat.Primes) (ne : q ≠ p) (m : Multiplicative A q)
    (h : Factors A p k P) :
    ∃ y, p.val • y = P := by
  obtain ⟨σ, hs, _, hn⟩ := m.moves p
  have c : cycMod ℚ N σ = 1 := cycMod_inertia (ratPlace q) (fun dvd =>
    ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
      (q.prop.dvd_of_dvd_pow dvd)))) hs
  have det : LinearEquiv.det (A.ρₙ N σ) = 1 := by
    rw [A.det_ρₙ A.dim_eq_one N p _ rfl, c]
  obtain ⟨x, hx, fx⟩ := m.axis N
  have nz : red A p k x ≠ 0 := by
    intro e
    exact (pow_lt_pow_right₀ p.prop.one_lt (Nat.lt_succ_self k)).not_ge
      (Nat.le_of_dvd (NeZero.pos _) (hx _ (by rw [← red_val, e]; rfl)))
  obtain ⟨y, hy, fy⟩ := m.divide p ne (A.extend ℚ Ω P) fun _ _ => A.smul_extend _ _
  exact cross A p k P surj h σ det hn x nz (by rw [fx σ hs, c, Units.val_one, one_smul])
    y hy (fy σ hs)

section
open BSD.P6.Three89

private lemma not_multiple : ¬ ∃ y, p.val • y = R := by
  rintro ⟨y, hy⟩
  obtain ⟨n, rfl⟩ := cyclicF1.2 y
  have eq : (p.val : ℤ) * n = 1 := cyclicF1.1 (by
    dsimp only
    rw [mul_smul, natCast_zsmul, one_smul, hy])
  have : (p.val : ℤ) ∣ 1 := ⟨n, eq.symm⟩
  exact p.prop.not_dvd_one (by exact_mod_cast this)

public theorem all_levels (p : Nat.Primes) (k : ℕ) :
    Surjective (fun σ => F1.translation (p.val ^ k) σ (Modn.mk (p.val ^ k) R)) := by
  cases k with
  | zero =>
    intro x
    refine ⟨1, ?_⟩
    dsimp only
    have : x = 0 := (one_smul ℕ x).symm.trans (ntors.smul x)
    rw [AV.translation_one, this]; rfl
  | succ k =>
    have surj := surj_F1 p
    apply kummer_test F1 p k R surj
    intro h
    apply not_multiple p
    rcases eq_or_ne p.val 2 with hp | hp
    · have ne : badPrime ≠ p :=
        fun he => (by decide : badPrime.val ≠ 2) (by rw [he, hp])
      exact multiplicative_case F1 p k R surj _ ne multiplicative_F1 h
    · exact odd_case F1 p k R hp surj h

end

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
