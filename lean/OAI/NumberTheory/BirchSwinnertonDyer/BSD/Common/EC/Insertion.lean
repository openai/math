module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Bridle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Readback
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed

/-!
# The two specialized columns against our marks

Allow the coefficient prime p not initially to be omitted.
`leaf` is the extra Euler factor to insert there, on the dual side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

private lemma indep_change {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {w v : Fin 2 → V} (hv : LinearIndependent K v) {b r : K} (hb : b ≠ 0)
    (h₀ : w 0 = v 0) (h₁ : w 1 = b • v 1 + r • v 0) :
    LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  rw [Fin.sum_univ_two,h₀,h₁,smul_add,smul_smul,smul_smul,add_comm (_ • v 1),
    ← add_assoc, ← add_smul] at hg
  have eq := hv ![g 0 + g 1 * r, g 1 * b] (by rw [Fin.sum_univ_two]; exact hg)
  have eq1 : g 1 = 0 := (mul_eq_zero.mp (eq 1)).resolve_right hb
  intro i
  fin_cases i
  · simpa [eq1] using eq 0
  · exact eq1


def leaf (E : EC ℚ) (T : Finset Primes) (n : ℕ) (p : Primes) : ℚ :=
  if p ∈ T then 1 else E.pFactor p (-(n:ℤ))


variable {E : EC ℚ} {S : Finset Primes} {p : Primes} {n : ℕ} {y : E.cofShape → ℤ}
variable {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

lemma Kato.vane_power (hk : E.Kato S n y b z) :
    E.Vane ((-1)^n) y := sign_nat p n ▸ hk.vane

def prints (y : E.cofShape → ℤ) (x : Symbol (E.cof.shift n)) (p : Primes) :=
  fun i => (E.couple y n x (E.scope i)).z p

variable {T : Finset Primes} {x : Symbol (E.cof.shift n)}


/-- Triangular change, with the p-factor if necessary. -/
lemma Kato.relation (hk : E.Kato S n y b z) (hx : E.Peal p y n T x) :
    ∃ r : ℚ_[p],
      E.carried (insert p T) n y z 0 = prints y x p 0 ∧
      E.carried (insert p T) n y z 1 =
        ((b : ℚ_[p]) * E.leaf T n p) • prints y x p 1 + r • prints y x p 0 := by
  have hc : Coin ((E.cof.shift n).actQ p) (E.carried (insert p T) n y z 1)
      (((b : ℚ_[p]) * E.leaf T n p) • x.z p) := by
    rw [mul_smul, leaf, apply_ite (fun q : ℚ => (q : ℚ_[p])), Rat.cast_one]
    exact hx.taste hk
  have eq : E.carried (insert p T) n y z 1 qbarConj = 0 := by
    funext j
    simp [carried_snd, hk.wound_relative.arch]
  simpa [prints,couple_scope,carried_fst,beat_z] using
    hk.vane_power.ascertain hc eq (by simp [hx.backed.z_conj])

lemma Kato.awake (hk : E.Kato S n y b z) (hx : E.Peal p y n T x) (hd : E.leaf T n p ≠ 0) :
    LinearIndependent ℚ_[p] (fun i => (E.couple y n x i).z p) ↔
      LinearIndependent ℚ_[p] (E.carried (insert p T) n y z) := by
  obtain ⟨r,h₀,h₁⟩ := hk.relation hx
  let c : ℚ_[p] := b * E.leaf T n p
  have hc : c ≠ 0 := mul_ne_zero (by simpa using hk.ne) (by exact_mod_cast hd)
  constructor
  · intro hi
    exact indep_change (hi.comp _ E.scope.injective) hc h₀ h₁
  · intro hi
    have hv : LinearIndependent ℚ_[p] (prints y x p) := by
      refine indep_change hi (inv_ne_zero hc) h₀.symm (r := -(c⁻¹ * r)) ?_
      change _ = c • _ + _ at h₁
      rw [h₀,h₁,smul_add,inv_smul_smul₀ hc,smul_smul,neg_smul]
      abel
    have h := hv.comp _ E.scope.symm.injective
    simp only [Function.comp_def, prints, Equiv.apply_symm_apply] at h
    exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
