module
public import OAI.NumberTheory.HeckeWeil.T.Apply.Coarse
public import OAI.NumberTheory.HeckeWeil.T.Apply.Normalize

/-!
# Archimedean comparison to collapse
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}

namespace Thermal
variable (τ : Thermal H big ht)
variable {v : Place K} {R : Type} [Finite R] {g : Gen K R}

lemma upper_inf (hv : v.IsInf) (hd : DenseRange (emb v))
    (hg : g.Full) (r : ℝ) :
    (τ.localLaw v).vol r (g.map (emb v)) - H.law.vol r g ≤
      (τ.localLaw v).vol r ((g.map (emb v)).collapse) := by
  cases isEmpty_or_nonempty R
  · simp [Law.v_empty]
  let := Fintype.ofFinite R
  have hf := hg.map (emb v)
  obtain ⟨A, nd, m, non⟩ : ∃ A : Matrix R R (Kv v), A.det ≠ 0 ∧
      (localTariff v ht).mass ((g.map (emb v)).left A).tensor =
        ↑((localTariff v ht).c * Real.log (Nat.card R)) ∧
      0 ≤ (τ.localLaw v).total r (((g.map (emb v)).collapse).left A) := by
    cases v with
    | fin => simp at hv
    | inf w =>
      exact Normalize.normalize (C := localTariff (.inf w) ht)
        hv (fun _ => rfl) hf (τ.localLaw (.inf w)) r
  rw [(τ.localLaw v).t_left r (show (g.map (emb v)).collapse.Full from hf) nd] at non
  have up := τ.matrix_upper hd hg r A
  have val : (localTariff v ht).scalar A.det =
      ↑((localTariff v ht).amount A.det) := by
    rw [Tariff.scalar, Tariff.charge_of_ne _ (by simpa)]; rfl
  rw [m, val, ← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,
    nsmul_eq_mul] at up
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Nat.card R from
    Nat.cast_pos.mpr Nat.card_pos)).mp
  unfold Law.total at up non
  linarith only [up, non]

end Thermal

end OAI.NumberTheory.HeckeWeil.T
