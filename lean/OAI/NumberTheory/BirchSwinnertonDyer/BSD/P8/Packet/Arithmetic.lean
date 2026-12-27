module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Arithmetic ratio over two layers
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K)

@[expose] def reduced : ℂ := (A.B : ℂ) / A.period

private def tam : ℕ := ∏ᶠ v, A.tamagawa v

/-- The factors of ℬ besides period and regulator. -/
private def fee : ℚ := (Nat.card A.Sha : ℚ) * tam A / A.torsCount^2

private lemma sha_pos : 0 < Nat.card A.Sha := Nat.card_pos

private lemma fee_pos : 0 < fee A :=
  div_pos (mul_pos (Nat.cast_pos.mpr (sha_pos A))
    (Nat.cast_pos.mpr A.totTamagawa_pos))
    (pow_pos (Nat.cast_pos.mpr A.torsCount_pos) _)

private lemma fee_eq (e : A.toGS ≅ A.dual.toGS) :
    reduced A = A.regulator * (fee A : ℂ) := by
  rw [reduced, AV.B, fee, ← tam, ← A.torsCount_congr _ (GS.isoPt e _)]
  push_cast
  have : (A.period : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.period_ne_zero
  field_simp

variable (p : Nat.Primes)

omit [Places K] in
private lemma cop (nt : ∀ x : A.pts K, p.val • x = 0 → x = 0) :
    p.val.Coprime A.torsCount := by
  apply p.prop.coprime_iff_not_dvd.mpr
  intro hd
  have := A.finite_torsion
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' _ hd
  have hz : p.val • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hx)
  have : x = 0 := Subtype.ext (nt x (congrArg Subtype.val hz))
  rw [this, addOrderOf_zero] at hx
  exact p.prop.ne_one hx.symm

private lemma fee_val (nt : ∀ x : A.pts K, p.val • x = 0 → x = 0)
    (cu : A.ComponentUnit p.val) :
    padicValRat p.val (fee A) = padicValNat p.val (Nat.card A.Sha) := by
  have ht := p.prop.coprime_iff_not_dvd.mp (cop A p nt)
  have hm : ¬ p.val ∣ tam A :=
    finprod_induction (¬ p.val ∣ ·) p.prop.not_dvd_one
      (fun _ _ hx hy h => (p.prop.dvd_mul.mp h).elim hx hy)
      (cu.not_dvd_tamagawa p.prop)
  have hs := sha_pos A
  have hm' : 0 < tam A := A.totTamagawa_pos
  have ht' := A.torsCount_pos
  rw [fee, padicValRat.div, padicValRat.mul, padicValRat.pow] <;> try positivity
  simp [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd ht,padicValNat.eq_zero_of_not_dvd hm]

private lemma fee_clean (nt : ∀ (p : Nat.Primes) (x : A.pts K), p.val • x = 0 → x = 0)
    (cu : A.KillsComponents 1) :
    fee A = Nat.card A.Sha := by
  have hm : tam A = 1 := by
    simp [tam, show A.tamagawa = 1 from funext fun v => (cu v).tamagawa_eq_one]
  have ht : A.torsCount = 1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    exact hp.coprime_iff_not_dvd.mp (cop A ⟨_,hp⟩ (nt _)) hd
  simp [fee,hm,ht]

variable (L : Type) [Field L] [NumberField L] [Places L] [Algebra K L]

section
omit [NumberField K] [Places K] [NumberField L] [Places L]

/-- Self-duality over either layer. -/
lemma iso_bc (e : A.toGS ≅ A.dual.toGS) :
    Nonempty ((A.bc (algebraMap K L)).toGS ≅ (A.bc (algebraMap K L)).dual.toGS) :=
  ⟨(GS.baseChange _).mapIso e ≪≫ A.dualBC _⟩

private lemma descend_nt (nt : ∀ x : A.pts L, p.val • x = 0 → x = 0)
    (x : A.pts K) (h : p.val • x = 0) : x = 0 := by
  apply A.extend_injective K L
  rw [map_zero]
  apply nt
  rw [← map_nsmul, h, map_zero]

end

variable [IsGalois K L]

private lemma ratio (e : A.toGS ≅ A.dual.toGS)
    (hr : (A.bc (algebraMap K L)).rank = A.rank)
    (hn : Module.finrank K L = p.val)
    (nt : ∀ x : A.pts L, p.val • x = 0 → x = 0) :
    let B := A.bc (algebraMap K L)
    reduced B / reduced A =
      ((p.val ^ A.rank * fee B / fee A : ℚ) : ℂ) := by
  intro B
  have hc : (Module.finrank K L).Coprime B.torsCount := by
    rw [hn]
    exact cop B p nt
  obtain ⟨eb⟩ := iso_bc A L e
  rw [fee_eq _ eb, fee_eq _ e, regulator_bc A L e hr hc, hn]
  push_cast
  have : (A.regulator : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.regulator_pos.ne'
  field_simp
  rfl

lemma ratio_val (e : A.toGS ≅ A.dual.toGS)
    (cu : A.ComponentUnit p.val)
    (cu' : (A.bc (algebraMap K L)).ComponentUnit p.val)
    (hr : (A.bc (algebraMap K L)).rank = A.rank)
    (hn : Module.finrank K L = p.val)
    (nt : ∀ x : A.pts L, p.val • x = 0 → x = 0) :
    ∃ v : ℚ, reduced (A.bc (algebraMap K L)) / reduced A = v ∧
      padicValRat p.val v + padicValNat p.val (Nat.card A.Sha) = (A.rank : ℤ) +
        padicValNat p.val (Nat.card (A.bc (algebraMap K L)).Sha) := by
  refine ⟨_,ratio A p L e hr hn nt,?_⟩
  have hp := p.prop.pos
  have hA := fee_pos A
  have hB := fee_pos (A.bc (algebraMap K L))
  rw [padicValRat.div, padicValRat.mul, padicValRat.pow] <;> try positivity
  rw [padicValRat.self, fee_val _ _ nt cu', fee_val _ _ (descend_nt A p L nt) cu]
  simp
  exact p.prop.one_lt

lemma ratio_clean (e : A.toGS ≅ A.dual.toGS)
    (cu : A.KillsComponents 1)
    (cu' : (A.bc (algebraMap K L)).KillsComponents 1)
    (hr : (A.bc (algebraMap K L)).rank = A.rank)
    (hn : Module.finrank K L = p.val)
    (nt : IsAddTorsionFree (A.pts L)) :
    reduced (A.bc (algebraMap K L)) / reduced A * Nat.card A.Sha =
      (p.val : ℂ)^A.rank * Nat.card (A.bc (algebraMap K L)).Sha := by
  have hn' (r : Nat.Primes) (x : A.pts L) (hx : r.val • x = 0) : x = 0 :=
    nsmul_right_injective r.prop.ne_zero (hx.trans (smul_zero _).symm)
  rw [ratio A p L e hr hn (hn' p), fee_clean A (fun r => descend_nt A r L (hn' r)) cu,
    fee_clean _ hn' cu']
  push_cast
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (sha_pos A).ne')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet
