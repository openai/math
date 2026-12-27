module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Norm.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Case
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Kummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Residual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PacketElliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Examples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calc.ModImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Clearance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local

/-!
# F₁: the norm theorem

Primitive and integral presentation, full-order test and density,
primary group prescription.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common Voyager Shoal P6.Three89 Filter BSDSpec.Conductor
open BSDSpec.P8.Norm (count eligible Result)

private theorem haven : Haven (E := F1.toAV) PF R :=
  { iso := cyclicF1
    sha := (Nat.card_eq_one_iff_unique.mp shaF1).1
    dim := F1.dim_eq_one
    dual := PF_seal.dual
    symm := ((PF.isAdjoint_id_iff _).mp PF_seal.symmetric).symm
    clean := kills _
    prices := F1.prices_ec F1.dim_eq_one
    free := by
      intro q n χ'
      have : IsAbelianGalois ℚ (K q n) :=
        { is_comm.comm x y := χ'.κ.injective (by rw [map_mul,map_mul,mul_comm]) }
      exact Key.torsionFree_F1 _ }

variable {p q : Nat.Primes} {n : ℕ}

private theorem odd_q (d : 2*n ∣ q.val-1) : q.val ≠ 2 := by
  have : 2 ∣ q.val-1 := dvd_of_mul_right_dvd d
  intro h
  rw [h] at this
  exact (by decide : ¬2 ∣ (2:ℕ)-1) this

private theorem gh (d : 2*n ∣ q.val-1) (hq : q.val ≠ 389) :
    F1.GoodAt (ratPlace q) :=
  good _ _ hq (odd_q d)

open WeierstrassCurve in
private theorem count_eq (d : 2*n ∣ q.val-1) (hq : q.val ≠ 389) :
    count q = fiberF1 q := by
  let k := ZMod q.val
  let D := model (-4) (ZMod q.val)
  have nz (a : ℕ) (ha : a.Prime) (h : q.val ≠ a) : (a : k) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq q.prop ha]
    exact h
  have disc : D.Δ ≠ 0 := by
    rw [show D = _ from rfl, Δ_model, ite_eq_right (by decide), ite_eq_left rfl]
    exact mul_ne_zero (by simpa using nz _ (by decide +kernel) hq)
      (pow_ne_zero _ (by simpa using nz 2 Nat.prime_two (odd_q d)))
  have : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr disc⟩
  let eqv : D.toAffine.Point ≃ Option {v : k × k //
      v.2^2 = v.1^3 - 4*v.1^2 - 32*v.1 - 16} :=
    (Affine.pointEquiv _).trans (Equiv.optionCongr ((Equiv.refl _).subtypeEquiv fun _ => by
      simp [Affine.equation_iff, D, model, toAffine]
      dsimp [k]
      ring_nf))
  have f : fiberF1 q = Nat.card D.toAffine.Point := Calc.fiber_eq _ _ disc
  classical
  rw [f,Nat.card_congr eqv]
  simp [count, k, Nat.card_eq_fintype_card, add_comm]

public theorem count_eleven : count BSDSpec.Quintic.eleven = 8 :=
  (count_eq (n := 5) (by decide) (by decide)).trans counts.1

private theorem beacon : Beacon (E := F1.toAV) PF R eligible := by
  refine ⟨haven, Packet.exists_isTheta, fun h => h.1, ?_, ?_, ?_, ?_⟩
  · rintro p q n hp hn ⟨d,hq,hc⟩
    have hd : p.val ∣ q.val-1 := (hp.prime_dvd hn).trans (dvd_of_mul_left_dvd d)
    rw [count_eq d hq] at hc
    exact ⟨haven,gh d hq,(div_count hd).mpr hc⟩
  · intro p n _ hp hn
    obtain ⟨σ,h,h'⟩ := Key.eligible_F1 p (2*n)
    exact ⟨σ,h,(clear_pow hp hn σ).mpr h'⟩
  · intro p n _ hp hn
    have ha : ∀ᶠ q : Nat.Primes in cofinite, q.val ≠ 389 :=
      Subtype.val_injective.tendsto_cofinite.eventually (eventually_cofinite_ne _)
    filter_upwards [eventually_window F1.toAV n,ha] with q hw hq
    rw [hw]
    change (_ ∧ _ ∧ _) ↔ _
    rw [and_iff_right hq]
    exact and_congr_right fun d => by
      rw [count_eq d hq]
      exact (clear_count hp hn (gh d hq) (dvd_of_mul_left_dvd d)).symm
  · rintro p n _ ⟨a,rfl⟩
    exact Key.full_R _ _

public theorem normResult : BSDSpec.P8.Norm.Result actual.F actual.P actual.y :=
  beacon.result

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
