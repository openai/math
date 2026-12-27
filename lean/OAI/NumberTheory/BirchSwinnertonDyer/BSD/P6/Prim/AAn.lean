module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Shifts.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw

/-!
# CM sums for the reference elliptic curve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

open Set Shifts
open scoped ComplexConjugate

private abbrev idG := gArch.toMonoidHom
private abbrev barG := (starRingEnd ℂ).toMonoidHom.comp idG

private theorem an_shift (q : Primes) : Shift idG q (refE.ap q) (refE.detCoeff q) := by
  by_cases hn : ¬ Sound q
  · have e := degree_zero hn
    simpa [refE.ap_of_zero e, EC.detCoeff, e] using shift_bad idG hn
  have hq : Sound q := not_not.mp hn
  rw [EC.detCoeff, degree_two hq, _root_.ite_eq_left rfl, Int.cast_natCast]
  by_cases h : IsInert q
  · rw [h.ap]
    simpa [idG] using shift_inert idG h
  obtain ⟨π,hπ⟩ := (split_or_inert hq).resolve_right h
  have s := hπ.split
  have x : idG π + idG (star π) = refE.ap q := by
    change gArch _ + gArch _ = _
    rw [hπ.ap, ← map_add, ← gTrace_in, eq_intCast (algebraMap ℤ (Gauss ℤ)), map_intCast]
  have y : idG π * idG (star π) = q.val := by rw [←map_mul, s.mul_star]; simp [idG]
  rw [←x, ←y]
  exact shift_split idG s

private theorem an_total (n : ℕ) : total idG {n} = refE.an n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    rcases eq_or_ne n 1 with rfl|hn'
    · simp
    obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd hn'
    have hm : m < q*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)) hq.one_lt
    rw [(an_shift ⟨q, hq⟩).single m, refE.an_mul ⟨q, hq⟩ m, ih m hm, ih _ ((Nat.div_le_self ..).trans_lt hm)]
    split <;> simp

theorem an_gauss (n : ℕ) :
    HasSum (fun a : {a // IsMain a ∧ gNorm a = n} => gArch a.val) (refE.an n : ℂ) := by
  rw [← an_total]
  let := (finite_single n).fintype
  exact (hasSum_fintype (fun a : box {n} => idG a)).summable.hasSum

private theorem bar_total (n : ℕ) : total barG {n} = refE.an n :=
  (Complex.hasSum_conj.mpr (by rw [map_intCast]; exact an_gauss n)).tsum_eq

variable {d : ℕ}

theorem tw_sum [NeZero d] (ν : (ZMod d)ˣ →* ℂ) (s L : ℂ)
    (hs : HasSum (fun x : Levels d =>
      ν (gN x.1.val) * gArch (star x.2.val) / (gNorm x.2.val : ℂ)^s) L) :
    HasSum (fun n : ℕ => (MulChar.ofUnitHom ν.toHomUnits) n * refE.an n / (n:ℂ)^s) L := by
  let w (n:ℕ) := (MulChar.ofUnitHom ν.toHomUnits) n / (n:ℂ)^s
  have h : HasSum (fun a : box univ => w (gNorm a) * barG a) L := by
    refine by_level d (fun a => w (gNorm a)*barG a) ?_ (hs.congr_fun ?_)
    · intro a _ ha
      rw [isUnit_gCast_mod_norm, ← ZMod.isUnit_iff_coprime] at ha
      simp [w, MulChar.map_nonunit _ ha]
    · rintro ⟨u, a, ha, e⟩
      dsimp only [w]
      rw [← norm_gCast_eq, e, ← val_gN, MulChar.ofUnitHom_coe, gArch_star]
      rw [div_mul_eq_mul_div]
      rfl
  exact (by_mass barG w h).congr_fun (fun n => by unfold w; rw [bar_total, div_mul_eq_mul_div])

theorem tw_euler [NeZero d] {S : Finset Primes} {u : Primes → ℂ}
    (ν : (ZMod d)ˣ →* ℂ)
    (hm : ∀ q : Primes, MulChar.ofUnitHom ν.toHomUnits q.val = if q ∈ S then 0 else u q)
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F {s | 1 ≤ s.re})
    (hs : ∀ s : ℂ, 3/2 < s.re → HasSum (fun x : Levels d =>
      ν (gN x.1.val) * gArch (star x.2.val) / (gNorm x.2.val : ℂ)^s) (F s)) :
    refE.twS S u = F 1 :=
  refE.twS_eq _ hm F hF (fun s h => tw_sum ν s _ (hs s h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
