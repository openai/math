module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Specialization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Unchanged point group: torsion step

Via good reductions at 23 and 67, both split in H.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common Function Module



private theorem local_vanish (p : Nat.Primes) (E : AV ℚ_[p])
    (n : ℕ) (hn : n.Prime)
    (hne : ¬ n ∣ p.val * Nat.card (E.special.pts (LocalRes ℚ_[p])))
    (x : E.pts ℚ_[p]) (hx : n • x = 0) : x = 0 := by
  rw [hn.dvd_mul, not_or] at hne
  have hn' : (n : LocalRes ℚ_[p]) ≠ 0 := by
    have : CharP (LocalRes ℚ_[p]) p.val := (ratPlace p).charP_localRes
    rw [Ne, CharP.cast_eq_zero_iff _ p.val, hn.dvd_iff_eq p.2.ne_one]
    exact fun e => hne.1 (dvd_of_eq e)
  have red : E.reducePts x = 0 := by
    have u := addOrderOf_dvd_natCard (E.reducePts x)
    have v : addOrderOf (E.reducePts x) ∣ n :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [←map_nsmul,hx,map_zero])
    have d := Nat.dvd_gcd v u
    rw [hn.coprime_iff_not_dvd.mpr hne.2] at d
    simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp d
  have t : E.toInertiaPts x = 0 :=
    (E.specialize_lift n hn' 0 0 (by rw [map_zero,smul_zero])).unique
      ⟨by rw [←map_nsmul,hx,map_zero], by rw [E.specialize_toInertiaPts,red,map_zero]⟩
      ⟨smul_zero _, map_zero _⟩
  exact E.toGS.extend_injective ℚ_[p] (AlgebraicClosure ℚ_[p])
    ((congrArg Subtype.val t).trans (map_zero _).symm)


@[expose] public noncomputable def fiberCount (E : AV ℚ) (p : Nat.Primes) : ℕ :=
  Nat.card ((E.locAV (ratPlace p)).special.pts (LocalRes ℚ_[p]))

private theorem vanish (E : AV ℚ) (p : Nat.Primes) (hp : (↑p.val : ZMod 11) = 1)
    (n : ℕ) (hn : n.Prime) (hne : ¬ n ∣ p.val * fiberCount E p)
    (x : E.pts H) (hx : n • x = 0) : x = 0 := by
  obtain ⟨i⟩ := split_emb p hp
  have h : i.comp (algebraMap ℚ H) = algebraMap ℚ ℚ_[p] := Subsingleton.elim ..
  apply E.toGS.map_injective i h
  rw [map_zero]
  exact local_vanish p (E.locAV (ratPlace p)) n hn hne (E.map i h x)
    ((map_nsmul _ _ _).symm.trans
      ((congrArg (E.map i h) hx).trans (map_zero (E.map i h))))


@[expose] public def Counts (E : AV ℚ) : Prop :=
  fiberCount E ⟨23, by decide⟩ = 20 ∧ fiberCount E ⟨67, by decide⟩ = 63

private theorem vanishes (E : AV ℚ) (h : Counts E)
    (n : ℕ) (hn : n ≠ 0) (x : E.pts H) (hx : n • x = 0) : x = 0 := by
  induction n using Nat.recOnMul generalizing x with
  | zero => exact (hn rfl).elim
  | one => simpa using hx
  | prime n hp =>
    by_cases h₁ : n ∣ 23*20
    · apply vanish E ⟨67, by decide⟩ (by decide) n hp _ x hx
      rw [h.2]; change ¬ n ∣ 67*63
      intro h₂
      have d : n ∣ 1 := by
        have g := Nat.dvd_gcd h₁ h₂
        rwa [show Nat.gcd (23*20) (67*63) = 1 by decide] at g
      exact hp.ne_one (Nat.eq_one_of_dvd_one d)
    · apply vanish E ⟨23, by decide⟩ (by decide) n hp _ x hx
      rw [h.1]; exact h₁
  | mul a b ha hb =>
    rw [mul_smul] at hx
    exact hb (right_ne_zero_of_mul hn) x (ha (left_ne_zero_of_mul hn) _ hx)

public theorem torsion_free (E : AV ℚ) (h : Counts E) : IsAddTorsionFree (E.pts H) :=
  ⟨fun _ hn _ _ e => sub_eq_zero.mp <| vanishes E h _ hn _ (by rw [smul_sub]; exact sub_eq_zero.mpr e)⟩


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
