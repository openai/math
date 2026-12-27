module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawLocal

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open BSDSpec.Conductor

namespace AV.LiftProfile

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {n : ℕ} [NeZero n]

/-- Synchronization with the geometric contact test at one prime. -/
structure Reads (t : A.LiftProfile P n) (q : Nat.Primes) (hq : 2*n ∣ q.val - 1) : Prop where
  good : A.GoodAt (ratPlace q)
  contact (χ : Character q n) {x y : A.pts ℚ}
      (hx : Modn.mk n x ∈ A.relators n (ratPlace q).arithFrob)
      (hy : Modn.mk n y ∈ A.relators n (ratPlace q).arithFrob) :
    χ.contact P x y = QModZ.ofZMod n (χ.ratio (power q n hq) *
      t.c (ratPlace q).arithFrob (Modn.mk n x) (Modn.mk n y))

namespace Reads

variable {t : A.LiftProfile P n} {q : Nat.Primes} {hq : 2*n ∣ q.val - 1}
    (ht : t.Reads q hq) (χ : Character q n)

include ht

theorem contact_eq_zero {x y : A.pts ℚ}
    (hx : Modn.mk n x ∈ A.relators n (ratPlace q).arithFrob)
    (hy : Modn.mk n y ∈ A.relators n (ratPlace q).arithFrob) :
    χ.contact P x y = 0 ↔ t.c (ratPlace q).arithFrob (Modn.mk n x) (Modn.mk n y) = 0 := by
  rw [ht.contact χ hx hy, map_eq_zero_iff _ (QModZ.ofZMod_injective _)]
  simp

theorem perfect : t.Nondegenerate (ratPlace q).arithFrob ↔ χ.Perfect P := by
  have e (x) : x ∈ A.relators n (ratPlace q).arithFrob ↔ A.localizeShort n q x = 0 := by
    rw [A.relators_arithFrob n q ht.good (residue_ne_of_dvd q χ.dvd), LinearMap.mem_ker]
  constructor
  · intro h x hx hz
    have hx' := (e _).mpr hx
    apply h _ hx'
    intro y hy
    obtain ⟨y,rfl⟩ := Modn.mk_surjective n y
    exact (ht.contact_eq_zero χ hx' hy).mp (hz y ((e _).mp hy))
  · intro h x hx hz
    obtain ⟨x,rfl⟩ := Modn.mk_surjective n x
    apply h x ((e _).mp hx)
    intro y hy
    have hy' := (e _).mpr hy
    exact (ht.contact_eq_zero χ hx hy').mpr (hz _ hy')

theorem wins : t.Wins (ratPlace q).arithFrob ↔ χ.Run P := by
  rw [Wins,A.testOnto_arithFrob n q ht.good (residue_ne_of_dvd q χ.dvd),ht.perfect χ]
  rfl

end Reads
end AV.LiftProfile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
