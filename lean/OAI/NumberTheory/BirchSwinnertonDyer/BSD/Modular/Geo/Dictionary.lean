module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Canonical

/-!
# Kummer dictionary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

variable {p : Nat.Primes} {U : Level} {m : ℕ} {t : Packet p}

/-- The Kummer dictionary holds at marked levels. -/
theorem dictionary (hm : Power p m) (hU : Marked U) : Entry p m U := by
  exact dictionary_impl hm hU

theorem exists_match (hm : Power p m) (hU : Marked U)
    {x : H t} (hx : Fixed U x) (hk : m • x = 0) : ∃ y : Kummer m U, Matches x y :=
  (dictionary hm hU).right (H.fixed_raw.mpr hx)
    (by rw [← map_nsmul,hk,map_zero])

namespace Matches

variable {x : H t} {y : Kummer m U} (h : Matches x y)

include h

theorem clean (hm : Power p m) (hU : Marked U) : y.Clean ℂ :=
  (dictionary hm hU).clean h

theorem exists_gal (hm : Power p m) (hU : Marked U) (σ : ℂ ≃+* ℂ) :
    ∃ x' : H t, Matches x' (σ • y) :=
  h.lift_gal hm σ ((dictionary hm hU).left ((h.clean hm hU).gal σ))

theorem ticket (hm : Power p m) (hU : Marked U) (k : Khat) : ∃ f, Ticket y k f :=
  (dictionary hm hU).ticket (h.clean hm hU) k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Matches
