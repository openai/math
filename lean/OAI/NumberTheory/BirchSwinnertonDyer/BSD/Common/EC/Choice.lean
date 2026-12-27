module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Cable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Harbor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Toric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Geography
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff

/-!
# Elliptic local systems
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Hodge Module

lemma climate (E : EC ℚ) (p : Nat.Primes) :
    Gale.Climate p (fun ℓ => (E.cof.atPrime p ℓ).V) where
  dim ℓ := (finrank_fintype_fun_eq_card ℚ_[ℓ]).trans E.card_cof
  det ℓ g := by
    change LinearMap.det (Matrix.toLin' ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix
      (E.cof.act ℓ ((ratPlace p).loc g)))) = _
    rw [LinearMap.det_toLin', ← RingHom.map_det, E.det_cof_act, cyc_loc, tateChar_one]
    rfl
  cyclo ℓ h w := by rw [tateChar_weil h, one_mul]

public lemma pg_or_capstan (E : EC ℚ) (p : Nat.Primes) :
    PGCase p (fun ℓ => (E.cof.atPrime p ℓ).V) ∨ ∃ C : E.Capstan p, C.Theta := by
  obtain ⟨W,_,_,⟨i⟩⟩ := E.exists_short
  rcases lt_or_ge 1 ‖(W.j : ℚ_[p])‖ with h|h
  · obtain ⟨C,_,hc⟩ := E.exists_capstan p W i h
    exact Or.inr ⟨C,hc⟩
  · let f := algebraMap ℚ ℚ_[p]
    obtain ⟨L,hg⟩ := Cubic.potential p (E.bc f) (W.map f)
      ((GS.baseChange f).mapIso i) (by simpa [f] using h)
    exact .inl (Gale.of_good _ (E.bc f) (E.vpCofIsoAt p) (climate E p) L hg)

/-- The local compatibility package. -/
public theorem ellKitProof (E : EC ℚ) (p : Nat.Primes) :
    EllKit p (fun ℓ => (E.cof.atPrime p ℓ).V) where
  dim := (climate E p).dim
  det := (climate E p).det
  cases := by
    rcases E.pg_or_capstan p with h | ⟨C,_⟩
    · exact .inl h
    · exact .inr ⟨_, C.toric⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
