module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Ride

/-!
# Moving lodgings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Stereo Sweep Filter
open scoped Ac


class HomeMover : Prop where
  incl [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I} {c : Crew K S}
    {F s m n} {x : Beam F} :
    x.Positive → c.years.Incl U c.p s F m n 1 →
    (Road.incl c U m n).Lodges x
  back [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I} {c : Crew K S}
    {F s m n} {x : Beam F} :
    x.Positive → Fast c U s F m n → (Road.back c U m n).Lodges x
  emit [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m n} {b : U.Branch V} {σ : Shift c.years b d.years}
    {F s} {x : Beam F} :
    x.Positive → σ.Adjusts c.streets d.streets →
    σ.Air c.p d.p s F m n 1 → (Road.emit σ m n).Lodges x
  scan [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {J : Type} {V : UFrame J} {T : Theme J} {d : Crew K T}
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V}
    {F s n} {x : Beam F} :
    x.Positive → d.years.Choir π d.p s F n →
    (Voyage.scan d π n).Lodges x


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
