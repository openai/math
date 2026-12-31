module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fledge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Ticket

/-!
# Request an offer

The year-specialization ticket and booking license entitle
one to slot kernels.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open DG LatticeModifications Supply PIT Cuisine Tide Emission Shuttle Galley Podium

class OfferLaw : Prop where
  agreed {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [Db.Law]
    {S : Store} [S.Pulls] {r : S.Routes} {a o : Room K r} [a.U.CI] [o.U.CI]
    {e : Link a o}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {x y : Panel} {s : ℕ → ℕ} {d : ℕ}
    {b : Booking M e x y} {σ : Strait (x.twin y)} :
    b.License s d σ →
    Dace.Ticket e σ b.left.recipe b.right.recipe →
    b.Agreed s d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
