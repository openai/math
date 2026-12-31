module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.ReverseBoost

/-!
# Leg to add R₂

Canonical leg over the role enlargement. Use a turnkey to go backwards.
Alongside we name the legs to compress (for cache) or return.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

namespace Arc.Crew

variable {F : Face} (c : u.Crew F)

abbrev inflate :=
  (Strap.boost (inflator r)).leg c.low c.top

abbrev Key := c.inflate.Turnkey

abbrev shrink :=
  (Strap.boost (down r)).leg c.top c.back

abbrev grow :=
  (Strap.boost (up r)).leg c.back c.top

end Arc.Crew

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
